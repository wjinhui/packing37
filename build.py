"""Build the two local ZIPs, compile the TeX ZIP and optionally replay the proof ZIP."""

import argparse
import hashlib
import os
import re
import subprocess
from datetime import datetime, timezone
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo

PAPER = Path(__file__).resolve().parent
VERSION = "packing37-v1"
ARTIFACT = PAPER / VERSION
URL = "https://github.com/wjinhui/packing37/releases/download/v1/packing37-v1.zip"
EPOCH = datetime(2026, 12, 13, tzinfo=timezone.utc)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(
        f"{digest(data)}  {name}\n" for name, data in sorted(files.items())
    ).encode()


def archive(files, prefix=""):
    buffer = BytesIO()
    with ZipFile(buffer, "w") as out:
        for name, data in sorted(files.items()):
            entry = ZipInfo(prefix + name, EPOCH.timetuple()[:6])
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            out.writestr(entry, data)
    return buffer.getvalue()


def artifact():
    sums = (ARTIFACT / "SHA256SUMS").read_bytes()
    files = {}
    for line in sums.decode().splitlines():
        _, name = line.split("  ", 1)
        if name.startswith("/") or ".." in Path(name).parts:
            raise ValueError(name)
        files[name] = (ARTIFACT / name).read_bytes()
    if manifest(files) != sums:
        raise ValueError("Verification sources differ from the pinned manifest")
    files["SHA256SUMS"] = sums
    return archive(files, VERSION + "/")


def sources(author, url, checksum):
    tex = (PAPER / "main.tex").read_text()
    filename = rf"\texttt{{{VERSION}.zip}}"
    label = filename
    if url:
        if not re.fullmatch(r"https://[a-zA-Z0-9./_:+~-]+", url):
            raise ValueError(
                "Use a permanent HTTPS link without query parameters or fragments"
            )
        label = rf"\href{{{url}}}{{{label}}}"
    label += rf" (SHA-256 prefix \texttt{{{checksum[:16]}}})"
    for key, value in [(r"\author{}", rf"\author{{{author}}}"), (filename, label)]:
        if tex.count(key) != 1:
            raise ValueError(f"Expected one occurrence of {key}")
        tex = tex.replace(key, value)
    # Inline the TikZ figures and appendix: the public ZIP has one entry point.
    for name in ("packing", "timeline", "arcs", "seam", "grids"):
        key = rf"\input{{{name}}}"
        if tex.count(key) != 1:
            raise ValueError(f"Expected one occurrence of {key}")
        tex = tex.replace(key, (PAPER / f"{name}.tex").read_text().strip())
    return tex


def compile_zip(data, cwd):
    with ZipFile(BytesIO(data)) as z:
        z.extractall(cwd)
    env = dict(
        os.environ,
        SOURCE_DATE_EPOCH=str(int(EPOCH.timestamp())),
        FORCE_SOURCE_DATE="1",
        TEXINPUTS=".:",
    )
    for _ in range(3):
        result = subprocess.run(
            [
                "pdflatex",
                "-no-shell-escape",
                "-halt-on-error",
                "-interaction=nonstopmode",
                "-file-line-error",
                "main.tex",
            ],
            env=env,
            cwd=cwd,
            stdout=subprocess.PIPE,
            check=False,
        )
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors="replace"))
    log = (cwd / "main.log").read_text(errors="replace")
    issues = re.findall(
        r"^.*(?:Warning:|Overfull|Missing character:).*$", log, re.MULTILINE
    )
    if issues:
        raise ValueError("\n".join(issues))
    print(
        re.search(r"Output written on main.pdf \(\d+ pages?, \d+ bytes", log)[0] + ")"
    )
    return (cwd / "main.pdf").read_bytes()


def worksheet(tex, url, checksum):
    title = re.search(r"\\title\{([^}]+)\}", tex)[1]
    abstract = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    provenance = tex.split(r"\paragraph{Provenance.}")[1].split("\n\n")[0]
    return f"""# Hexagon · 本地填表稿（不上传此文件）

- Source: `packing37-hexagon.zip` → `main.tex`
- Title: {title}
- Primary subject: `math.MG`
- MSC2020: `52C15`
- Tags: circle packing, discrete geometry, computer-assisted proof, Lean
- Text origin: primarily AI-generated
- Model identifiers: GPT-6.3 Astra; GPT-6.2 Sol
- Agent interface: Claude Code

## Abstract

{" ".join(abstract.split())}

## Comments

Includes a Lean 4.36.0 formalization with native evaluation of the finite checks and a separate C++17 checker. Verification archive v1: {url or "〔填入定版复验包链接〕"}

## Provenance

{" ".join(provenance.split())} The Lean kernel checks the reduction to finite computations. Nine closed checks rely on native execution. The C++ implementation is a separate replay of the same mathematical reduction.

## 单独归档复验包时可用的英文信息

- Title: {title} — Verification Artifact
- Resource type: Software
- Version: v1
- File: `{VERSION}.zip`

Lean 4.36.0 proof of the exact optimal radius for 37 equal disks in a circular container, with a separate C++17 implementation of the finite search. Includes the pinned Lake manifest, replay commands, reference outputs, theorem statements, axiom reports and file checksums. Both implementations generate the interval bounds and search tables from integer parameters. The Lean proof uses native compilation for nine closed computations.

## 由投稿人据实补全

- ORCID、贡献者及引文顺序；论文署名应一致。核对上方模型标识；Claude Code 是运行环境，不是模型名称。
- Human understanding: `all` / `some` / `none`。按实际核读的论文内容选择；阅读导读不等于核读完整证明。若选 `some`，在上述来源说明中具体补上人工已核读并理解的部分和范围。
- 论文许可、权利和各项确认。普通归档链接放在 Comments，非指定平台无需填 Formalizations。
- 核对复验包 SHA-256：`{checksum}`。
""".encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--author", default="", help="TeX for the human byline")
    parser.add_argument("--url", default=URL, help="Version-specific artifact URL")
    parser.add_argument("--out", type=Path, default=PAPER / "dist")
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Also rebuild Lean and C++ from the archive",
    )
    args = parser.parse_args()
    proof = artifact()
    checksum = digest(proof)
    tex = sources(args.author, args.url, checksum)
    upload = archive({"main.tex": tex.encode()})
    with TemporaryDirectory() as tmp:
        pdf = compile_zip(upload, Path(tmp))
        if args.replay:
            with ZipFile(BytesIO(proof)) as z:
                z.extractall(tmp)
            for cmd in (
                ["sha256sum", "-c", "SHA256SUMS"],
                ["sh", "replay.sh", "cache"],
                ["sh", "replay.sh", "all"],
            ):
                subprocess.run(cmd, cwd=Path(tmp) / VERSION, check=True)
    companion = (PAPER / "companion.tex").read_text()
    with TemporaryDirectory() as tmp:
        bundle = {"main.tex": companion.encode()}
        for name in ("packing.tex", "timeline.tex", "arcs.tex", "seam.tex"):
            bundle[name] = (PAPER / name).read_bytes()
        guide = compile_zip(archive(bundle), Path(tmp))
    outputs = {
        "companion.pdf": guide,
        f"{VERSION}.zip": proof,
        "packing37-hexagon.zip": upload,
        "packing37.pdf": pdf,
        "submission.md": worksheet(tex, args.url, checksum),
    }
    outputs["SHA256SUMS"] = manifest(outputs)
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in outputs.items():
        dest = args.out / name
        if not dest.exists() or dest.read_bytes() != data:
            dest.write_bytes(data)
        print(dest, len(data), digest(data))
    if not args.replay:
        print("Compiled both articles. Use --replay to recompute Lean and C++.")
    if not args.author or not args.url:
        print("Local preview: human byline or public artifact URL not supplied.")


if __name__ == "__main__":
    main()
