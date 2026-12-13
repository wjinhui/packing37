# The optimal packing of 37 equal disks in a circle

Can removing one disk from the outer ring make room for an extra disk inside? Even if the interior disks can share the missing disk's angular allowance wherever they like, the answer is no.

[**Read the illustrated guide**](https://github.com/wjinhui/packing37/releases/download/v1.1/companion.pdf) · [Research paper](https://github.com/wjinhui/packing37/releases/download/v1.1/packing37.pdf) · [Verification archive](https://github.com/wjinhui/packing37/releases/download/v1/packing37-v1.zip) · [Release and checksums](https://github.com/wjinhui/packing37/releases/tag/v1.1)

For 37 disks of radius one with disjoint interiors, the smallest containing disk has radius

$$R=1+\csc(\pi/18)=6.7587704831\ldots.$$

The construction is due to Lubachevsky and Graham. The paper gives a computer-assisted lower bound for arbitrary packings. It does not claim uniqueness. These are unsigned research drafts, not a peer-reviewed publication.

## Provenance

The human contributor chose the 37-disk problem, asked for a proof or counterexample, requested formalization and publication drafts, and identified the need for a more accessible explanation. The mathematical and expository work was primarily AI-generated. The following attribution is based on the model identifiers and work recorded in Claude Code sessions.

- **GPT-6.3 Astra** developed the global lower-bound argument, including the weighted angular search, implemented the C++17 checker, and wrote the research manuscript and illustrated companion.
- **GPT-6.2 Sol** investigated prior work and alternative geometric approaches, checked the reduction and search logic, and completed the Lean 4 formalization, including the proof that pruning preserves coverage.
- **Additional AI check:** a separate GPT-6.2 Sol session reimplemented the finite calculations from the English draft, reproducing the four empty-prefix lengths and the terminal comparisons for all 98 anchor/offset cases. This separate implementation is not the C++ checker distributed here.

These checks are not human peer review. No claim of human verification or of a particular level of human understanding is made here.

## Three ways to read the result

* [What is one missing disk worth?](companion.tex) starts with the geometry, explains why checking just the neighboring gaps fails, and builds up the two searches. It is a guide, not a substitute for the proof.
* [The research paper](main.tex) includes the full reduction. [Appendix A](grids.tex) gives the exact grid, rounding and search rules for an independent implementation.
* [Verification instructions](packing37-v1/README.md) cover the Lean 4.36.0 development and the C++17 replay. See the [theorem and axiom report](packing37-v1/reference/lean.txt) and the [numerical trace](packing37-v1/reference/cpp.txt). Nine closed checks rely on native computation, not kernel-only evaluation. Lean does not read the C++ results.

For the numerical replay only, use Linux with GCC or Clang supporting signed 128-bit integers:

```sh
cd packing37-v1
sha256sum -c SHA256SUMS
sh replay.sh cpp
```

## Build the documents

On Linux with Python 3.10+ and pdfLaTeX (including TikZ, Latin Modern, microtype, amsmath, booktabs and hyperref), run `python3 -I build.py` from the repository root. This produces both PDFs, the pinned verification ZIP, a single-source pdfLaTeX submission ZIP and a local submission worksheet in `dist/`. The worksheet is not part of either ZIP. Use `--replay` for an additional fresh Lean and C++ build; see the [prerequisites](packing37-v1/README.md). Changing article text does not change the verification ZIP.

## Reuse

Text and illustrations of both articles, including their TeX sources: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit [wjinhui](https://github.com/wjinhui/packing37), link the license and indicate changes. Original software, including the build script and verification sources: [MIT](LICENSE). Third-party dependencies retain their own licenses.
