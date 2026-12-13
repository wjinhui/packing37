# The Optimal Packing of 37 Equal Disks in a Circle — verification artifact v1

This archive contains the Lean proof and a separate C++ implementation of the finite calculation. Neither program reads results from the other. The files in `reference/` are for comparison only. No packing coordinates, trigonometric tables or search certificates are needed as input.

## Replay

Extract the ZIP, enter `packing37-v1/` and use a 64-bit Linux environment with Git, [elan](https://lean-lang.org/install/), a C toolchain and `diff`. The optional C++ check uses GCC or Clang with signed 128-bit integers. The first Lean run needs access to the pinned dependencies and the mathlib cache. Allow several GiB of disk space. Do not run `lake update`.

```sh
sha256sum -c SHA256SUMS
sh replay.sh cache
sh replay.sh lean
sh replay.sh cpp
```

For just the C++ calculation, skip the Lean setup and run `sh replay.sh cpp` (optionally set `CXX=clang++`). To force a new native evaluation, use a fresh extraction: Lake reuses built modules. A replay exits nonzero on a failed command or a difference from the reference output. For direct inspection, the commands are:

```sh
lake build
lake env lean Check.lean
g++ -O3 -std=c++17 cpp/check.cpp -o check37
./check37
```

The Lean statements and their axiom dependencies are in `reference/lean.txt`. The C++ trace in `reference/cpp.txt` gives the minimum weighted gap for the upper annulus, four first empty prefix lengths and one row per anchor band. Radius endpoints are in millionths of the center separation; angular bounds and slack are in millidegrees. Each slack is the minimum over the offsets for the band and both terminal depths. The anchor bin count includes the terminal coordinate.

## What to check

* `Packing37/Optimality.lean`: `Packing37.closed_unit_disks37_iff` is the geometric statement, with closed disks and disjoint open interiors. `Packing37.packing37_outer_card` uses unit **center separation**, so the disks in this second statement have radius one half. See `DiskGeometry.lean` for the conversion and `Construction.lean` for attainment.
* `Polar.lean`, `PolarArcs.lean`, `Outer.lean`, `Tariff.lean`: projection, angular budget and the radial charge. `Inner.lean` and `InnerAnnuli.lean` split the possible counts and radii.
* `Timeline.lean`, `Seam.lean`, `CenterCycles.lean`, `GridCycle.lean`: the marked angular order, prefix cut and seam inequalities. `Recurrence.lean`, `Frontier*.lean` and `Search*.lean` implement and justify pruning and coverage.
* `GapCore.lean`, `GridCore.lean`, `GridTableCore.lean`, `CaseData.lean`, `CheckCore.lean`: executable arithmetic and finite inputs. The corresponding proof files include `FixedCos.lean`, `GapTable.lean`, `Grid.lean`, `GridTable.lean` and `Cases.lean`.
* `lake build Packing37.LowerBound` checks the reduction assuming `Packing37.Fixed.ChecksValid`, without the large computations. `lake build Packing37.Eval.Cycle0` is an example of a single computation. `Evaluations.lean` combines four prefix searches, three batches covering 29 anchor bands (98 offset ranges) and two annulus comparisons.

The construction and conditional lower bounds use only `propext`, `Classical.choice` and `Quot.sound`. The two final theorems additionally rely on nine closed native computations (`decide +native`), hence on correct compiled execution. This is not a kernel-only evaluation of the search. The C++ program is a cross-check, not a premise of the Lean proof.
