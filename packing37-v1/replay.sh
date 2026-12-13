#!/bin/sh
# Run from the directory containing this script, after fetching the mathlib cache.
set -eu
mode=${1:-all}
case "$mode" in
    cache)
        exec lake exe cache get Mathlib.Tactic Mathlib.Analysis.Real.Pi.Bounds \
            Mathlib.Analysis.SpecialFunctions.Complex.Arg \
            Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
            Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse ;;
    lean|cpp|all) ;;
    *) printf 'Usage: sh replay.sh [cache|lean|cpp|all]\n' >&2; exit 2 ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$mode" != cpp ]; then
    lean --version
    lake --no-ansi --wfail build
    lake env lean Check.lean > "$work/lean.txt" || { cat "$work/lean.txt" >&2; exit 1; }
    diff -u reference/lean.txt "$work/lean.txt"
    printf 'Lean: theorem statements and axiom reports match.\n'
fi
if [ "$mode" != lean ]; then
    "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror cpp/check.cpp -o "$work/check37"
    "$work/check37" > "$work/cpp.txt"
    diff -u reference/cpp.txt "$work/cpp.txt"
    printf 'C++: all finite checks passed and the output matches.\n'
fi
