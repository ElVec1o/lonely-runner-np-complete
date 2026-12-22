#!/bin/bash
# Compile the two Lean files and the axiom check with raw `lean`, one process at a time.
# Requires: Lean v4.30.0 (see lean/lean-toolchain) and a Mathlib v4.30.0 checkout with built oleans.
# usage: scripts/check_lean.sh /path/to/mathlib-project   (a Lake project whose .lake/packages holds Mathlib etc.)
# Do NOT run a bare `lake build` if memory is tight: one Lean process of this project needs about 3.5 GB.
set -eu
PROJ="${1:?path to a Lake project with Mathlib built in .lake/packages}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/out/oleans"; mkdir -p "$OUT/LonelyRunnerNP"
LP="$OUT"; for p in "$PROJ"/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
export LEAN_PATH="$LP"
cd "$ROOT/lean"
for F in LonelyRunnerNP/LonelyNP LonelyRunnerNP/LonelyNPSharp LonelyRunnerNP/LonelyNPRegime CheckAxioms; do
  echo "== $F"; lean --root=. -o "$OUT/$F.olean" "$F.lean"
done
