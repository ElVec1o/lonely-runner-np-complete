#!/bin/bash
# Compile the 36 Lean modules, the axiom check and the full axiom audit with raw `lean`, one process at a time.
# Requires: Lean v4.30.0 (see lean/lean-toolchain) and a Mathlib v4.30.0 checkout with built oleans.
# usage: scripts/check_lean.sh /path/to/mathlib-project   (a Lake project whose .lake/packages holds Mathlib etc.)
# Do NOT run a bare `lake build` if memory is tight: one Lean process of this project was measured at 4 to 10 GB (single module builds up to 10.2 GB).
# The script compiles the modules of lean/LRSpectrumFull in dependency order (the order of lean/LRSpectrumFull.lean is
# NOT a dependency order for every line; the list below is), then CheckAxioms and AxiomAudit.
set -eu
PROJ="${1:?path to a Lake project with Mathlib built in .lake/packages}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/out/oleans"; mkdir -p "$OUT/LRSpectrumFull"
LP="$OUT"; for p in "$PROJ"/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
export LEAN_PATH="$LP"
cd "$ROOT/lean"
ORDER="LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPWide LonelyNPGap LonelyNPGap2 LonelyNPWindow LonelyNPPin LonelySpec LonelySpec2 \
LonelyNPDP LonelyNPDP2 LonelyNPCoprime LonelyNPNS LonelyNPNS2c LonelyNPNS2 LonelyNPNS2b LonelyNPSearch LonelyNPSearch2 LonelyNPReg2 LonelyNPReg2b \
LonelyNPCnf LonelyNPCnf2 CxCore CxNP CxLib CxRed CxGap CxGap2 CxGap3 CxGap4 CxGap5 CxGap5b CxGap5c CxGap5d CxGapExp"
for F in $ORDER; do
  echo "== LRSpectrumFull/$F"; lean --root=. -o "$OUT/LRSpectrumFull/$F.olean" "LRSpectrumFull/$F.lean"
done
echo "== CheckAxioms"; lean --root=. -o "$OUT/CheckAxioms.olean" CheckAxioms.lean
echo "== AxiomAudit (fails to compile if any theorem uses a non-standard axiom)"
lean --root=. -o "$OUT/LRSpectrumFull/AxiomAudit.olean" LRSpectrumFull/AxiomAudit.lean
