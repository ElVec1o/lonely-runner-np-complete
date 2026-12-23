#!/bin/bash
# Compile the 88 Lean modules, the axiom check and the full axiom audit with raw `lean`, one process at a time.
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
ORDER="LonelyNPReg2 LonelyNPCnf LonelyNPCert10Data LonelyNP CxCore CxBSM LonelyNPWindow LonelyNPSharp \
LonelyNPRegime LonelyNPReg2b LonelyNPPin LonelyNPDP LonelyNPCoprime TM2P CxNP CxLib CxCost CxBSM2 \
TM2Q TM2Pb LonelyNPSearch2 LonelyNPSearch LonelyNPHunter2 LonelyNPHunter LonelyNPFixed \
LonelyNPCert10 LonelySpec LonelyNPWide LonelyNPGap LonelyNPDP2 CxRed CxBSM3 TM2Qb LonelyNPHunter3 \
LonelyNPCop110 LonelySpec2 LonelyNPGap2 CxGap CxBSM3b TM2R TM2S LonelyNPHunter4 LonelyNPNS2c \
LonelyNPNS CxGap2 CxBSM3c LonelyNPNS2 CxGap3 CxBSM4 LonelyNPNS2b LonelyNPCnf2 CxGap4 CxBSM4b CxGap5 \
CxBSM5 CxGap5b CxBSM5b CxGap5c CxBSM5c CxGap5d CxBSM5d CxGapExp CxBSM5e CxBSM6 TM2T CxBSM7 CxBSM7b \
CxBSM8 CxBSM7c CxBSM8b CxBSM8c CxBSM9 TM2U TM2V \
TM2W KarpSS KarpX1 KarpCSP CLDefs CLStep CLInst CLInst2 CLSound CLSound2 CLComplete CLComplete2 CLPTime NPComplete"
for F in $ORDER; do
  echo "== LRSpectrumFull/$F"; lean --root=. -o "$OUT/LRSpectrumFull/$F.olean" "LRSpectrumFull/$F.lean"
done
echo "== CheckAxioms"; lean --root=. -o "$OUT/CheckAxioms.olean" CheckAxioms.lean
echo "== AxiomAudit (fails to compile if any theorem uses a non-standard axiom)"
lean --root=. -o "$OUT/LRSpectrumFull/AxiomAudit.olean" LRSpectrumFull/AxiomAudit.lean
