#!/bin/bash
# driver.sh: resumable clean-copy driver (design D181). One module per gated launch.
set -u
CC=<WORK>
SRC=$CC/src; OUT=$CC/out; mkdir -p "$OUT/LRSpectrumFull"
GATE=<GATE>
TC=<TOOLCHAIN_BIN>
LP="$OUT"; for p in "$CC"/mlproj/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
echo "LEAN_PATH=$LP"
for d in ${LP//:/ }; do [ "$d" != "$OUT" ] && [ -e "$d/LRSpectrumFull" ] && { echo "SHADOW $d"; exit 2; }; done
case "$LP" in *lean-mathlib*) echo "DEV TREE ON PATH"; exit 2;; esac
ORDER=$(sed -n '/^ORDER=/,/NPComplete"/p' "$SRC/scripts/check_lean.sh" | tr -d '\\"' | sed 's/ORDER=//' | tr -s ' \n' '\n' | grep -v '^$')
[ "$(echo "$ORDER" | wc -l | tr -d ' ')" = 88 ] || { echo "ORDER != 88"; exit 2; }
JOBS="$(echo "$ORDER" | sed 's|^|LRSpectrumFull/|') CheckAxioms LRSpectrumFull/AxiomAudit"
ok(){ awk -F'\t' -v m="$1" '$1==m && $5==0' "$CC/ledger.tsv" | grep -q .; }
for J in $JOBS; do
  [ -f "$CC/STOP" ] && { echo "STOP file, halting before $J"; exit 0; }
  ok "$J" && continue
  for d in $(grep -h '^import LRSpectrumFull\.' "$SRC/lean/$J.lean" | sed 's/import LRSpectrumFull\.//'); do
    ok "LRSpectrumFull/$d" && [ -f "$OUT/LRSpectrumFull/$d.olean" ] || { echo "MISSING DEP $d for $J"; exit 3; }
  done
  case $J in LRSpectrumFull/LonelyNPCert10|LRSpectrumFull/LonelyNPCoprime) NEED=10;; *) NEED=7;; esac
  while :; do
    [ -f "$CC/STOP" ] && { echo "STOP file, halting before $J"; exit 0; }
    DG=$(df -g /System/Volumes/Data | awk 'NR==2{print $4}')
    USED=$(ps -axo rss=,comm= | awk '$2 ~ /(\/lean|\/lake)$/ {s+=$1} END{print int(s/1048576)}')
    OURS=$(ps -axo command= | grep -Ec '^(lean |bash .*lean_gate.sh|bash .*launch_oneoff).*cleancopy_v140')
    if [ "$DG" -ge 8 ] && [ $((USED+NEED)) -le 15 ] && [ "$OURS" = 0 ]; then break; fi
    echo "$(date +%T) WAITING $J disk=${DG}G leanRSS=${USED}G need=${NEED}G ours=$OURS"
    printf '%s\tWAITING\t%s\n' "$J" "$(date +%T)" >> "$CC/waiting.log"
    sleep 60
  done
  K=1; while [ -e "$CC/logs/$(basename $J)_a$K.watch" ]; do K=$((K+1)); done; N=$(basename $J)_a$K
  O="$OUT/$J.olean"; [ "$J" = CheckAxioms ] && O="$OUT/CheckAxioms.olean"
  T0=$(date +%s)
  echo "$(date +%T) START $J as $N"
  bash "$GATE" 12000 "$CC/logs" "$N" env LEAN_PATH="$LP" PATH="$TC:$PATH" \
       bash -c 'cd "$1/lean" && exec lean --root=. -o "$2" "$3.lean"' _ "$SRC" "$O" "$J"
  EX=$(sed -n 's/^exit=\([0-9]*\).*/\1/p' "$CC/logs/$N.watch" | tail -1)
  PK=$(sed -n 's/.*rss=\([0-9]*\)MB.*/\1/p' "$CC/logs/$N.watch" | sort -n | tail -1)
  grep -q 'WATCHDOG KILL' "$CC/logs/$N.watch" && EX=w${EX:-x}
  if grep -q 'error' "$CC/logs/$N.out" "$CC/logs/$N.err" && [ "${EX:-}" = 0 ]; then EX=errtext; fi
  if [ "${EX:-}" = 0 ] && [ -f "$O" ] && [ "$(stat -f %m "$O")" -ge "$T0" ]; then
    printf '%s\t%s\t%s\t%s\t0\t%s\t%s\t%s\t%s\n' "$J" $K $T0 $(date +%s) "${PK:-0}" $(stat -f %z "$O") \
      $(shasum -a 256 "$O" | cut -c1-64) $(shasum -a 256 "$SRC/lean/$J.lean" | cut -c1-64) >> "$CC/ledger.tsv"
    echo "$(date +%T) OK $J peak=${PK}MB"
  else
    printf '%s\t%s\t%s\t%s\t%s\t%s\t-\t-\t-\n' "$J" $K $T0 $(date +%s) "${EX:-none}" "${PK:-0}" >> "$CC/ledger.tsv"
    [ -f "$O" ] && mv "$O" "$O.failed_a$K"
    echo "$(date +%T) FAIL $J exit=${EX:-none}"
    exit 4
  fi
done
echo ALLDONE
