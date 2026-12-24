#!/bin/bash
CC=<WORK>
GATE=<GATE>
TC=<TOOLCHAIN_BIN>
mkdir -p $CC/neg/out $CC/neg/logs
for M in NegSorry NegND NegAuditBoth NegAuditS NegAuditN NegAuditMissing; do
  bash $GATE 12000 $CC/neg/logs ${M}_a1 env LEAN_PATH=$CC/neg/out PATH=$TC:$PATH bash -c 'cd "$1/neg" && exec lean --root=. -o "$1/neg/out/$2.olean" "$2.lean"' _ $CC $M
  echo "$M $(sed -n 's/^exit=\([0-9]*\).*/\1/p' $CC/neg/logs/${M}_a1.watch)" >> $CC/neg/result.txt
done
echo NEGDONE >> $CC/neg/result.txt
