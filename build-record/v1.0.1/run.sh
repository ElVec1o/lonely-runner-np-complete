#!/bin/bash
# usage: run.sh NAME   (np|sharp|regime|axioms) ; compiles the clean scratch copy with raw lean
cd <repo>/out/scratch
export LEAN_PATH=$(cat <logdir>/leanpath.txt)
case $1 in
 np) F=LonelyRunnerNP/LonelyNP;;
 sharp) F=LonelyRunnerNP/LonelyNPSharp;;
 regime) F=LonelyRunnerNP/LonelyNPRegime;;
 axioms) F=CheckAxioms;;
esac
O=<repo>/out/oleans/$F.olean; mkdir -p $(dirname $O)
exec $HOME/.elan/toolchains/leanprover--lean4---v4.30.0/bin/lean --root=. -o $O $F.lean
