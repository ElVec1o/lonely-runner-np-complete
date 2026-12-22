#!/bin/bash
# usage: run.sh NAME  (compiles one module; LEAN_PATH from leanpath.txt)
cd <repo>/lean
export LEAN_PATH=$(cat <logdir>/leanpath.txt)
case $1 in
 np) F=LonelyRunnerNP/LonelyNP;;
 sharp) F=LonelyRunnerNP/LonelyNPSharp;;
 axioms) F=CheckAxioms;;
esac
O=<logdir>/oleans/$F.olean; mkdir -p $(dirname $O)
exec $HOME/.elan/toolchains/leanprover--lean4---v4.30.0/bin/lean --root=. -o $O $F.lean
