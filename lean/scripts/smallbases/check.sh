#!/bin/bash
# Builds the libraries for the bases 2, 3 and 4 and the library KappaP, checks the axioms of the public theorems and scans the sources.
cd "$(dirname "$0")/../.." || exit 2
LIBS="B3Block B3High B3Level B4Block B4Level B2Level B2Cons KappaP SmallBases"
OUT=$(lake build Palprimes $LIBS 2>&1) || { echo "$OUT" | grep -A20 -E '^(✖|error)' | head -60; echo "FAIL: build"; exit 1; }
echo "build ok: $(echo "$OUT" | tail -1)"
AX=$(lake env lean scripts/axioms.lean 2>&1) || { echo "$AX"; echo "FAIL: axioms.lean"; exit 1; }
AX=$(echo "$AX" | tr '\n' ' ' | sed "s/ '/\n'/g" | tr -s ' '); echo "$AX"
N=$(grep -c '^#print axioms' scripts/axioms.lean)
G=$(echo "$AX" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")
[ "$N" -eq "$G" ] || { echo "FAIL: $G of $N theorems have exactly the standard axioms"; exit 1; }
echo "axioms ok: $G of $N theorems use propext, Classical.choice, Quot.sound only"
# the challenges of the comparator state the theorems with sorry, on purpose
F=$(find $LIBS -name '*.lean' ! -path SmallBases/Audit/Challenge.lean ! -path KappaP/Audit/Challenge.lean)
if grep -nE '\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial|reduceBool|reduceNat|ofReduceBool|trustCompiler|initialize|builtin_initialize|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|run_cmd|run_elab|run_meta|csimp)\b|#eval|\bdebug\.' $F; then
  echo "FAIL: source scan"; exit 1; fi
echo "source scan ok: $(echo $F | wc -w) files, $(cat $F | wc -l) lines"
