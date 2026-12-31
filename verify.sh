#!/bin/sh
# ./verify.sh        quick checks, Python standard library only
# ./verify.sh full   adds all pairs of orders on five goods, and the Lean proofs
set -eu
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
MODE="${1:-quick}"
case "$MODE" in quick|full) ;; *) echo "usage: ./verify.sh [quick|full]"; exit 2;; esac

echo "== worked example";            "$PYTHON" -O checks/example.py
echo "== where the promise fails";   "$PYTHON" -O checks/boundary.py
echo "== the method";                "$PYTHON" -O checks/method.py
echo "== controls (must fail)"
if OUT="$("$PYTHON" -O checks/control.py)"; then
  printf '%s\n' "$OUT"; echo "FAILED: a control passed"; exit 1
fi
printf '%s\n' "$OUT"
[ "$(printf '%s\n' "$OUT" | grep -c '^control fails as it should')" -eq 4 ] || { echo "FAILED: controls"; exit 1; }
[ "$MODE" = quick ] && { echo "QUICK CHECKS PASSED"; exit 0; }

echo "== all pairs of orders, up to five goods"; "$PYTHON" -O checks/threshold.py
echo "== Lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cd lean
[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get
lake build
OUT="$(lake env lean Check.lean)"
printf '%s\n' "$OUT"
N="$(printf '%s\n' "$OUT" | grep -c 'depends on axioms' || true)"
[ "$N" -eq 26 ] || { echo "FAILED: expected 26 axiom reports, got $N"; exit 1; }
if printf '%s' "$OUT" | tr '\n' ' ' | grep -o 'axioms: *\[[^]]*\]' | sed 's/axioms: *\[//; s/\]//' | tr ',' '\n' \
   | sed 's/^ *//; s/ *$//' | grep -v -x -e propext -e Classical.choice -e Quot.sound; then
  echo "FAILED: unexpected axiom"; exit 1
fi
if grep -n -E '^axiom|:= *sorry|by *sorry|^ *sorry|by *native_decide|^ *native_decide' Orders.lean Boundary.lean Check.lean; then echo "FAILED: gap"; exit 1; fi
echo "axioms: 26 results, only propext, Classical.choice, Quot.sound"
if OUT="$(lake env lean MustFail.lean 2>&1)"; then echo "FAILED: false statements accepted"; exit 1; fi
[ "$(printf '%s\n' "$OUT" | grep -c 'is false')" -eq 2 ] || { printf '%s\n' "$OUT"; echo "FAILED: unexpected errors"; exit 1; }
echo "false statements: both rejected"
echo "FULL CHECKS PASSED"
