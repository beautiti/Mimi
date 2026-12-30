#!/bin/bash
# usage: verify.sh OUTDIR ; needs LEAN CADICAL DRAT CAKE in the environment
set -euo pipefail
cd "$(dirname "$0")"; O=$1; mkdir -p "$O"
SPEC=f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f
HEAD="Spec SHA-256: $SPEC"
[ "$(sha256sum "../Asa’s/LOCKED_SPEC.md" | cut -d' ' -f1)" = $SPEC ]
{ echo "$HEAD"; "$LEAN" --version; "$LEAN" lean/Definition.lean; } > "$O/LEAN_OUTPUT.txt"
! grep -qE 'sorryAx|error:|ofReduceBool' "$O/LEAN_OUTPUT.txt"
[ "$(grep -cE "axioms" "$O/LEAN_OUTPUT.txt")" = 11 ]
python3 forb_cnf.py 6 16 > "$O/forb.cnf"; python3 forb_cnf.py 6 15 > /tmp/sat.cnf
r=0; "$CADICAL" /tmp/sat.cnf > /tmp/sat.log || r=$?; [ $r = 10 ]
r=0; "$CADICAL" "$O/forb.cnf" /tmp/forb.drat --no-binary > /tmp/unsat.log || r=$?; [ $r = 20 ]
"$DRAT" "$O/forb.cnf" /tmp/forb.drat -L "$O/forb.lrat" > /tmp/drat.log || true; tr '\r' '\n' < /tmp/drat.log > /tmp/drat.txt; grep -qx 's VERIFIED' /tmp/drat.txt
"$CAKE" "$O/forb.cnf" "$O/forb.lrat" > /tmp/cake.log; grep -qx 's VERIFIED UNSAT' /tmp/cake.log
# negative control: a certificate cut in half must be rejected
head -c $(( $(stat -c %s "$O/forb.lrat") / 2 )) "$O/forb.lrat" > /tmp/bad.lrat
"$CAKE" "$O/forb.cnf" /tmp/bad.lrat > /tmp/bad.log 2>&1 || true; ! grep -q 's VERIFIED UNSAT' /tmp/bad.log
{ echo "$HEAD"; echo "date: $(date -u +%FT%TZ)"; echo "commit: ${GITHUB_SHA:-local}"
  echo "run: ${GITHUB_SERVER_URL:-}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID:-local}"
  echo "forb(6,feedback): 15 arcs -> $(grep '^s ' /tmp/sat.log)"; echo "forb(6,feedback): 16 arcs -> $(grep '^s ' /tmp/unsat.log)"
  echo "drat-trim: $(grep '^s ' /tmp/drat.txt)"; echo "cake_lpr: $(cat /tmp/cake.log)"
  echo "damaged certificate: rejected"
  echo "SHA-256:"; sha256sum lean/Definition.lean forb_cnf.py verify.sh; (cd "$O"; sha256sum LEAN_OUTPUT.txt forb.cnf forb.lrat); } | tee "$O/RUN.txt"
