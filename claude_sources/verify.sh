#!/bin/bash
# usage: verify.sh OUTDIR ; needs LEAN CADICAL DRAT CAKE in the environment
: "${LEAN:?}" "${CADICAL:?}" "${DRAT:?}" "${CAKE:?}"
set -euo pipefail
mkdir -p "$1"; O=$(cd "$1" && pwd); cd "$(dirname "$0")"; T=$(mktemp -d)
SPEC=f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f
HEAD="Spec SHA-256: $SPEC"
[ "$(sha256sum "../Asa’s/LOCKED_SPEC.md" | cut -d' ' -f1)" = $SPEC ]
lean_all() { # DIR LOG : compile every module, then the axiom check
  ( cd "$1"; export LEAN_PATH=.; for f in Definition Species Example Patterns; do "$LEAN" -o $f.olean $f.lean; done; "$LEAN" Check.lean ) > "$2" 2>&1; }
mkdir "$T/ok" "$T/bad"; cp lean/*.lean "$T/ok"
{ echo "$HEAD"; "$LEAN" --version; } > "$O/LEAN_OUTPUT.txt"
lean_all "$T/ok" "$T/lean.log" || { cat "$T/lean.log"; exit 1; }
cat "$T/lean.log" >> "$O/LEAN_OUTPUT.txt"
grep -q 'AXIOM CHECK PASSED' "$T/lean.log"; ! grep -qE 'error|sorry' "$T/lean.log"
# negative control: a smuggled axiom must be rejected
cp "$T"/ok/*.lean "$T/bad"; echo 'axiom Asa.cheat : False' >> "$T/bad/Patterns.lean"
if lean_all "$T/bad" "$T/bad.log"; then echo "axiom gate is broken"; exit 1; fi
grep -q 'axiom declared: Asa.cheat' "$T/bad.log"
python3 forb_cnf.py 6 16 > "$O/forb.cnf"; python3 forb_cnf.py 6 15 > $T/sat.cnf
r=0; "$CADICAL" $T/sat.cnf > $T/sat.log || r=$?; [ $r = 10 ]
r=0; "$CADICAL" "$O/forb.cnf" $T/forb.drat --no-binary > $T/unsat.log || r=$?; [ $r = 20 ]
"$DRAT" "$O/forb.cnf" $T/forb.drat -L "$O/forb.lrat" > $T/drat.log || true; tr '\r' '\n' < $T/drat.log > $T/drat.txt; grep -qx 's VERIFIED' $T/drat.txt
"$CAKE" "$O/forb.cnf" "$O/forb.lrat" > $T/cake.log; grep -qx 's VERIFIED UNSAT' $T/cake.log
# negative control: a certificate cut in half must be rejected
head -c $(( $(stat -c %s "$O/forb.lrat") / 2 )) "$O/forb.lrat" > $T/bad.lrat
"$CAKE" "$O/forb.cnf" $T/bad.lrat > $T/bad.log 2>&1 || true; ! grep -q 's VERIFIED UNSAT' $T/bad.log
{ echo "$HEAD"; echo "date: $(date -u +%FT%TZ)"; echo "commit: ${GITHUB_SHA:-local}"
  echo "run: ${GITHUB_SERVER_URL:-}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID:-local}"
  echo "forb(6,feedback): 15 arcs -> $(grep '^s ' $T/sat.log)"; echo "forb(6,feedback): 16 arcs -> $(grep '^s ' $T/unsat.log)"
  echo "drat-trim: $(grep '^s ' $T/drat.txt)"; echo "cake_lpr: $(cat $T/cake.log)"
  echo "damaged certificate: rejected"; echo "smuggled axiom: rejected"; grep -o "AXIOM CHECK PASSED.*" "$T/lean.log"
  echo "SHA-256:"; sha256sum lean/*.lean forb_cnf.py verify.sh; (cd "$O"; sha256sum LEAN_OUTPUT.txt forb.cnf forb.lrat); } | tee "$O/RUN.txt"
