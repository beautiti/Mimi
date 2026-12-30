#!/bin/bash
# usage: check.sh OUTDIR   External checkers on the 4558 records: Lean kernel, CaDiCaL, drat-trim, cake_lpr.
# Stops at the first error. Runs on the raw records only.
set -euo pipefail
mkdir -p "$1"; O=$(cd "$1" && pwd); cd "$(dirname "$0")"; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
D="${TOOLDIR:-$HOME/t}"
LEAN=$D/lean-4.15.0-linux/bin/lean CADICAL=$D/cadical/build/cadical DRAT=$D/drat-trim/drat-trim CAKE=$D/cake_lpr/cake_lpr
no() { echo "EXTERNAL CHECK STOPPED: $1"; exit 1; }
py() { python3 -I "$@"; }
# Lean: chi_D and verify_answers
py gen_lean_chi_D.py > "$O/chi_D.lean"
py gen_lean_verify_answers.py S1,S2,S3,S4,S5,S6 "$O/chi_D.lean" > "$O/verify_answers_S1-S6.lean"
py gen_lean_verify_answers.py S7,S8,S9,S10 "$O/chi_D.lean" > "$O/verify_answers_S7-S10.lean"
py gen_lean_verify_answers.py S11 "$O/chi_D.lean" > "$O/verify_answers_S11.lean"
lean() { ( cd "$(dirname "$1")"; r=0; "$LEAN" "$(basename "$1")" > "$2" 2>&1 || r=$?; echo "exit $r" >> "$2" ); }
lean "$O/verify_answers_S1-S6.lean" "$O/verify_answers_S1-S6.lean.txt" & lean "$O/verify_answers_S7-S10.lean" "$O/verify_answers_S7-S10.lean.txt" &
lean "$O/verify_answers_S11.lean" "$O/verify_answers_S11.lean.txt" & wait
lean "$O/chi_D.lean" "$O/chi_D.lean.txt"
for f in chi_D verify_answers_S1-S6 verify_answers_S7-S10 verify_answers_S11; do
  t="$O/$f.lean.txt"; [ "$(tail -1 "$t")" = "exit 0" ] || no "Lean rejected $f"
  if grep -qE 'error|sorry|depends on axioms' "$t"; then no "$f: error or axiom"; fi
  [ "$(grep -c '^theorem' "$O/$f.lean")" = "$(grep -c 'does not depend on any axioms' "$t")" ] || no "$f: not every theorem was checked"
done
# SAT chain: is there a record that breaks its bounds, an order or the Abc rule?
py gen_cnf_chi_D.py all "$W/all.ids" > "$W/all.cnf"; py gen_cnf_chi_D.py accepted "$W/accepted.ids" > "$O/accepted.cnf"
r=0; "$CADICAL" "$W/all.cnf" > "$W/all.log" || r=$?
r=0; "$CADICAL" "$O/accepted.cnf" "$W/p.drat" --no-binary > "$W/accepted.log" || r=$?
k=$(awk '/^v /{for(i=2;i<=NF;i++) if($i>0) print $i}' "$W/all.log" | sort -n | sed -n 1p)
found=$(cut -d: -f2 "$W/all.ids" | xargs -n1 | sed -n "${k}p"); n=$(cut -d' ' -f1 "$W/accepted.ids")
awk -F'\t' '$NF=="0"{print $1}' ../output/chi_D/records.tsv | grep -qx "$found" || no "the record CaDiCaL found is not among the rejected ones"
{
  echo "CaDiCaL, is there an illegal record among all $(cut -d' ' -f1 "$W/all.ids"): $(grep '^s ' "$W/all.log")"
  echo "record found: id $found"
  echo "CaDiCaL, is there an illegal record among the $n accepted: $(grep '^s ' "$W/accepted.log")"
  echo "drat-trim on its proof: $("$DRAT" "$O/accepted.cnf" "$W/p.drat" -L "$O/accepted.lrat" -t 300 | tr '\r' '\n' | grep '^s ')"
  echo "cake_lpr on the certificate: $("$CAKE" "$O/accepted.cnf" "$O/accepted.lrat")"
} > "$O/sat_chain.txt"
cat "$O/sat_chain.txt"
for x in 'illegal record among all 4558: s SATISFIABLE' 'accepted: s UNSATISFIABLE' 'proof: s VERIFIED' 'certificate: s VERIFIED UNSAT'; do grep -q "$x\$" "$O/sat_chain.txt" || no "SAT chain: $x"; done
echo "EXTERNAL CHECK PASSED: $(cat "$O"/{chi_D,verify_answers*}.lean.txt | grep 'does not depend on any axioms' | sort -u | wc -l) different Lean theorems, no axioms ; certificate accepted by drat-trim and cake_lpr"
