#!/bin/bash
# usage: audit.sh   (after RUN.log and SHA256SUMS are final)   writes ../AUDIT.txt
# The installed checkers run again on the finished package. The verdict line is written only if every one of them accepts.
set -euo pipefail
cd "$(dirname "$0")/.."; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; A="$W/AUDIT.txt"; export TZ=UTC
D="${TOOLDIR:-$HOME/t}"
{
  echo "Audit report of Tryy2, written by a script from the output of the installed checkers. $(date -u +%FT%TZ)"
  echo "The checkers (Lean, CaDiCaL, drat-trim, cake_lpr) verify the computation. The scripts, this one included, were written by Claude ;"
  echo "no person and no agent has reviewed them. Not checked by Lean: the enumeration of all 13,983,816 six-sets (section 3-ENGINE)."
  echo
  echo "about SHA256SUMS $(sha256sum < SHA256SUMS | cut -d' ' -f1)"
  echo "about RUN.log    $(sha256sum < RUN.log | cut -d' ' -f1)"
  echo; "$D/lean-4.15.0-linux/bin/lean" --version; echo "cadical $("$D/cadical/build/cadical" --version)"
  sha256sum "$D"/{cadical/build/cadical,drat-trim/drat-trim,cake_lpr/cake_lpr} | sed "s#$D/##"
  echo; bash gate.sh . noaudit
  echo; bash external/check.sh "$W/out"
  diff -r -x accepted.lrat "$W/out" external/out; echo "checker output identical byte for byte to external/out"
  echo "cake_lpr on the certificate in external/out: $("$D/cake_lpr/cake_lpr" external/out/accepted.cnf external/out/accepted.lrat)"
} > "$A" 2>&1 || { cat "$A"; echo "AUDIT STOPPED, no report written"; exit 1; }
grep -qx 'GATE PASSED' "$A" && grep -q '^EXTERNAL CHECK PASSED' "$A" && grep -q 'external/out: s VERIFIED UNSAT$' "$A" || { cat "$A"; echo "AUDIT STOPPED, no report written"; exit 1; }
printf '\nVERDICT: PASS\n' >> "$A"; cp "$A" AUDIT.txt; cat AUDIT.txt
