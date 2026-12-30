#!/bin/bash
# Strict gate for Tryy2. usage: gate.sh PACKAGE_DIR [noaudit]   (PACKAGE_DIR/../input holds the raw file)
# Stops at the FIRST error with exit 1. noaudit: used in the run itself, before the examiner's report exists.
set -uo pipefail
cd "${1:?usage: gate.sh PACKAGE_DIR [noaudit]}" || exit 1
stop() { echo "GATE STOPPED: $1"; exit 1; }
ok() { echo "gate ok: $1"; }
R=../input/jspreadsheet.xlsx G=../input/stage2_colex_formal.csv
[ "$(sha256sum < $R)" = "92ef2eb42de4452b2d7c820d5cfc43b9dfbfdc67d068a8ec71a5e854cfba4c3a  -" ] || stop "raw file is not the locked file"
[ "$(sha256sum < $G)" = "fd6e00da249cae3b6180d43fc2f699ec4bda6b2554977912154485831871eb7e  -" ] || stop "stage2 file changed"
ok "raw file and stage2 have the locked fingerprints"
sha256sum -c --quiet --strict SHA256SUMS >&2 || stop "a file differs from SHA256SUMS"
diff <(find . -type f ! -name SHA256SUMS ! -name RUN.log ! -name AUDIT.txt | LC_ALL=C sort) <(cut -c67- SHA256SUMS) >&2 || stop "a file is missing or not listed"
ok "every file is listed and unchanged"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for m in chi_D verify_answers; do
  mkdir "$T/$m"
  python3 -I verify_answers_4558.py $m $R $G input/DEFINITIONS_KIM2.md input/SYSTEM_MAP_FORMAL.md "$T/$m" > "$T/$m/stdout.txt" 2> "$T/$m/stderr.txt"
  echo $? > "$T/$m/exitcode.txt"
  [ "$(cat "$T/$m/exitcode.txt")" -le 1 ] || stop "$m did not run to its end"
  diff -r "$T/$m" "output/$m" >&2 || stop "$m: output is not reproduced byte for byte"
  [ "$(tail -n +2 output/chi_D/records.tsv | wc -l)" = 4558 ] || stop "not all 4558 records are in the output"
  ok "$m rerun, output identical byte for byte"
done
if [ "${2:-}" != noaudit ]; then
  [ -f AUDIT.txt ] || stop "no examiner report"
  for f in SHA256SUMS RUN.log; do grep -qF "$(sha256sum < $f | cut -d' ' -f1)" AUDIT.txt || stop "the examiner report is not about this $f"; done
  grep -qx 'VERDICT: PASS' AUDIT.txt || stop "the examiner did not approve"
  ok "examiner report covers this package and approves it"
fi
echo "GATE PASSED"
