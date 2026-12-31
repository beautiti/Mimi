#!/bin/bash
# Gate of the folder poi. usage: gate.sh FOLDER    exit 0 = pass ; stops at the first error with exit 1
# 1. the raw data file is present and byte-identical to the locked file (4,558 records)
# 2. any other file must be listed in SHA256SUMS with its fingerprint, unchanged
# 3. any other file also needs an examiner report, AUDIT.txt, about this SHA256SUMS, with the line VERDICT: PASS
set -uo pipefail
cd "${1:?usage: gate.sh FOLDER}" || exit 1
stop() { echo "POI GATE STOPPED: $1"; exit 1; }
RAW=92ef2eb42de4452b2d7c820d5cfc43b9dfbfdc67d068a8ec71a5e854cfba4c3a
[ -f jspreadsheet.xlsx ] || stop "the raw data file is missing"
[ "$(sha256sum < jspreadsheet.xlsx)" = "$RAW  -" ] || stop "the raw data file was changed"
echo "poi gate ok: raw data file has the locked fingerprint"
others=$(find . ! -type d ! -path ./jspreadsheet.xlsx ! -path ./gate.sh ! -path ./SHA256SUMS ! -path ./AUDIT.txt | LC_ALL=C sort)
if [ -n "$others" ] || [ -e SHA256SUMS ] || [ -e AUDIT.txt ]; then
  [ -f SHA256SUMS ] || stop "files without a SHA256SUMS list: $others"
  diff <(echo "$others") <(cut -c67- SHA256SUMS) || stop "a file is missing or not listed in SHA256SUMS"
  sha256sum -c --quiet --strict SHA256SUMS || stop "a file differs from SHA256SUMS"
  [ -f AUDIT.txt ] || stop "no examiner report"
  grep -qF "$(sha256sum < SHA256SUMS | cut -d' ' -f1)" AUDIT.txt || stop "the examiner report is not about these files"
  grep -qx 'VERDICT: PASS' AUDIT.txt || stop "the examiner did not approve"
  echo "poi gate ok: every other file is listed, unchanged and approved"
else
  echo "poi gate ok: no other files"
fi
echo "POI GATE PASSED"
