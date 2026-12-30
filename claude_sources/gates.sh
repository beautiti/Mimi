#!/bin/bash
# usage: gates.sh ROOT [fast]   exit 0 = pass, 1 = fail
#   full (default)  G1-G5 and F -- the whole chain, about 35 s
#   fast            G1-G4 only  -- textual and reproducibility gates, under 1 s
# G1-G4 need nothing but python3 and coreutils.
# G5 and F need Lean, CaDiCaL, drat-trim and cake_lpr: taken from the environment,
# else from TOOLDIR (default ~/t). Install them with install_tools.sh.
set -uo pipefail
R="${1:?usage: gates.sh ROOT [fast]}"
MODE="${2:-full}"
SPEC=f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f
ANCHORS=(.github/workflows/verify.yml claude_sources/verify.sh claude_sources/forb_cnf.py
         claude_sources/lean/Check.lean claude_sources/lean/Definition.lean
         claude_sources/lean/Species.lean claude_sources/lean/Example.lean
         claude_sources/lean/Patterns.lean)
fail=0
ok()  { printf '  ok    %s\n' "$1" >&2; }
bad() { printf '  FAIL  %s\n' "$1" >&2; fail=1; }

# A tree with neither the spec nor the sources is not a spec tree (e.g. the bare
# default branch). Nothing to gate; say so and pass.
if [ ! -e "$R/Asa’s/LOCKED_SPEC.md" ] && [ ! -d "$R/claude_sources" ]; then
  printf '  skip  no spec tree here, nothing to gate\n' >&2; exit 0
fi

# Tools: from the environment, or from TOOLDIR (default ~/t) as install_tools.sh lays them out.
D="${TOOLDIR:-$HOME/t}"
: "${LEAN:=$D/lean-4.15.0-linux/bin/lean}" "${CADICAL:=$D/cadical/build/cadical}"
: "${DRAT:=$D/drat-trim/drat-trim}" "${CAKE:=$D/cake_lpr/cake_lpr}"
export LEAN CADICAL DRAT CAKE
missing=""
for v in LEAN CADICAL DRAT CAKE; do [ -x "${!v}" ] || missing="$missing $v"; done
[ "$MODE" = fast ] && missing=" (fast mode)"

# G1  the locked spec is byte-identical to the fingerprint every file cites
f="$R/Asa’s/LOCKED_SPEC.md"
if [ ! -f "$f" ]; then bad "G1 Asa’s/LOCKED_SPEC.md is missing"
elif [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$SPEC" ]; then ok "G1 spec fingerprint"
else bad "G1 spec fingerprint changed: $(sha256sum "$f" | cut -d' ' -f1)"; fi

# G2  forb.cnf is reproducible from its generator, byte for byte
if [ -f "$R/claude_sources/forb_cnf.py" ] && [ -f "$R/Asa’s/forb.cnf" ]; then
  t=$(mktemp)
  if python3 "$R/claude_sources/forb_cnf.py" 6 16 > "$t" 2>/dev/null && cmp -s "$t" "$R/Asa’s/forb.cnf"
  then ok "G2 forb.cnf reproducible"; else bad "G2 forb.cnf does not match forb_cnf.py 6 16"; fi
  rm -f "$t"
else bad "G2 forb_cnf.py or forb.cnf is missing"; fi

# G3  every anchor file still cites the same fingerprint
m=0
for a in "${ANCHORS[@]}"; do
  [ -f "$R/$a" ] || { bad "G3 anchor missing: $a"; continue; }
  grep -qF "$SPEC" "$R/$a" || { bad "G3 anchor does not cite the spec: $a"; m=1; }
done
[ $m = 0 ] && ok "G3 ${#ANCHORS[@]} anchors cite the spec"

# G4  no sorry, no hand-declared axiom in the Lean sources
if compgen -G "$R/claude_sources/lean/*.lean" > /dev/null; then
  s=$(grep -lnE '\bsorry\b' "$R"/claude_sources/lean/*.lean 2>/dev/null)
  x=$(grep -lnE '^[[:space:]]*axiom[[:space:]]' "$R"/claude_sources/lean/*.lean 2>/dev/null)
  [ -n "$s" ] && bad "G4 sorry found in: $s"
  [ -n "$x" ] && bad "G4 axiom declared in: $x"
  [ -z "$s" ] && [ -z "$x" ] && ok "G4 no sorry, no declared axiom"
else bad "G4 no Lean sources found"; fi

# G5  the committed certificate itself is accepted by cake_lpr, and a damaged one is not
if [ -z "$missing" ] && [ -f "$R/Asa’s/forb.cnf" ] && [ -f "$R/Asa’s/forb.lrat" ]; then
  if "$CAKE" "$R/Asa’s/forb.cnf" "$R/Asa’s/forb.lrat" 2>/dev/null | grep -qx 's VERIFIED UNSAT'; then
    h=$(mktemp); head -c $(( $(stat -c %s "$R/Asa’s/forb.lrat") / 2 )) "$R/Asa’s/forb.lrat" > "$h"
    if "$CAKE" "$R/Asa’s/forb.cnf" "$h" 2>&1 | grep -qx 's VERIFIED UNSAT'
    then bad "G5 damaged certificate was accepted -- the checker is broken"
    else ok "G5 committed certificate verified, damaged copy rejected"; fi
    rm -f "$h"
  else bad "G5 committed Asa’s/forb.lrat is not a valid certificate for forb.cnf"; fi
elif [ "$MODE" = fast ]; then printf '  --    G5 deferred to pre-push\n' >&2
else printf '  --    G5 skipped: cake_lpr not present\n' >&2
fi

# F   the full chain, rebuilt from source and re-verified end to end
if [ -z "$missing" ]; then
  o=$(mktemp -d)
  if "$R/claude_sources/verify.sh" "$o" > "$o/log" 2>&1; then
    ok "F  full chain: Lean + axiom gate + CaDiCaL + drat-trim + cake_lpr, 2 negative controls"
  else bad "F  full chain failed; log: $o/log"; fi
elif [ "$MODE" = fast ]; then
  printf '  --    F  deferred to pre-push\n' >&2
else
  bad "F  tools missing:$missing -- run claude_sources/install_tools.sh"
fi

exit $fail
