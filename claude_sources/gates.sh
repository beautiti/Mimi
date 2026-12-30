#!/bin/bash
# usage: gates.sh ROOT
# Gates that need nothing but python3 and coreutils. Exit 0 = pass, 1 = fail.
# The full chain (Lean, CaDiCaL, drat-trim, cake_lpr) lives in verify.sh / CI.
set -uo pipefail
R="${1:?usage: gates.sh ROOT}"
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

# F   the full chain, only when all four tools are present
if [ -n "${LEAN:-}" ] && [ -n "${CADICAL:-}" ] && [ -n "${DRAT:-}" ] && [ -n "${CAKE:-}" ] \
   && [ -x "${LEAN:-/nonexistent}" ] && [ -x "${CADICAL:-/nonexistent}" ] \
   && [ -x "${DRAT:-/nonexistent}" ] && [ -x "${CAKE:-/nonexistent}" ]; then
  o=$(mktemp -d)
  if "$R/claude_sources/verify.sh" "$o" > "$o/log" 2>&1; then ok "F  full chain (8 gates)"
  else bad "F  full chain failed; log: $o/log"; fi
else
  printf '  --    F  full chain skipped: LEAN/CADICAL/DRAT/CAKE not all present (CI runs it)\n' >&2
fi

exit $fail
