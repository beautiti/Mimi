#!/bin/bash
# usage: install_tools.sh [TOOLDIR]        default ~/t
# Installs the four verifiers at the exact revisions CI pins. Idempotent:
# a tool that is already built and runnable is left alone.
#   lean      v4.15.0            zip pinned by SHA-256
#   cadical   601d873c…          SAT solver, produces the DRAT certificate
#   drat-trim 2e3b2dc0…          trims DRAT to LRAT
#   cake_lpr  2f20b148…          LRAT checker whose correctness is proved in HOL4
set -euo pipefail
T="${1:-$HOME/t}"; mkdir -p "$T"; cd "$T"
LEAN_SHA=8eceac177fe2e2828f71add0d458e6a91187ce6d4f67d0f0364061b9e3dca59b
have() { [ -x "$1" ]; }

if have "$T/lean-4.15.0-linux/bin/lean"; then echo "lean      already present"
else
  echo "lean      downloading v4.15.0"
  curl -fsSLo lean.zip https://github.com/leanprover/lean4/releases/download/v4.15.0/lean-4.15.0-linux.zip
  echo "$LEAN_SHA  lean.zip" | sha256sum -c -
  unzip -q -o lean.zip && rm -f lean.zip
fi

get() { # OWNER REPO SHA
  if [ ! -d "$2/.git" ]; then git init -q --object-format=sha1 "$2"; fi
  git -C "$2" fetch -q --depth 1 "https://github.com/$1/$2" "$3"
  git -C "$2" checkout -q FETCH_HEAD
  [ "$(git -C "$2" rev-parse HEAD)" = "$3" ] || { echo "$2: revision mismatch" >&2; exit 1; }
}

if have "$T/cadical/build/cadical"; then echo "cadical   already present"
else echo "cadical   building 601d873c"; get arminbiere cadical 601d873c26b9061c6f35a5a39d59a18ed175010e
     ( cd cadical && ./configure >/dev/null && make -j"$(nproc)" >/dev/null ); fi

if have "$T/drat-trim/drat-trim"; then echo "drat-trim already present"
else echo "drat-trim building 2e3b2dc0"; get marijnheule drat-trim 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
     ( cd drat-trim && make drat-trim >/dev/null ); fi

if have "$T/cake_lpr/cake_lpr"; then echo "cake_lpr  already present"
else echo "cake_lpr  building 2f20b148"; get tanyongkiam cake_lpr 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2
     ( cd cake_lpr && make cake_lpr >/dev/null ); fi

cat <<ENV

installed in $T. to run the full chain, export:
  export LEAN=$T/lean-4.15.0-linux/bin/lean CADICAL=$T/cadical/build/cadical \\
         DRAT=$T/drat-trim/drat-trim CAKE=$T/cake_lpr/cake_lpr
or just set TOOLDIR=$T -- gates.sh finds them there on its own.
ENV
