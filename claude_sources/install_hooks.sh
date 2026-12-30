#!/bin/bash
# Point this clone at the versioned hooks. Run once per clone -- hooks never
# travel with push or clone, because .git/ is not part of any commit.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
chmod +x .githooks/* claude_sources/gates.sh
git config core.hooksPath .githooks
echo "core.hooksPath = $(git config --get core.hooksPath)"
ls -l .githooks
