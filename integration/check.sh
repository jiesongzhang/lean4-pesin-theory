#!/usr/bin/env bash
# Run after building both repositories with Lean 4.36.0.
set -euo pipefail
pesin_root="$(cd "$(dirname "${BASH_SOURCE[0]}")"/.. && pwd)"
cd "${1:?Supply the path to a built lean4-ledrappier-young checkout}"
lake env bash -c '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  lean -DwarningAsError=true "$1/integration/LedrappierYoung.lean"
' bash "$pesin_root"
