#!/usr/bin/env bash
set -euo pipefail
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--fetch-cache" ) ]]; then
  printf 'Usage: bash verification/check.sh [--fetch-cache]\n' >&2
  exit 2
fi
cd "$(dirname "$0")/.."
# Capture the parser's exit status before attempting any cache download.
cache_imports=$(python3 verification/source_modules.py cache-imports)
imports=()
while IFS= read -r name; do
  if [[ -n "$name" ]]; then imports+=("$name"); fi
done <<< "$cache_imports"
if [[ "${1:-}" == "--fetch-cache" ]]; then
  lake exe cache get "${imports[@]}"
fi
# Check every local source and both entry points using ordinary Lake traces.
# Rebuild stale modules sequentially in dependency order to bound peak memory.
python3 verification/build_modules.py
printf 'Checking public theorem contracts\n'
# Contract examples are checked directly, outside the imported-module axiom
# traversal. In particular, a `sorry` warning must make this step fail.
lake env lean -DwarningAsError=true verification/Statements.lean
lake env lean -DwarningAsError=true verification/ApplicationStatements.lean
printf 'Auditing every declaration and its transitive axioms\n'
lake env lean -DwarningAsError=true verification/Audit.lean
printf 'Recomputing the independent Appendix B certificate\n'
python3 verification/appell_certificate.py
