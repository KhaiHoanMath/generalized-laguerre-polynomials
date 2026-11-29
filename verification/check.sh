#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Capture the parser's exit status before attempting any cache download.
mathlib_imports=$(python3 verification/source_modules.py mathlib-imports)
imports=()
while IFS= read -r name; do
  if [[ -n "$name" ]]; then imports+=("$name"); fi
done <<< "$mathlib_imports"
if [[ "${1:-}" == "--fetch-cache" ]]; then
  lake exe cache get "${imports[@]}"
fi
# Check every local source and both entry points using ordinary Lake traces.
# Rebuild stale modules sequentially in dependency order to bound peak memory.
python3 verification/build_modules.py
printf 'Checking public theorem contracts\n'
lake env lean verification/Statements.lean
printf 'Auditing every declaration and its transitive axioms\n'
lake env lean verification/Audit.lean
printf 'Recomputing the independent Appendix B certificate\n'
python3 verification/appell_certificate.py
