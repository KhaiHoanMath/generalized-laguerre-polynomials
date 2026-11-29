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
# Compile the project and all five local proof-library roots in dependency order to
# keep peak memory bounded. Mathlib dependencies use the pinned cache.
module_order=$(python3 verification/source_modules.py module-order)
while IFS= read -r module; do
  printf 'Building %s\n' "$module"
  # Cached dependencies replay their warnings on every Lake invocation.
  # Keep the complete sequential gate readable; errors still fail normally.
  lake --log-level=error build "$module"
done <<< "$module_order"
lake --log-level=error build BakerWustholz
lake --log-level=error build
printf 'Checking public theorem contracts\n'
lake env lean verification/Statements.lean
printf 'Auditing every declaration and its transitive axioms\n'
lake env lean verification/Audit.lean
printf 'Recomputing the independent Appendix B certificate\n'
python3 verification/appell_certificate.py
