#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' Laguerre/*.lean | sort -u)
if [[ "${1:-}" == "--fetch-cache" ]]; then
  lake exe cache get "${imports[@]}"
fi
lake build
lake env lean verification/Audit.lean
python3 verification/appell_certificate.py
