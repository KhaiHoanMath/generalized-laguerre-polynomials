#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
imports=()
while IFS= read -r name; do
  imports+=("$name")
done < <(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' Laguerre/*.lean | sort -u)
if [[ "${1:-}" == "--fetch-cache" ]]; then
  lake exe cache get "${imports[@]}"
fi
# Compile project modules in dependency order to keep the peak memory
# bounded on a standard runner. Mathlib dependencies use the pinned cache.
module_order=$(python3 - <<'PYORDER'
from graphlib import TopologicalSorter
from pathlib import Path
from re import findall
graph = {}
for path in sorted(Path("Laguerre").glob("*.lean")):
    graph["Laguerre." + path.stem] = findall(
        r"(?m)^import (Laguerre[.]\w+)$", path.read_text())
umbrella = set(findall(r"(?m)^import (Laguerre[.]\w+)$", Path("Laguerre.lean").read_text()))
if umbrella != set(graph):
    raise SystemExit("Laguerre.lean must import every project module")
print("\n".join(TopologicalSorter(graph).static_order()))
PYORDER
)
while IFS= read -r module; do
  lake build "$module"
done <<< "$module_order"
lake build
lake env lean verification/Audit.lean
python3 verification/appell_certificate.py
