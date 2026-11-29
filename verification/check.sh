#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
imports=()
while IFS= read -r name; do
  imports+=("$name")
done < <(python3 - <<'PYCACHE'
from pathlib import Path
from re import findall
imports = set()
for root in ("Laguerre", "PrimeNumberTheoremAnd", "PrimeCycleJordan", "BakerWustholz"):
    for path in Path(root).rglob("*.lean"):
        imports.update(findall(
            r"(?m)^(?:(?:public|private) )?import (Mathlib[.][\w.]+)", path.read_text()))
print("\n".join(sorted(imports)))
PYCACHE
)
if [[ "${1:-}" == "--fetch-cache" ]]; then
  lake exe cache get "${imports[@]}"
fi
# Compile project and all vendored proof libraries in dependency order to
# keep peak memory bounded. Mathlib dependencies use the pinned cache.
module_order=$(python3 - <<'PYORDER'
from graphlib import TopologicalSorter
from pathlib import Path
from re import findall
graph = {}
for root in ("Laguerre", "PrimeNumberTheoremAnd", "PrimeCycleJordan", "BakerWustholz"):
    for path in sorted(Path(root).rglob("*.lean")):
        module = ".".join(path.with_suffix("").parts)
        graph[module] = findall(
            r"(?m)^(?:(?:public|private) )?import ((?:Laguerre|PrimeNumberTheoremAnd|PrimeCycleJordan|BakerWustholz)[.][\w.]+)$",
            path.read_text())
umbrella = set(findall(r"(?m)^import (Laguerre[.]\w+)$", Path("Laguerre.lean").read_text()))
if umbrella != {module for module in graph if module.startswith("Laguerre.")}:
    raise SystemExit("Laguerre.lean must import every project module")
missing = {dependency for dependencies in graph.values() for dependency in dependencies} - graph.keys()
if missing:
    raise SystemExit("Missing project dependency modules: " + ", ".join(sorted(missing)))
print("\n".join(TopologicalSorter(graph).static_order()))
PYORDER
)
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
