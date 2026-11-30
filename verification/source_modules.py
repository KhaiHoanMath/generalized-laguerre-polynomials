#!/usr/bin/env python3
"""List the pinned dependency-cache inputs or the complete local Lean build order.

Only Lean import headers are parsed. Text inside comments or later source
strings cannot introduce a spurious build dependency.
"""
from argparse import ArgumentParser
from graphlib import TopologicalSorter
from pathlib import Path
import re

ROOTS = (
    "Laguerre", "PrimeNumberTheoremAnd", "PrimeCycleJordan", "BakerWustholz",
    "RiemannGaussian",
)
TOOLCHAIN_ROOTS = ("Init", "Lean", "Std", "Lake")
REPO = Path(__file__).resolve().parent.parent


def without_comments(source):
    output = []
    index = 0
    depth = 0
    in_string = False
    escaped = False
    while index < len(source):
        if depth:
            if source.startswith("/-", index):
                depth += 1
                index += 2
            elif source.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                output.append("\n" if source[index] == "\n" else " ")
                index += 1
        elif not in_string and source.startswith("/-", index):
            depth = 1
            index += 2
        elif not in_string and source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end < 0 else end
        else:
            char = source[index]
            output.append(char)
            if in_string:
                if escaped:
                    escaped = False
                elif char == "\\":
                    escaped = True
                elif char == '"':
                    in_string = False
            elif char == '"':
                in_string = True
            index += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(output)


def imports(path):
    names = []
    for raw_line in without_comments(path.read_text()).splitlines():
        line = raw_line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(
            r"(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(.+)", line
        )
        if match is None:
            break
        for token in match.group(1).split():
            if token == "all":
                continue
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", token):
                raise ValueError("Unrecognized import in {}: {}".format(path, token))
            names.append(token)
    return names


def local_sources():
    return {
        ".".join(path.relative_to(REPO).with_suffix("").parts): path
        for root in ROOTS
        for path in sorted((REPO / root).rglob("*.lean"))
    }



def check_audit_coverage(sources, headers, audit_imports):
    """Require every local proof module to be reachable from the axiom audit."""
    all_headers = dict(headers)
    for root in ROOTS:
        path = REPO / (root + ".lean")
        if path.is_file():
            all_headers[root] = imports(path)
    reached = set()
    pending = list(audit_imports)
    while pending:
        name = pending.pop()
        if name.partition(".")[0] not in ROOTS or name in reached:
            continue
        if name not in all_headers:
            raise SystemExit("Missing local audit dependency: " + name)
        reached.add(name)
        pending.extend(all_headers[name])
    # Parenthesize the required-set union explicitly: every source and entry
    # point must be reached, including separate vendor audit modules.
    missing = (set(sources) | set(all_headers)) - reached
    if missing:
        raise SystemExit("Proof modules absent from verification/Audit.lean: " +
                         ", ".join(sorted(missing)))

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "mode", choices=("cache-imports", "module-order"), default="module-order",
        nargs="?",
    )
    args = parser.parse_args()
    sources = local_sources()
    headers = {name: imports(path) for name, path in sources.items()}
    check_audit_coverage(sources, headers, imports(REPO / "verification/Audit.lean"))
    graph = {
        name: [
            dependency for dependency in dependencies
            if dependency.partition(".")[0] in ROOTS
        ]
        for name, dependencies in headers.items()
    }
    missing = {
        dependency for dependencies in graph.values() for dependency in dependencies
    } - graph.keys()
    if missing:
        raise SystemExit("Missing local Lean dependencies: " + ", ".join(sorted(missing)))
    umbrella = set()
    pending = imports(REPO / "Laguerre.lean")
    while pending:
        name = pending.pop()
        if not name.startswith("Laguerre.") or name in umbrella:
            continue
        if name not in headers:
            raise SystemExit("Missing entry-point dependency: " + name)
        umbrella.add(name)
        pending.extend(headers[name])
    expected = {name for name in sources if name.startswith("Laguerre.")}
    if umbrella != expected:
        raise SystemExit("Laguerre modules outside the main-results import closure: " +
                         ", ".join(sorted(expected - umbrella)))
    if args.mode == "cache-imports":
        # Direct dependency imports need not lie in a selected Mathlib module's
        # closure: the vendored PNT proof also imports Batteries.Tactic.Lemma.
        extra_paths = [REPO / (root + ".lean") for root in ROOTS]
        extra_paths += [REPO / "verification" / name
                        for name in ("Audit.lean", "Statements.lean")]
        cache_headers = list(headers.values()) + [
            imports(path) for path in extra_paths if path.is_file()
        ]
        result = sorted({
            name for dependencies in cache_headers for name in dependencies
            if name.partition(".")[0] not in ROOTS + TOOLCHAIN_ROOTS
        })
    else:
        result = TopologicalSorter(graph).static_order()
    print("\n".join(result))


if __name__ == "__main__":
    main()
