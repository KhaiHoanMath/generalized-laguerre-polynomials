#!/usr/bin/env python3
"""Verify all local Lean targets, rebuilding stale modules sequentially.

The source inventory first checks import and axiom-audit coverage. Ordinary
Lake then checks every target's source, dependency, and build-option traces
in one invocation. Only stale targets are compiled, in dependency order.
No trace is manufactured, no timestamp-only mode is used, and an unexpected
Lake failure stops verification. Do not run concurrent builds or edit the
proof sources while this command is running.
"""

from pathlib import Path
import re
import subprocess
import sys


REPO = Path(__file__).resolve().parent.parent
ENTRY_POINTS = ("BakerWustholz", "Laguerre")
MODULE_NAME = r"[A-Za-z_][A-Za-z0-9_.]*"
OUTDATED = "error: target is out-of-date and needs to be rebuilt"
FAILURES = "Some required targets logged failures:"


def stale_modules(output, targets):
    """Accept only the pinned Lake version's ordinary stale-target report."""
    building, listed, errors = [], [], 0
    in_summary = False
    for line in output.splitlines():
        if not line:
            continue
        if line == FAILURES and not in_summary:
            in_summary = True
        elif in_summary:
            match = re.fullmatch(r"- (" + MODULE_NAME + r")", line)
            if not match:
                raise ValueError("Unexpected Lake failure-summary output")
            listed.append(match[1])
        elif line == OUTDATED:
            errors += 1
        else:
            match = re.fullmatch(r"✖ \[\d+/\d+\] Building (" + MODULE_NAME + r")", line)
            if not match:
                raise ValueError("Unexpected Lake trace-probe diagnostic")
            building.append(match[1])
    if (not in_summary or not listed or len(set(listed)) != len(listed)
            or len(building) != len(listed) or errors != len(listed)
            or set(building) != set(listed)):
        raise ValueError("Incomplete or inconsistent Lake stale-target report")
    unknown = set(listed) - set(targets)
    if unknown:
        raise ValueError("Stale targets outside the local source inventory: "
                         + ", ".join(sorted(unknown))
                         + ". Restore the pinned dependency cache first.")
    rank = {module: index for index, module in enumerate(targets)}
    return sorted(listed, key=rank.__getitem__)


def main():
    if sys.argv[1:]:
        raise ValueError("build_modules.py takes no arguments")
    order = subprocess.check_output(
        [sys.executable, "verification/source_modules.py", "module-order"],
        cwd=REPO, text=True,
    ).splitlines()
    if (not order or len(set(order)) != len(order)
            or any(re.fullmatch(MODULE_NAME, name) is None for name in order)
            or set(order) & set(ENTRY_POINTS)):
        raise ValueError("Invalid local module inventory")
    targets = order + list(ENTRY_POINTS)
    rebuilt = set()
    for _ in range(len(targets) + 1):
        probe = subprocess.run(
            ["lake", "--no-build", "--log-level=error", "build", *targets],
            cwd=REPO, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False,
        )
        if probe.returncode == 0:
            print("Verified all {} local module targets and 2 entry points are up-to-date."
                  .format(len(order)), flush=True)
            return
        try:
            if probe.returncode != 3:
                raise ValueError("Lake trace probe failed with exit code {}"
                                 .format(probe.returncode))
            stale = stale_modules(probe.stdout, targets)
            if set(stale) & rebuilt:
                raise ValueError("A successfully rebuilt target is still stale; "
                                 "check for concurrent edits or builds")
        except ValueError:
            print(probe.stdout, file=sys.stderr, end="")
            raise
        for module in stale:
            print("Building " + module, flush=True)
            subprocess.run(["lake", "--log-level=error", "build", module],
                           cwd=REPO, check=True)
            rebuilt.add(module)
    raise ValueError("Lake trace verification did not converge")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print("error: " + str(error), file=sys.stderr)
        raise SystemExit(1)
