# Verification guide

This guide describes the repository's reproducible verification command and
what each check establishes. The [main README](../README.md) summarizes the
results; [REVIEW.md](REVIEW.md) compares them with the manuscript.

## Prerequisites

Install elan, Git, Bash, and **Python 3.9 or later**. The repository pins
**Lean 4.33.1** in [lean-toolchain](../lean-toolchain) and Mathlib commit
**`0df444a360eaa60ab8c11dca51a86af692955474`** in
[lakefile.toml](../lakefile.toml) and [lake-manifest.json](../lake-manifest.json).
Elan selects the pinned toolchain when a Lean command runs in this directory.

The first build needs access to the pinned dependencies and their cache.
Keep the proof sources unchanged while verification is running, and do not
run concurrent builds in the same checkout.

## Run the complete check

From the repository root:

```sh
bash verification/check.sh --fetch-cache
```

For subsequent runs with the required dependency cache present:

```sh
bash verification/check.sh
```

The script stops on the first failure. A successful run completes all five
checks below; running an individual command checks only its stated part.

| Check | What it establishes |
| --- | --- |
| [Source inventory](source_modules.py) | Every `Laguerre` module is imported by the entry point, every local proof module is reachable from the axiom audit, and the local import graph is complete. Cache inputs include direct external imports such as Batteries modules outside the selected Mathlib closure. |
| [Module build](build_modules.py) | Ordinary Lake traces validate all local module targets and both entry points. Stale targets are rebuilt in dependency order; no substitute build traces are created. |
| [Public contracts](Statements.lean), [application contracts](ApplicationStatements.lean) | The exported theorems inhabit independently written statements about the actual polynomials, root sets, Galois actions, prime fibers, and splitting fields. |
| [Axiom audit](Audit.lean) | The transitive axiom dependencies of every declaration in the audited local modules lie in the permitted set below. |
| [Appendix B calculation](appell_certificate.py) | Independent integer arithmetic recomputes the 28 printed residues modulo 479 and the two auxiliary resultant checks. |

The local proof libraries are `Laguerre`, `BakerWustholz`,
`PrimeNumberTheoremAnd`, `PrimeCycleJordan`, and the selected
`RiemannGaussian` sources. The two entry points are
[Laguerre.lean](../Laguerre.lean) and [BakerWustholz.lean](../BakerWustholz.lean).

### Resources and cache behavior

The build helper processes stale local targets sequentially. The Lake
configuration gives Baker–Wüstholz files the options `-j1 -M4800` and
RiemannGaussian files `-j1 -M6000`; the `-M` values are Lean memory limits in
megabytes, not estimates of total system memory. Allow additional memory for
Lake, the operating system, and dependency compilation. A fresh build of the
large vendored proofs can take substantially longer than an incremental run.

[GitHub Actions](../.github/workflows/verify.yml) runs the same complete check.
It restores `.lake/build` using keys that include the platform, toolchain,
dependency manifest, and Lake configuration, and saves the cache only after
the job succeeds. Fallback keys can reuse artifacts with the same dependency
pins; ordinary Lake source, dependency, and option traces still determine
whether a target is current. Mathlib dependencies are fetched through their
own pinned cache on each run; they are not included in the project archive.

## Trust and mathematical scope

The audit allows only

```text
propext
Classical.choice
Quot.sound
```

Any other transitive axiom dependency makes the audit fail. The separate
Baker–Wüstholz [benchmark statement](../BakerWustholz/BenchmarkStatement.lean)
specifies the expected number-field theorem without importing the candidate;
its [contract](../BakerWustholz/BenchmarkContract.lean) must supply that type.

A theorem can have explicit mathematical hypotheses while using only these
three axioms. The axiom report therefore does not discharge its hypotheses
or establish that its type is the intended mathematical statement. The public
contracts, definitions, and manuscript comparison must be read alongside it.
The direct contract and audit checks treat Lean warnings as errors, so a
`sorry` warning fails verification. The Python calculation is a separate
numerical check; the corresponding Lean finite-field and resultant proofs
are checked by the kernel.

Theorem 1.1's current public endpoint has no additional mathematical premise:
`theorem_one_one_effective : UniformFrom theoremOneOneCutoff`. The supplied
cutoff is a closed computable natural expression. Its decimal value and the
global reducibility enumeration have not been evaluated; see the
[cutoff note](EFFECTIVE_CUTOFF_STATUS.md).

The Appell convolution and rational irreducibility application, composite-width
trimmed inertia, and actual splitting-field compositum theorem are proved.
The Appell thresholds are existential. The full Galois-exception part of
Corollary 1.2 still needs the application of the arithmetic prime-fiber results
to the concrete cover, effective Runge bounds, and executable fixed-degree
Galois rows. The full trimmed-exponential parameter window and geometric
applications also remain unfinished. [REVIEW.md](REVIEW.md) gives the precise
scope. Earlier conditional assembly lemmas retain their original hypotheses;
they do not impose those hypotheses on the current effective theorem.

## Inspect the exported statements

After the complete build, a temporary Lean file containing the following
commands displays representative public types and axiom dependencies:

```lean
import Laguerre

#check Laguerre.theoremOneOneCutoff
#check Laguerre.theorem_one_one_effective_explicit
#print axioms Laguerre.theorem_one_one_effective
#check Laguerre.padeTable_uniform_effective
#check Laguerre.mem_effectiveReduciblePairs
#check Laguerre.arithmetic_degree_le_four
#check Laguerre.quartic_galois_image_eq_alternating_iff_pell
#check Laguerre.root_modulus_theorem
#check Laguerre.OrderedRootLogFamily.sharp_root_modulus_theorem
#print axioms Laguerre.root_modulus_theorem
```

Run it with `lake env lean path/to/file.lean`. The maintained
[public contracts](Statements.lean) provide a broader collection of literal
statements. The [application contracts](ApplicationStatements.lean) check the
Appell, Runge, trimmed-inertia, and compositum endpoints, including arbitrary
nonmonic polynomials and the empty compositum. The [proof map](PROOF_MAP.md)
locates their supporting declarations.

## Recorded verification and provenance

The [effective-theorem audit](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md)
records the completed verification of the published source snapshot. Its
[source manifest](EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256) identifies the Lean
files checked at [that revision](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/tree/bba399201df3ea2ff00b8b31fb326f735cd6362c).

A historical manifest describes its recorded snapshot. If proof sources are
changed afterward, use the complete check on the new sources; a previous
report is not evidence that those edits have passed. The latest run is listed
in [GitHub Actions](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/workflows/verify.yml).

Superseded progress reports and exploratory scripts have been removed from
the current tree. Their remaining citations link to the immutable historical
revision. The active proof notes, final audit, source manifests, and third-party
licenses and provenance remain available.

The vendored libraries retain their licenses, pinned revisions, adaptation
patches, and source records:
[Baker–Wüstholz](../BakerWustholz/README.md),
[explicit PNT](../third_party/ExplicitPNT/PROVENANCE.md),
[earlier PNT](../PrimeNumberTheoremAnd/PROVENANCE.md), and
[prime-cycle Jordan](../PrimeCycleJordan/PROVENANCE.md).
The [elementary group-proof provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md)
identifies the separately adapted small-support argument.
