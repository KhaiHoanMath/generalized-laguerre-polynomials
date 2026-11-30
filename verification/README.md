# Verification guide

The repository has one complete verification command. It checks the main
results listed in the [README](../README.md), their supporting proofs, and
the vendored dependencies. The [proof map](PROOF_MAP.md) locates the main
declarations and explains how their proofs fit together.

## Prerequisites

Install elan, Git, Bash, and **Python 3.9 or later**. The repository pins
**Lean 4.33.1** in [lean-toolchain](../lean-toolchain) and Mathlib commit
**`0df444a360eaa60ab8c11dca51a86af692955474`** in
[lakefile.toml](../lakefile.toml) and [lake-manifest.json](../lake-manifest.json).
Elan selects the pinned toolchain when a Lean command runs in this directory.

The first build needs access to the pinned dependencies and their cache.
Keep the proof sources unchanged during verification and run only one
build at a time in the checkout.

## Run the complete check

From the repository root:

```sh
bash verification/check.sh --fetch-cache
```

With the required dependency cache already present:

```sh
bash verification/check.sh
```

The script stops on the first failure. Success means that all four checks
below have completed; an individual command checks only its stated part.

| Check | What it establishes |
| --- | --- |
| [Source inventory](source_modules.py) | Every `Laguerre` module belongs to the transitive import closure of the main-result entry point, every local proof module is reachable from the axiom audit, and the local import graph has no missing dependencies. Cache inputs include all direct external imports. |
| [Module build](build_modules.py) | Ordinary Lake traces validate every local module target and both entry points. Stale targets are rebuilt in dependency order; no substitute build traces are created. |
| [Public contracts](Statements.lean) | The exported theorems inhabit independently written statements about the actual polynomials, root sets, Galois actions, measures, and arithmetic prime fibers. |
| [Axiom audit](Audit.lean) | The transitive axiom dependencies of every declaration in the audited local modules lie in the permitted set below. |

The local proof libraries are `Laguerre`, `BakerWustholz`,
`PrimeNumberTheoremAnd`, `PrimeCycleJordan`, and the selected
`RiemannGaussian` sources. The two entry points are
[Laguerre.lean](../Laguerre.lean) and [BakerWustholz.lean](../BakerWustholz.lean).

### Resources and caches

The build helper processes stale local targets sequentially. The Lake
configuration gives Baker–Wüstholz files the options `-j1 -M4800` and
RiemannGaussian files `-j1 -M6000`. The `-M` values are Lean memory limits
in megabytes; allow additional memory for Lake, the operating system, and
dependency compilation. A fresh build of the vendored proofs can take
substantially longer than an incremental run.

[GitHub Actions](../.github/workflows/verify.yml) runs the same complete check.
It restores `.lake/build` using keys containing the platform, toolchain,
dependency manifest, and Lake configuration, and saves the cache only after
the job succeeds. Fallback keys may reuse artifacts with the same dependency
pins. Ordinary Lake source, dependency, and option traces still determine
whether a target is current. Mathlib dependencies use their own pinned cache.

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

A theorem may have mathematical hypotheses while using only these three
axioms. An axiom report therefore does not discharge its hypotheses or show
that its type is the intended statement. Read the public contracts and the
definitions together. The direct contract and audit checks treat warnings
as errors, so a `sorry` warning fails verification; the axiom audit also
rejects any imported declaration depending on `sorryAx`.

Theorem 1.1's endpoint is
`theorem_one_one_effective : UniformFrom theoremOneOneCutoff`.
All auxiliary analytic, arithmetic, and finite-group estimates are supplied
by proved theorems. The cutoff is a closed computable natural expression.
Its decimal value and the global reducibility enumeration have not been
evaluated; see the [cutoff note](EFFECTIVE_CUTOFF_STATUS.md).

Theorem 1.3 applies to every continuous actual root branch on the positive
parameter axis in degree at least two. Its construction, uniqueness,
absolute continuity, density, exact support, Hermite mass, and strict
derivative signs are checked. The [root-measure note](ROOT_MEASURE_PROOF.md)
specifies the interval, branch labels, and boundary interpretation.

The reducibility part of Corollary 1.2 has an exact computable finite-set
witness. Global Galois-exception finiteness is now proved with every
concrete specialization, infinity, local Runge, and analytic branch step
supplied internally. Exact executable membership tests and bounded rows
are also proved. A computable global Runge parameter cutoff, needed for
complete enumeration, remains unfinished. The
[Galois-exception proof note](GALOIS_EXCEPTION_PROOF.md) distinguishes
these conclusions, and the public contracts check their literal types.

The separate application developments and unused auxiliary proof routes
are outside the current source scope. The inventory enforces that every
project module supports one of the retained main-result endpoints.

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
#print axioms Laguerre.galois_exception_pairs_finite
#check Laguerre.arithmetic_exception_pairs_finite
#check Laguerre.galoisExceptionTest_eq_true
#check Laguerre.mem_galoisExceptionRowUpTo
#check Laguerre.arithmetic_degree_le_four
#check Laguerre.quartic_galois_image_eq_alternating_iff_pell
#check Laguerre.generic_splittingField_galois_image_eq_top
#check Laguerre.root_modulus_theorem
#check Laguerre.OrderedRootLogFamily.sharp_root_modulus_theorem
#print axioms Laguerre.root_modulus_theorem
```

Run it with `lake env lean path/to/file.lean`. The maintained
[public contracts](Statements.lean) give literal statements for these
endpoints, the exact bounded searches, and the Runge arithmetic criteria.

## Verification records and provenance

Use the complete check on the source revision being reviewed. Results
from an earlier revision do not verify later edits. The runs and exact
commit identifiers are available in
[GitHub Actions](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/workflows/verify.yml).

The vendored libraries retain their licenses, pinned revisions, adaptation
patches, and source records:
[Baker–Wüstholz](../BakerWustholz/README.md),
[explicit PNT](../third_party/ExplicitPNT/PROVENANCE.md),
[earlier PNT](../PrimeNumberTheoremAnd/PROVENANCE.md), and
[prime-cycle Jordan](../PrimeCycleJordan/PROVENANCE.md).
The [elementary group-proof provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md)
identifies the adapted small-support argument.
