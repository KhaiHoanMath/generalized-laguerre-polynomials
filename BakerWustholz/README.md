# Baker–Wüstholz proof backport

This directory contains a Lean 4.33.1 backport of the Baker–Wüstholz
proof submitted in `SkidanovAlex/leaneval-deepseek` at commit
`896822d055dbaee35de1ca04cf46c2bf203000c9`. Its mathematical statement is the
LeanEval benchmark from `leanprover/lean-eval` at commit
`f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f`.

## Entry points

- `RationalEight.lean` specializes the unrestricted number-field theorem to a
  real linear form in at most eight logarithms of positive rational numbers.
  The explicit coefficient is `2^128`.
- `BenchmarkFixture.lean` contains the exact benchmark definitions of the
  constant and modified height. `BenchmarkStatement.lean` defines the full
  expected proposition while importing only that fixture, without any candidate
  proof module. `BenchmarkContract.lean` directly supplies the imported theorem
  as a proof of this proposition, with exactly the original hypotheses.
- `ClosureAudit.lean` checks every exported declaration in this directory,
  including transitive dependencies, allowing only `propext`,
  `Classical.choice`, and `Quot.sound`.

The fixed-eight corollary does not establish the arbitrary-rank Matveev
estimate or a simultaneous logarithmic-form estimate.

## Source organization

The 991 candidate files and one benchmark fixture are combined in dependency
order into 24 module-mode checkpoints. `SOURCE` markers retain the original
module boundaries. Private helper names are made unique during amalgamation.
Two private definitions needed across checkpoint boundaries are exported.
The final module paths are rooted at `BakerWustholz`.

The pinned Mathlib version predates several API changes. The backport records
all identifier substitutions and explicit proof adjustments in
`provenance.json`. `SymmetricEval.lean` contains the later Mathlib symmetric
polynomial evaluation API and its small prerequisites. `Compat004.lean` adds
Hasse-derivative/map compatibility and the finite-place extension formula.
`Compat007.lean` proves evaluation of a finite sum of derivations.
`Compat014.lean` proves the later Krull-dimension/nontriviality equivalences
and a finite-span height bound from the pinned APIs. These are
proofs from the mathematical definitions, without additional axioms.

## Build settings

The vendor library is checked with the project's existing Lean 4.33.1 and
Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. It requires no
extra `-D` elaboration options. A bounded sequential build uses the
library-specific Lake setting `moreLeanArgs = ["-j1", "-M4800"]`.
The dependency-order build script prevents several large modules from
compiling concurrently. Individual source checks used one or two threads;
their exact thread counts and peak memory are recorded in `provenance.json`.
The one-thread library setting leaves additional memory headroom in CI.

The 2026-11-28 build of commit `bdc09be` reached Lean's former 3600 MB
limit in `BWPublic010` and aborted with a memory exception. The 4800 MB
allowance corrects that resource limit while retaining the sequential build,
the pinned proof sources, and full kernel checking. The failed run is
[recorded in GitHub Actions](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/runs/46154825004).

A fresh local rebuild on 2026-11-29 passed `BWPublic010` with these
settings in 1042 seconds, then completed the full proof closure,
`RationalEight`, and the independent `BenchmarkContract`. All 37
published Lean source hashes still agree with the recorded source
manifest. The new resource record in `provenance.json` supplements the
historical build measurements; it does not replace them or claim a
measured peak memory value for the new run.

If a missing Mathlib cache module is built from source manually, its
package defaults are `-DautoImplicit=false -DmaxSynthPendingDepth=3`.
These are Mathlib's own settings, already applied by its normal Lake build;
they are not added assumptions or project-wide proof options.
No kernel checking or trust-level setting is weakened.

The older absolute-norm API requires `Module.Free ℤ` instances in one
internal ring-equivalence helper. Its actual applications are rings of
integers. The independently checked universal endpoint has exactly the
benchmark hypotheses. The unavailable `natDenominator` API is replaced by
a direct finite product of chosen integral denominators, with the same
common-denominator conclusion.

## Verification status

The original Lean 4.35 proof closure, independent benchmark contract,
universal theorem, and rational corollary have been checked. Their transitive
axiom sets contain only the three standard Lean foundations. That audit
checked 4,872 exported declarations from 30 modules.

The Lean 4.33.1 mathematical proof closure passed an independent full build
and exact benchmark contract. The final audit checked 4,890 exported declarations from
35 imported modules, with only the same three standard foundations. Every checked
source hash and compiler result is recorded in `provenance.json`. The expected
universal proposition is elaborated separately before importing the candidate
proof, and its exact contract is `BWBenchmarkContract.exact_universal_contract`.

Before publication, upstream workspace addresses, local execution paths, and
command metadata were removed only from comments. Pre-existing trailing
whitespace was trimmed: 15 comment lines and one space after an equality sign
in `BWPublic009.lean`. One surplus blank EOF line was removed from each of
`BWPublic007A.lean` and `BWPublic007B.lean`.
The complete certificate in `comment_sanitization.json`
records the kernel-checked and published source hashes. Every proof token and
line indentation is identical; all other non-comment bytes are unchanged.
Fresh CI builds the published files.

## License and attribution

The proof source and Mathlib adaptations are released under Apache 2.0.
The upstream license and notices are preserved as `LICENSE` and `NOTICE`.
Original copyright and author comments remain in the source fragments.
The notices in `NOTICE` cover the upstream repository; this directory includes
only its Baker–Wüstholz proof closure and the explicitly identified Mathlib
compatibility sources.
