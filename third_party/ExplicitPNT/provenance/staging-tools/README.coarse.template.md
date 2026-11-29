# Explicit PNT dependency

This directory documents exactly @MODULE_COUNT@ upstream Lean source modules
in [`../../RiemannGaussian`](../../RiemannGaussian), from
[RiemannGaussian](https://github.com/dbsanfte/RiemannGaussian) at commit
`bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`.

These are the precise upstream dependencies of the separate
`RiemannGaussian.CoarsePNT` analytic chain and its explicit theta bridge.
The full import-root list and closure are recorded in `provenance/`.
The selected source set contains no LeanCert module, no finite Hardy sign or
height-fifty-four certificate, and no first/eleven-zero completeness theorem.
It excludes the resource-heavy `ZetaPhaseExactDivision` and its division-data
branch; the already checked contact-root certificate remains a dependency.
It also excludes the sharp upstream reciprocal-zero-mass and smoothed-error
modules. Their original statements have not been weakened or overwritten.

## The separate coarse analytic chain

The consuming project proves a reciprocal-zero norm-square mass bound of
`1/16` in a distinct namespace, using the exact reflected Poisson sum and the
proved elementary inequality `3 < im(rho)^2`. This supplies a separate chain
of Laplace identities, the complete smoothed prime formula, and quantitative
error bounds. The arithmetic side remains the actual finite von-Mangoldt sum.
A separate half-logarithm strip extraction uses the upstream proved margin
`1 / (24 * log (abs t + 22))`, with every sharp comparison theorem preserved
in its original source. The complete adapter set has nine modules and is
recorded separately from the selected vendor files.

The separate coarse modules are not counted among these @MODULE_COUNT@
vendored dependencies. Their proofs and the final numerical theta assembly
must pass the consuming repository's ordinary build and axiom audit.

## Source and porting record

Every pristine source and license was checked against its pinned Git blob;
the saved Git trees were also rehashed. The Lean 4.33.1 / Mathlib `0df444a`
port changes @CHANGED_COUNT@ upstream modules. Complete compatibility patches,
per-file hashes, dependency fingerprints, and the selected import graph are
in `provenance/`. The selected repairs address API/import compatibility;
the unused ExactDivision checkpoint experiment is not packaged. Changed files carry a separate
porting-notice comment, and their original copyright headers remain intact.

The upstream sources are Apache-2.0 licensed. See `LICENSE.RiemannGaussian`;
the same license also accompanies the `RiemannGaussian` source directory.

## Verification boundary

Staging required a completed isolated replay and validated every selected
compiled artifact against its recursive source/dependency fingerprint and
recorded artifact hash. Compiler artifacts are deliberately not distributed.
Integration must still run the repository's normal Lake build, literal
theorem-statement contracts, and transitive axiom audit. Source scanning and
upstream audit prose do not replace those checks.

This vendor package supplies analytic dependencies; the complete theta
estimate and the Laguerre degree cutoff are proved by the consuming project.
See [PROVENANCE.md](PROVENANCE.md) for the reproducible source record.
