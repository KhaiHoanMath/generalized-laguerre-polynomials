# Verification guide

The proofs use Lean **4.33.1** and mathlib commit
**0df444a360eaa60ab8c11dca51a86af692955474**, as recorded in
[lean-toolchain](../lean-toolchain), [lakefile.toml](../lakefile.toml), and
[lake-manifest.json](../lake-manifest.json).

## Build and audit

From the repository root, with elan, Bash, and Python 3.9 or later installed:

```sh
bash verification/check.sh --fetch-cache
```

For subsequent runs with the dependency cache already present:

```sh
bash verification/check.sh
```

The script checks that [Laguerre.lean](../Laguerre.lean) imports every project
module, builds the project and vendored quantitative PNT and Jordan modules in
dependency order, builds the library entry point, runs the transitive axiom audit, and recomputes the Appendix B
certificate. The [GitHub Actions workflow](../.github/workflows/verify.yml)
runs the same command on pushes and pull requests.

## What the axiom audit establishes

[Audit.lean](Audit.lean) traverses every declaration in every imported
`Laguerre`, `PrimeNumberTheoremAnd`, and `PrimeCycleJordan` module and examines its transitive axiom dependencies. It permits
only `propext`, `Classical.choice`, and `Quot.sound`. A proof depending on
`sorryAx` or a newly introduced mathematical axiom fails this check.

A theorem may still be conditional on an explicit mathematical hypothesis.
That hypothesis belongs to the theorem's type and is not an axiom dependency.
For this reason, a successful axiom audit does not establish that Theorem 1.1
has been proved unconditionally. Its remaining hypotheses are displayed in
[Main.lean](../Laguerre/Main.lean) and listed in the [main README](../README.md).

## Inspecting the mathematical statements

After building, save the following in a temporary Lean file and run
`lake env lean` on that file:

```lean
import Laguerre

-- No unproved energy or packet hypothesis: the actual factor theorem.
#check Laguerre.farey_factor_degree
#print axioms Laguerre.farey_factor_degree

-- A finite arithmetic criterion for actual rational irreducibility.
#check Laguerre.irreducible_of_normalized_packet_minima
#check Laguerre.irreducible_of_packet_occupations

-- Conditional only on the stated prime-logarithm estimate.
#check Laguerre.uniform_irreducible_of_matveev

-- The exact remaining inputs to the current uniform reduction.
#print Laguerre.MatveevRationalEstimate
#print Laguerre.ResidualAlternatingInputs
#check Laguerre.uniform_from_matveev_and_three_group_estimates
#print axioms Laguerre.uniform_from_matveev_and_three_group_estimates

-- New block arithmetic and actual exceptional-action exclusions.
#check Laguerre.exists_no_pair_block
#check Laguerre.exists_many_blocks_height_of_matveev
#check Laguerre.exists_prime_order_large_fixedPointRatio
#check Laguerre.exists_no_cartesian_root_action
#check Laguerre.exists_rough_prime_non_square_on_dense_set
#check Laguerre.exists_rough_prime_non_cube_on_dense_set

-- Normalized Padé polynomials, including their actual root actions.
#check Laguerre.padeTable_jet
#check Laguerre.padeTable_irreducible_of_matveev
#check Laguerre.padeTable_uniform_of_matveev_and_three_group_estimates

-- Prime distribution and the cubic Galois argument have complete proofs.
#check Laguerre.exists_prime_interval_lower
#check Laguerre.exists_small_parameter_irreducible
#check Laguerre.exists_cubic_galois_primitive
#print axioms Laguerre.exists_cubic_galois_primitive
#check Laguerre.exists_cubic_containsAlternating
#print axioms Laguerre.exists_cubic_containsAlternating
#check Laguerre.exists_no_subpower_block
#print axioms Laguerre.exists_no_subpower_block

-- The uniform root gap and actual boundary sign are unconditional.
#check Laguerre.quarter_root_gap_of_one_le
#print axioms Laguerre.quarter_root_gap_of_one_le
#check Laguerre.nonnegative_root_modulus_boundary

-- Actual root continuation and singular asymptotics.
#check Laguerre.exists_holomorphic_root_modulus
#check Laguerre.exists_singular_root_asymptotics
#check Laguerre.exists_holomorphic_root_modulus_complex_infty
#check Laguerre.exists_holomorphic_root_modulus_complex_infty_remainder
#check Laguerre.positive_root_count_eq_negative_interval
#check Laguerre.real_root_count_eq_negative_interval
#check Laguerre.upper_half_plane_root_count_eq_negative_interval

-- Actual degree-two representing measure and analytic consequences.
#check Laguerre.quadraticRootMeasure_mass
#check Laguerre.quadratic_root_modulus_measure_unique
#check Laguerre.quadratic_excess_strict_derivative_signs
```

For the finite packet criterion, the occupation sets, divisibility conditions,
and squared-discrepancy minima are finite integer data. The final comparison
also involves real logarithms and square roots; an application must supply
rigorous proofs of those inequalities. A floating-point computation alone
does not discharge them.

## Independent finite calculation

[appell_certificate.py](appell_certificate.py) recomputes the 28 residues
printed in Appendix B from the defining falling-factorial coefficients. It
is an independent check of those arithmetic values. The Lean finite-field
factorizations and resultant proofs are separate declarations in the Appell
modules, checked by the Lean kernel.

## Mathematical coverage

The quantitative PNT dependency has a fixed source revision and a complete
license in [its provenance record](../PrimeNumberTheoremAnd/PROVENANCE.md).
Its prime-number-theorem proof is not replaced by an axiom. All fourteen
vendored modules are included in the declaration audit, including declarations
whose original namespace is global rather than `PrimeNumberTheoremAnd`.

The two-module prime-cycle Jordan proof has its own [provenance record](../PrimeCycleJordan/PROVENANCE.md) and Apache 2.0 license. Every declaration is audited by source module, including declarations in the preserved `CFSG` namespace. No other part of the CFSG project is imported.

[REVIEW.md](REVIEW.md) gives the manuscript-to-code coverage and identifies
the unfinished constructions. [AUDIT_2026-11-26.md](AUDIT_2026-11-26.md)
records an independent review of the new interfaces, constants, and analytic
dependencies. Neither document replaces the exact Lean theorem types.
