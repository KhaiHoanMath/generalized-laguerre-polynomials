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

The script checks that [Laguerre.lean](../Laguerre.lean) imports every project module and that the axiom audit reaches every local proof module and both library entry points. It validates every module in all five proof-library roots and both entry points through ordinary Lake source/dependency traces, rebuilds stale modules sequentially, checks the public theorem contracts, runs the transitive axiom audit, and recomputes the Appendix B certificate. The [GitHub Actions workflow](../.github/workflows/verify.yml) runs the same command on pushes and pull requests.

The workflow restores the pinned dependency and project build cache before
verification and saves it only after the whole job succeeds. The cache key
includes the runner, toolchain, dependency manifest, and Lake configuration.
A fallback may reuse artifacts with the same toolchain and dependency pins
after a library-configuration change; Lean/Lake still check source,
dependency, and build-option fingerprints before reusing project outputs.
The last fallback recognizes the preceding cache-key format.
This placement matters because the verification command runs after
`leanprover/lean-action`, whose internal cache step is disabled here.

### Complete effective Theorem 1.1 snapshot on 2026-11-29

The [current audit report](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md) records two successful stages: the original full sequential gate for the effective theorem, and complete ordinary incremental verification after adding the small-degree, finite-group, and trimmed-polynomial results. In the final stage, all **1268 Lean proof and verification files** stayed unchanged. The audit checked **33918 declarations** across **1266 local proof modules**, including the selected analytic PNT sources. Both roots, every literal contract, all transitive axiom checks, and the independent Appendix B certificate passed. The [current source manifest](EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256) identifies this final snapshot.

`Laguerre.theorem_one_one_effective` proves `UniformFrom theoremOneOneCutoff`, where the cutoff is a closed computable natural expression. [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) supplies the numerical prime estimate internally; all sixteen downstream quantitative arithmetic modules use specified degree bounds. The [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) records the formulas.

The analytic proof uses a selected, pinned RiemannGaussian import closure and nine separately named coarse adapters. Its [provenance record](../third_party/ExplicitPNT/PROVENANCE.md) retains the original source fingerprints, exact compatibility patches, license, and completed isolated replay evidence. That preliminary replay is separate from both repository verification stages reported here. Large vendor proofs are built sequentially with the resource allowances in [lakefile.toml](../lakefile.toml); the kernel trust settings are unchanged.

### Historical explicit-components snapshot on 2026-11-29

The [component audit report](AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md) records the full successful gate after
integrating seven quantitative modules. All **599 Lean files** stayed
unchanged. The audit checked **19,148 declarations** across **595
imported project and vendored modules**, permitting only the three standard
axioms. Both roots, all literal contracts, and the independent Appendix B
certificate passed. The [component source manifest](EFFECTIVE_COMPONENTS_SOURCES.sha256)
identifies this snapshot.

At that published snapshot, the proof used the natural scalar coefficient, explicit scalar height and large-parameter constants, the natural multiform recurrence, and both elementary Galois-window cutoffs. Four top-level structural thresholds still needed quantitative extraction. The current effective proof supplies all four.

### Historical Theorem 1.1 snapshot on 2026-11-29

The [preceding audit report](AUDIT_2026-11-29_THEOREM_ONE_ONE.md) records the complete successful
verification of the unconditional arithmetic theorem and both completed
logarithm estimates. All **592 Lean source files** were unchanged during
the full gate. The integrated audit checked **19,018 declarations**
across **588 imported project and vendored modules**, with only
`propext`, `Classical.choice`, and `Quot.sound`. Both library roots, every
public statement contract, and the independent Appendix B certificate
passed. The [source manifest](THEOREM_ONE_ONE_SOURCES.sha256) identifies
this exact snapshot.

That snapshot proved `Laguerre.theorem_one_one : ∃ N, UniformFrom N` with no mathematical premise. The later effective theorem supplies a specified computable witness, as detailed in the [quantitative proof note](EFFECTIVE_CUTOFF_STATUS.md).

### Earlier verification snapshot on 2026-11-29

The [recorded audit report](AUDIT_2026-11-29.md) describes the earlier source
snapshot before the multiform and scalar continuation. Its fresh dependency
build and complete final gate passed, with all 515 Lean source files
unchanged during verification. The integrated audit checked **17,673
declarations**: 7,723 in Laguerre, 8,815 in Baker–Wüstholz, 1,096 in the
quantitative PNT library, and 39 in the Jordan library. Only `propext`,
`Classical.choice`, and `Quot.sound` were permitted. Both library entry
points, the independent contracts, and the Appendix B recomputation passed.

### Earlier additions and resource correction

The earlier [arithmetic refinement note](ARITHMETIC_REFINEMENTS_2026-11-29.md)
records the unconditional growing-prime-rank and quotient-independence
obstructions, exact factor-degree bounds, integral simultaneous coefficient
matrices, symmetric-group refinements, and the complete Appell reciprocal
degree calculation with explicit scale `n^(1/3472)`. Their independent contracts
are included in [Statements.lean](Statements.lean).

The preceding [published CI run](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/runs/46154825004)
aborted in `BakerWustholz.BWPublic010` with Lean's memory-limit exception at
the configured 3600 MB allowance. The vendor build remains sequential and
now allows 4800 MB. This changes no theorem, proof source, or kernel trust
setting. The new fresh rebuild passed that module in 1042 seconds and
completed every later checkpoint. The historical build report below
describes the earlier local verification. The complete subsequent
Theorem 1.1 gate is recorded above. Local success is distinct from the
GitHub Actions outcome for a particular published commit.

### Baker–Wüstholz integration checked on 2026-11-28

Every module of the compatible Baker–Wüstholz proof was compiled on the pins
above. The actual Laguerre bridge, complete project import, public statement
contracts, integrated axiom audit, and Appendix B recomputation all passed.
The integrated audit reported:

| Library | Declarations checked | Imported modules |
| --- | ---: | ---: |
| Laguerre | 7,393 | 441 |
| Baker–Wüstholz | 8,815 | 35 |
| Quantitative PNT | 1,096 | 14 |
| Prime-cycle Jordan | 39 | 2 |

The separate module-mode BW audit checked 4,890 exported declarations; the
ordinary project imports also expose private declarations, accounting for
the larger integrated count. Both audits allow exactly the same three
standard axioms. The [vendor provenance](../BakerWustholz/README.md) records
all original source hashes, compatibility changes, and the proof-preserving
comment cleanup before publication. CI rebuilds the published source files.

## What the axiom audit establishes

[Audit.lean](Audit.lean) traverses every declaration in every imported
`Laguerre`, `PrimeNumberTheoremAnd`, `PrimeCycleJordan`, `BakerWustholz`, and `RiemannGaussian` module and examines its transitive axiom dependencies. It permits
only `propext`, `Classical.choice`, and `Quot.sound`. A proof depending on
`sorryAx` or a newly introduced mathematical axiom fails this check.

A theorem may still be conditional on an explicit mathematical hypothesis. That hypothesis belongs to its type and is not an axiom dependency. Conversely, the existence of a named predicate is not evidence that its instance remains unproved: inspect the theorem that supplies it.

The simultaneous predicate needed by the current application is supplied unconditionally by `Multiform.Explicit.weak_integral_eight_explicit` in [ExplicitMultiformCoefficient.lean](../Laguerre/ExplicitMultiformCoefficient.lean), refining the existence result in [MultiformRankReduction.lean](../Laguerre/MultiformRankReduction.lean). Its computable natural coefficient at rank 33 covers eight forms at ranks 9–33 with logarithmic exponent 132. [MultiformGaloisConsequences.lean](../Laguerre/MultiformGaloisConsequences.lean) therefore proves alternating containment from irreducibility, uniformly for every positive integral parameter. The sharper original Loxton/Stewart signatures remain optional historical interfaces; their exact exponents are not the new theorem.

The varying-rank scalar estimate is now supplied by `Slab.exponential_prime_logarithm_estimate_proved` in [SlabScalarEstimate.lean](../Laguerre/SlabScalarEstimate.lean), with an absolute exponential rank constant and fourth-power logarithmic budget. Its [natural majorant](../Laguerre/ScalarNaturalCoefficient.lean), [explicit height constants](../Laguerre/EffectivePrimeHeights.lean), and [large-parameter cutoff](../Laguerre/EffectiveLargeParameter.lean) are used internally by [TheoremOneOne.lean](../Laguerre/TheoremOneOne.lean), which proves `theorem_one_one : ∃N, UniformFrom N` with no mathematical premise. The older prime-only, two-input, and classification-based lemmas remain inspectable historical assembly interfaces. Their hypotheses must not be mistaken for remaining assumptions of the new theorem.

The paper's effectively computable cutoff is stronger than a bare existential statement. Here [TheoremOneOne](../Laguerre/TheoremOneOne.lean) defines `theoremOneOneCutoff` before the noncomputable proof section and proves the full implication at that value. The data expression uses natural arithmetic and finite recursions, with no chosen asymptotic witness. The computable finite set `effectiveReduciblePairs` then has the exact reducibility specification. The decimal cutoff and huge search are not evaluated; the arithmetic Runge and specialization bridges and computable fixed-degree Galois-exception rows remain separate tasks.

The complete root-modulus representation and derivative signs in [RootModulusMain.lean](../Laguerre/RootModulusMain.lean) are unconditional. Both arithmetic conclusions are unconditional in the square-root lower region of [SquareRootArithmetic.lean](../Laguerre/SquareRootArithmetic.lean), and for `2n log n≤log s` by the new all-parameter Galois implication. The earlier fourth-root, near-quadratic, and high-parameter theorems remain valid specializations.

[BakerWustholz/BenchmarkStatement.lean](../BakerWustholz/BenchmarkStatement.lean) defines the complete expected number-field proposition without importing the candidate. The independently compiled contract must inhabit that proposition directly.

[Statements.lean](Statements.lean) checks the Laguerre mathematical types separately
from the axiom traversal. The [continuation](CONTINUATION_2026-11-28.md),
[Hermite rank proof](HERMITE_JET_PROOF.md),
[measure proof](ROOT_MEASURE_PROOF.md), and
[fourth-root proof](QUARTER_ROOT_PARAMETER_PROOF.md) and
[earlier subexponential proof](SUBEXPONENTIAL_PARAMETER_PROOF.md) explain the completed
arguments and their precise scope.
The older interface in [Main.lean](../Laguerre/Main.lean) remains available.
The [main README](../README.md) and [REVIEW.md](REVIEW.md) explain the scope of
the completed theorems and the remaining constructions.

## Inspecting the mathematical statements

The current endpoint contracts are checked automatically in `Statements.lean`.
The following concise commands inspect the strongest results; the larger list
below also records retained interfaces and intermediate theorems.

```lean
import Laguerre
#check Laguerre.Multiform.exists_rational_multiform_estimate
#check Laguerre.Multiform.exists_weak_integral_eight_logarithm_estimate
#print axioms Laguerre.Multiform.exists_weak_integral_eight_logarithm_estimate
#check Laguerre.exists_containsAlternating_of_irreducible
#print axioms Laguerre.exists_containsAlternating_of_irreducible
#check Laguerre.Slab.exponential_prime_logarithm_estimate_proved
#print axioms Laguerre.Slab.exponential_prime_logarithm_estimate_proved
#check Laguerre.theoremOneOneCutoff
#check Laguerre.theorem_one_one_effective_explicit
#print axioms Laguerre.theorem_one_one_effective
#check Laguerre.theorem_one_one
#print axioms Laguerre.theorem_one_one
#check Laguerre.padeTable_uniform_proved
#check Laguerre.reducible_pairs_finite
#check Laguerre.exists_square_root_parameter_arithmetic
#check Laguerre.exists_arithmetic_counterexample_reducible_window
#check Laguerre.root_modulus_theorem
#print axioms Laguerre.root_modulus_theorem
```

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

-- Unconditional arithmetic in a growing parameter range.
#check Laguerre.exists_cubic_parameter_irreducible
#check Laguerre.exists_cubic_parameter_arithmetic
#print axioms Laguerre.exists_cubic_parameter_arithmetic
#check Laguerre.exists_subexponential_parameter_irreducible_primitive
#print axioms Laguerre.exists_subexponential_parameter_irreducible_primitive
#check Laguerre.exists_primitive_of_log_le_sqrt
#check Laguerre.exists_subexponential_parameter_arithmetic_of_classification
#check Laguerre.padeTable_subexponential_irreducible
#check Laguerre.padeTable_cubic_parameter_arithmetic
#check Laguerre.exists_polynomial_parameter_arithmetic
#print axioms Laguerre.exists_polynomial_parameter_arithmetic
#check Laguerre.padeTable_polynomial_parameter_arithmetic
#check Laguerre.two_pretransitive_of_coprime_node
#print axioms Laguerre.two_pretransitive_of_coprime_node
#check Laguerre.exists_two_pretransitive_containsAlternating
#check Laguerre.exists_small_parameter_arithmetic
#print axioms Laguerre.exists_small_parameter_arithmetic
#check Laguerre.padeTable_small_parameter_arithmetic

-- Retained classification-based and earlier intermediate interfaces.
#print Laguerre.MatveevRationalEstimate
#print Laguerre.InnerSoclePrimitiveClassification
#print Laguerre.SimultaneousRationalLogarithmLowerBound
#check Laguerre.uniform_from_matveev_inner_socle_and_simultaneous
#print axioms Laguerre.uniform_from_matveev_inner_socle_and_simultaneous
#check Laguerre.padeTable_uniform_from_matveev_inner_socle_and_simultaneous
#print Laguerre.BurnessGuralnickClassification
#print Laguerre.BurnessGuralnickWreathClassification
#print Laguerre.WeightedNearbyPowerEstimate
#print Laguerre.ResidualQuadraticInputs
#check Laguerre.uniform_from_three_universal_estimates_and_imaginary_bound
#print axioms Laguerre.uniform_from_three_universal_estimates_and_imaginary_bound

-- Generic full symmetric Galois group has no additional mathematical input.
#check Laguerre.generic_splittingField_galois_image_eq_top
#print axioms Laguerre.generic_splittingField_galois_image_eq_top
#check Laguerre.generic_root_adjoin_isAtom
#check Laguerre.exists_bounded_integral_hermite_jet_representatives

-- The full odd rank and the actual integral jets are now proved.
#print Laguerre.HermiteOddJetSurjectivity
#check Laguerre.hermiteOddJetSurjectivity
#print axioms Laguerre.hermiteOddJetSurjectivity
#check Laguerre.coarseIntegralHermiteJetInterpolation
#print axioms Laguerre.coarseIntegralHermiteJetInterpolation
#check Laguerre.RootBlock.imaginary_block_height_sixth
#print axioms Laguerre.RootBlock.imaginary_block_height_sixth

-- The retained classification route is restricted to the actual simple socle.
#check Laguerre.exists_rank_one_simple_socle_root_action
#print axioms Laguerre.exists_rank_one_simple_socle_root_action
#check Laguerre.exists_primitive_containsAlternating_of_inner_socle_classification

-- Every surviving block has two translates; odd degree excludes this.
#check Laguerre.exists_two_block_reduction_of_matveev
#check Laguerre.odd_degree_irreducible_primitive_of_matveev
#check Laguerre.odd_degree_uniform_of_matveev_and_classification

-- New block arithmetic and actual exceptional-action exclusions.
#check Laguerre.exists_no_pair_block
#check Laguerre.exists_many_blocks_height_of_matveev
#check Laguerre.exists_prime_order_large_fixedPointRatio
#check Laguerre.exists_no_cartesian_root_action
#check Laguerre.exists_no_subset_root_action
#print axioms Laguerre.exists_no_subset_root_action
#check Laguerre.exists_rough_prime_non_square_on_dense_set
#check Laguerre.exists_rough_prime_non_cube_on_dense_set

-- A universal finite combinatorial theorem, with no classification input.
#check Laguerre.Primitive.exists_sparse_common_fixed_subset_counts
#print axioms Laguerre.Primitive.exists_sparse_common_fixed_subset_counts
#check Laguerre.Primitive.subsetPermutationHom_injective
#check Laguerre.Primitive.SubsetWreathActionModel.alternatives
#check Laguerre.BurnessGuralnickWreathClassification.toClassification
#check Laguerre.exists_primitive_containsAlternating_of_classification

-- Actual data for quadratic-block height and the nearby-node argument.
#check Laguerre.RootBlock.conjugation_smul_eq_compl
#check Laguerre.RootBlock.polynomialTrace_difference_norm_sq
#check Laguerre.RootBlock.imaginary_block_height_of_integral_jets
#check Laguerre.Hermite.exists_ordered_positive_nodes
#check Laguerre.exists_nearbyBlockWitness
#check Laguerre.exists_no_rootBlock_of_weighted_powers

-- Normalized Padé polynomials, including their actual root actions.
#check Laguerre.padeTable_jet
#check Laguerre.padeTable_irreducible_of_matveev
#check Laguerre.padeTable_uniform_of_three_universal_estimates_and_imaginary_bound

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
#check Laguerre.strictMonoOn_root_modulus_excess
#print axioms Laguerre.strictMonoOn_root_modulus_excess

-- Actual root continuation and singular asymptotics.
#check Laguerre.exists_holomorphic_root_modulus
#check Laguerre.exists_singular_root_asymptotics
#check Laguerre.exists_holomorphic_root_modulus_complex_infty
#check Laguerre.exists_holomorphic_root_modulus_complex_infty_remainder
#check Laguerre.positive_root_count_eq_negative_interval
#check Laguerre.real_root_count_eq_negative_interval
#check Laguerre.upper_half_plane_root_count_eq_negative_interval

-- Sharp boundary support and a finite candidate, without a transform claim.
#check Laguerre.upper_modulus_im_eq_zero_on_sharp_tail
#check Laguerre.upper_modulus_boundary_im_support_subset
#check Laguerre.exists_origin_root_holder_bound
#check Laguerre.integrableOn_rootModulusBoundaryDensity
#check Laguerre.rootBoundaryCandidateMeasure_isFinite
#print axioms Laguerre.rootBoundaryCandidateMeasure_isFinite
#check Laguerre.rootBoundaryCandidateMeasure_noAtoms
#check Laguerre.real_derivative_ge_half_im_of_upperHalfPlane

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

The cubic-range theorem has no unproved estimate among its arguments: it
gives irreducibility and alternating containment for every positive integral
`s≤n³/(10 log n)` beyond one degree threshold. The new
`exists_polynomial_parameter_arithmetic` proves both conclusions throughout
`0<s≤n^A` for every fixed natural exponent `A`, with a threshold depending
on `A`. It uses actual coprime-slope inertia packets and the elementary
double-transitive small-support theorem, with no logarithmic-form or
classification input. The exact quantifier order and Padé offsets are
explained in [POLYNOMIAL_PARAMETER_PROOF.md](POLYNOMIAL_PARAMETER_PROOF.md).
This does not give one threshold uniform in `A`. The current all-parameter Galois implication is unconditional under irreducibility. Uniform irreducibility and the full arithmetic existence statement are now proved in `TheoremOneOne.lean`, using the actual scalar theorem internally.

The exceptional-action exclusion is also inspectable independently of the
arithmetic. Its sparse candidate set contains common fixed-subset counts for
every finite group action satisfying the stated high common fixed fraction.
Its proof uses orbit decompositions and a finite histogram count. The
arithmetic theorem then constructs an actual inertia subgroup whose common
fixed count avoids such a sparse set. Neither step assumes the universal
primitive classification. The final all-parameter primitive-to-alternating
step of that route accepts the restricted classification as an explicit
argument. The new double-transitive small-support route has a complete
elementary proof and is used in the unconditional polynomial range.

The two-block trace theorem derives the block-field membership, conjugate
pair selection, integrality, and squared-norm conditions from an actual
imaginary block. The theorem `coarseIntegralHermiteJetInterpolation`
constructs bounded integer coefficient arrays and their actual analytic jets,
using the now-proved `hermiteOddJetSurjectivity`. The actual block bound is
`log s<1000n⁶ log n`; the sharper fourth-power bound is not asserted by this
construction. The nearby-node witness constructs the actual independent
integers and controlled factorizations, and the quantitative basis and height
arguments now derive `WeightedNearbyPowerEstimate` from the literal
`SimultaneousRationalLogarithmLowerBound`. The sharper literal universal estimate remains an optional historical input. The current `MultiformRankReduction` proof supplies the weaker exponent 132 bound, and `WeakIntegralLogarithms` applies it to exclude the actual block window unconditionally.

## Independent finite calculations

[appell_certificate.py](appell_certificate.py) recomputes the 28 residues
printed in Appendix B from the defining falling-factorial coefficients. It
is an independent check of those arithmetic values. The Lean finite-field
factorizations and resultant proofs are separate declarations in the Appell
modules, checked by the Lean kernel.

[hermite_jet_rank_examples.py](hermite_jet_rank_examples.py) is an optional,
standard-library-only finite rank check:

```sh
python3 verification/hermite_jet_rank_examples.py
```

It constructs the exact scaled polynomial recurrence and the formal root in
`Q[T]/(h_n)`, checks the derivative inverse and all denominator units, and
certifies matrix ranks using nonzero minors modulo the prime `1000003`.
The matrices for `n=4` and `n=6` have full row rank `34` and `111`.
The `n=2` control has rank `4` with `5` rows; that degree is explicitly
excluded from `HermiteOddJetSurjectivity`. These are independent finite
calculations. The universal Lean proof is independently supplied by
`hermiteOddJetSurjectivity`; it does not infer rank from these examples.
The script remains separate from the mandatory project build and axiom audit.

## Mathematical coverage

The quantitative PNT dependency has a fixed source revision and a complete
license in [its provenance record](../PrimeNumberTheoremAnd/PROVENANCE.md).
Its prime-number-theorem proof is not replaced by an axiom. All fourteen
vendored modules are included in the declaration audit, including declarations
whose original namespace is global rather than `PrimeNumberTheoremAnd`.

The two-module prime-cycle Jordan proof has its own [provenance record](../PrimeCycleJordan/PROVENANCE.md) and Apache 2.0 license. Every declaration is audited by source module, including declarations in the preserved `CFSG` namespace. The local elementary commutator and conjugate-counting proofs have a separate [adaptation record](../third_party/DoubleTransitiveSupport_PROVENANCE.md). They are checked as `Laguerre` modules. No finite-simple-group classification theorem is imported from that external project.

[REVIEW.md](REVIEW.md) gives the manuscript-to-code coverage and identifies
the unfinished constructions. [AUDIT_2026-11-26.md](AUDIT_2026-11-26.md)
records an independent review of the new interfaces, constants, and analytic
dependencies. Neither document replaces the exact Lean theorem types.
