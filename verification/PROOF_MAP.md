# Proof map

This guide follows the current proof routes and lists representative public
declarations. All names are in namespace `Laguerre` unless another namespace is
shown. The linked source files give the complete hypotheses and types.

The [main README](../README.md) states the uniform theorem. The
[manuscript review](REVIEW.md) records differences in intermediate bounds and
the parts of the paper that remain unfinished. The theorem numbers below
refer to the [revised manuscript](../paper/Generalized_Laguerre_Revised.tex).

## Public results

| Result | Declaration | Source |
| --- | --- | --- |
| Effective Theorem 1.1 | `theorem_one_one_effective`, `theorem_one_one_effective_explicit` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Existential uniform arithmetic | `theorem_one_one`, `theorem_one_one_explicit`, `uniform_irreducibility` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Effective Padé-table corollary | `padeTable_uniform_effective` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Symmetric image in degrees 2 or 3 modulo 4 | `uniform_symmetric_mod_four_effective` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Exact computable set of reducible positive integral pairs | `effectiveReduciblePairs`, `mem_effectiveReduciblePairs` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Root-modulus representation | `root_modulus_theorem` | [RootModulusMain](../Laguerre/RootModulusMain.lean) |
| Explicit density, exact support, and sharp mass bounds | `OrderedRootLogFamily.sharp_root_modulus_theorem` | [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) |
| Full generic symmetric action | `generic_splittingField_galois_image_eq_top` | [GenericGalois](../Laguerre/GenericGalois.lean) |
| Arithmetic in degrees one through four | `arithmetic_degree_le_four` | [LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) |
| Rational Appell irreducibility | `Appell.eventually_family_irreducible_rational_scales`, `Appell.eventually_family_irreducible_rational` | [AppellIrreducibilityRational](../Laguerre/AppellIrreducibilityRational.lean) |
| Complete trimmed inertia cycle type | `Trimmed.node_inertia_card`, `Trimmed.exists_node_inertia_generator`, `Trimmed.exists_galois_node_cycle_type` | [TrimmedCompositeInertia](../Laguerre/TrimmedCompositeInertia.lean) |
| General splitting-field compositum | `Independence.splittingFieldCompositumEquiv_of_separable`, `Independence.splittingField_compositum_degree_of_separable` | [CompositumNormalization](../Laguerre/CompositumNormalization.lean) |
| Actual Laguerre compositum | `laguerreCompositumEquiv`, `laguerre_compositum_degree` | [CompositumLaguerre](../Laguerre/CompositumLaguerre.lean) |

The arithmetic endpoints use the actual polynomial `H` over `ℚ` and its
Galois permutation image on the complex root set. Their common cutoff is

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000
```

It is a closed computable natural expression. The decimal value and the
associated global reducibility search have not been evaluated. This finite
search concerns reducibility; the full Galois-exception set of Corollary 1.2
requires the separate arithmetic steps described below.

## The proof of Theorem 1.1

The following table follows the effective arithmetic route. Each stage
supplies the inputs used by the next deductions.

| Stage | Modules | Role |
| --- | --- | --- |
| Prime distribution | [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean), [EffectivePrimeIntervals](../Laguerre/EffectivePrimeIntervals.lean), [EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean) | Prove the actual Chebyshev estimate at `exp 2000000` and specified bounds for the prime intervals and counts used later. |
| Scalar logarithms | [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean), [ScalarNaturalCoefficient](../Laguerre/ScalarNaturalCoefficient.lean) | Prove the varying-rank prime logarithm estimate and its natural coefficient `2^65 * 50000^4`, with logarithmic exponent 4. |
| Irreducibility | [EffectivePrimeHeights](../Laguerre/EffectivePrimeHeights.lean), [EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean), [EffectiveSmallParameter](../Laguerre/EffectiveSmallParameter.lean), [EffectiveIrreducibilityFromTheta](../Laguerre/EffectiveIrreducibilityFromTheta.lean) | Combine height bounds, the four-fiber restriction, and the factor-degree/Farey estimates across both parameter ranges. |
| Simultaneous logarithms | [MultiformRankReduction](../Laguerre/MultiformRankReduction.lean), [ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean) | Prove a rational multiform estimate by rank descent, with a natural coefficient recurrence covering the eight-form application at ranks 9–33. |
| Primitivity | [EffectiveBlockReduction](../Laguerre/EffectiveBlockReduction.lean), [EffectiveImaginaryWindow](../Laguerre/EffectiveImaginaryWindow.lean), [EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean), [EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean) | Reduce a hypothetical block system to the imaginary quadratic window and exclude that window using the actual nearby-node witness. |
| Alternating containment | [EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean), [EffectivePolynomialOddNodes](../Laguerre/EffectivePolynomialOddNodes.lean), [EffectiveSemiprimeWidths](../Laguerre/EffectiveSemiprimeWidths.lean), [EffectivePrimitivePolylog](../Laguerre/EffectivePrimitivePolylog.lean), [EffectiveSmallSupport](../Laguerre/EffectiveSmallSupport.lean) | Establish double transitivity in the surviving primitive range and apply the proved small-support argument. |
| Assembly | [EffectiveTheoremOneOne](../Laguerre/EffectiveTheoremOneOne.lean), [TheoremOneOne](../Laguerre/TheoremOneOne.lean) | Take the maximum of the three natural cutoffs and supply the numerical prime certificate internally. |

### The logarithmic inputs are proved

`Slab.exponential_prime_logarithm_estimate_proved` supplies one absolute
exponential rank constant for arbitrary finite sets of distinct primes. The
[scalar note](SCALAR_LOGARITHM_PROOF.md) explains the auxiliary polynomial,
integer and half-integer extrapolation, multiquadratic separation, and parity
descent used in its proof.

`Multiform.exists_rational_multiform_estimate` proves, for every
`1 ≤ t ≤ r`, a constant `C > 0` such that the specified independent rational
logarithm systems satisfy a bound of the form

$$
\max_i |\Lambda_i| >
\exp\!\left(-C\,\Omega^{1/t}
                 (\log(B\Omega))^{4r}\right).
$$

Here the bases are positive rationals, their logarithms and the integer form
rows satisfy the stated independence conditions, the height caps are at least
2, and `B ≥ 4`. The coefficient depends on the ranks, not the bases or entries.
The natural rank recurrence supplies an eight-form bound with exponent 132
for every rank from 9 through 33. [WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean)
and [EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean) apply it to
the actual nodes. The [multiform note](MULTIFORM_LOGARITHM_PROOF.md) gives the
construction and reduction steps.

The fixed-eight rational estimate with coefficient `2^128` is supplied by
`fixedEightRationalLogarithmEstimate_proved` in
[BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean), using
the checked [Baker–Wüstholz development](../BakerWustholz/README.md).
The sharper historical Matveev and Loxton/Stewart interfaces are distinct
statements; their exact coefficients and exponents are not asserted by the
new sufficient estimates.

## Theorem 1.3 and root geometry

For every degree `n ≥ 2` and continuous actual positive-axis root branch
`α`, `root_modulus_theorem` constructs a unique finite positive measure
on `[0,n−1]` satisfying

$$
|\alpha(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t).
$$

It identifies the same Hermite root in the asymptotic expansion
`α(s) = −s + w√s + O(1)` and the mass
`(n−1)/3 + (Im w)^2/6`. It also proves absolute continuity, smoothness,
strict increase, strict concavity, and all strict alternating derivative signs
of the modulus excess.

| Ingredient | Representative declarations | Source |
| --- | --- | --- |
| Polynomial identities and root geometry | `discr_H`, `centered_partial_trace`, `roots_on_nonreal_ray_unique` | [Discriminant](../Laguerre/Discriminant.lean), [Traces](../Laguerre/Traces.lean), [RootRaySeparation](../Laguerre/RootRaySeparation.lean). |
| Analytic root continuation | `exists_analytic_root_log_on_slitPlane`, `exists_holomorphic_root_modulus` | [RootRepGlobal](../Laguerre/RootRepGlobal.lean), [RootModulusContinuation](../Laguerre/RootModulusContinuation.lean) |
| Hermite asymptotics | `exists_holomorphic_root_modulus_complex_infty`, `exists_holomorphic_root_modulus_complex_infty_remainder` | [HermiteGlobalAsymptotics](../Laguerre/HermiteGlobalAsymptotics.lean), [HermiteRemainder](../Laguerre/HermiteRemainder.lean) |
| Measure construction and density | `actualRootModulus_bernsteinMeasure_eq_candidate`, `actualRootModulus_candidate_spec` | [RootModulusMeasure](../Laguerre/RootModulusMeasure.lean), [RootModulusDensity](../Laguerre/RootModulusDensity.lean) |
| Exact support and branch coverage | `OrderedRootLogFamily.sharp_root_modulus_theorem`, `exists_ordered_root_branch_eq` | [RootModulusExactSupport](../Laguerre/RootModulusExactSupport.lean), [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) |

The sharp theorem gives the boundary density, support
`[0,n−1−min(i,n−1−i)]` for ordered label `i`, and both strict mass bounds.
`exists_ordered_root_branch_eq` shows that every continuous actual branch
belongs to this family. The [root-measure note](ROOT_MEASURE_PROOF.md)
explains the Cayley transformation, boundary reconstruction, support, and
uniqueness arguments.

## Local arithmetic, energy, and finite degrees

| Topic | Representative declarations | Source |
| --- | --- | --- |
| Four-fiber restriction | `four_fiber_prime_support` | [FourFiberTheorem](../Laguerre/FourFiberTheorem.lean) |
| Actual root packets and factor occupations | `Adelic.node_root_packets`, `Adelic.node_factor_occupation_dvd` | [LaguerreRootPackets](../Laguerre/LaguerreRootPackets.lean), [FactorOccupation](../Laguerre/FactorOccupation.lean) |
| Global matrix energy | `Adelic.adelic_matrix_energy`, `Adelic.laguerre_matrix_energy_budget` | [MatrixEnergy](../Laguerre/MatrixEnergy.lean), [LaguerreEnergy](../Laguerre/LaguerreEnergy.lean) |
| Factor and block energy | `Adelic.factor_energy_budget`, `RootBlock.laguerre_packet_energy_bound` | [EnergyProjectors](../Laguerre/EnergyProjectors.lean), [RootBlockEnergy](../Laguerre/RootBlockEnergy.lean) |
| Factor-degree obstruction | `farey_factor_degree`, `tangent_factor_degree` | [FactorPacketEnergy](../Laguerre/FactorPacketEnergy.lean), [UniformArithmetic](../Laguerre/UniformArithmetic.lean) |
| Hermite interpolation | `hermiteOddJetSurjectivity`, `coarseIntegralHermiteJetInterpolation` | [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) |
| Imaginary quadratic block height | `RootBlock.imaginary_block_height_sixth` | [MainProvedJets](../Laguerre/MainProvedJets.lean) |
| Generic root-field primitivity | `generic_root_adjoin_isAtom` | [GenericRootField](../Laguerre/GenericRootField.lean) |
| Exact quartic group | `quartic_galois_image_eq_alternating_iff_pell` | [LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) |

The proved imaginary block bound is `log s < 1000*n^6*log n`.
It suffices for the arithmetic proof; the manuscript's sharper fourth-power
intermediate bound is not claimed by this construction. The
[Hermite jet note](HERMITE_JET_PROOF.md) explains the exact rank theorem and
the coefficient bounds.

Degrees one through four have both arithmetic conclusions for every positive
integral parameter. The quadratic and cubic images are symmetric. The quartic
image is alternating exactly when `(s+1)^2 = 3*u^2+1` for some natural `u`,
and symmetric otherwise.

## Further applications and remaining scope

| Application | Proved content | Remaining construction |
| --- | --- | --- |
| Corollary 1.2 | Exact reducibility search, finite-group Runge criterion, and [RungeArithmeticFixedField](../Laguerre/RungeArithmeticFixedField.lean): actual fixed-field primes correspond to decomposition-group coset orbits; in an unramified fiber, degree-one primes correspond to fixed cosets. | Identification of the concrete cover's specialization and arithmetic infinity data, effective Runge bounds, and exact executable Galois-exception rows. |
| Exponential Padé table | [PadeTable](../Laguerre/PadeTable.lean) defines and verifies both normalized polynomials and their Taylor contact. [GaloisTransport](../Laguerre/GaloisTransport.lean) transports the actual root actions. | The uniform conclusion is complete in `padeTable_uniform_effective`. |
| Two-scale Appell family | [AppellConvolution](../Laguerre/AppellConvolution.lean) proves half-plane and strip preservation; [AppellConvolutionStrip](../Laguerre/AppellConvolutionStrip.lean) applies it to the actual family. [AppellIrreducibilityRational](../Laguerre/AppellIrreducibilityRational.lean) proves rational-parameter irreducibility for `b ≤ n^B`, `n^ε ≤ log a`, and nonexceptional scales `2 ≤ c ≤ n^(1/3472)`. | Computable degree cutoffs; the current thresholds are existential. |
| Trimmed exponentials | Exact coefficient and discriminant valuations, separability, and [TrimmedCompositeInertia](../Laguerre/TrimmedCompositeInertia.lean): actual inertia is cyclic of order `N/gcd(N,e)` with the full cycle formula. The earlier alternating/symmetric criteria remain available. | The complete uniform parameter-window application, including the sharp logarithmic estimate and global nonsquare-discriminant witnesses. |
| Composita | [CompositumParity](../Laguerre/CompositumParity.lean), [CompositumGalois](../Laguerre/CompositumGalois.lean), [CompositumNormalization](../Laguerre/CompositumNormalization.lean): actual splitting-field group and degree with all square-class relations. [CompositumLaguerre](../Laguerre/CompositumLaguerre.lean) supplies the family hypotheses. | The splitting-field conclusion is complete. |
| Jacobians, Hodge and Tate classes | The splitting-field conclusions needed for the arithmetic input are available. | The constructions and geometric theorems for Jacobians, their representations, and cycle classes. |

In particular, the arithmetic prime-fiber correspondence does not yet identify
the concrete cover's points at infinity or prove an integral-point bound. The
[manuscript review](REVIEW.md) states the required bridges and the exact
hypotheses of the trimmed-exponential local criteria.

## Additional interfaces and verification

Earlier fixed-polynomial, fourth-root, square-root, and large-parameter
theorems remain available. They can be useful independently of the coarse
absolute cutoff. The historical assembly interfaces, including
`uniform_from_prime_and_integral`,
`uniform_from_matveev_inner_socle_and_simultaneous`, and
`uniform_from_prime_and_nonsquare`, retain their explicit inputs.
These are alternative conditional implications. The effective public theorem
uses the proved instances and quantitative route described above.

The [logarithmic review](LOGARITHMIC_INPUT_REVIEW.md) and
[group-proof note](DOUBLE_TRANSITIVITY_ROUTE.md) distinguish those interfaces
from the current proof. The [cutoff note](EFFECTIVE_CUTOFF_STATUS.md) records
the complete natural expression.

Follow the [verification guide](README.md) to build every source module,
check the [literal public contracts](Statements.lean), audit transitive axioms,
and recompute the finite certificate. The allowed axioms are
`propext`, `Classical.choice`, and `Quot.sound`; an explicit hypothesis of
a conditional theorem must still be supplied.
