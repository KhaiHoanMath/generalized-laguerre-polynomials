# Proof map

This guide maps the retained main results to their public declarations and
proof dependencies. Names are in namespace `Laguerre` unless another
namespace is shown; each source link gives the complete theorem type.

The [library entry point](../Laguerre.lean) has six direct imports.
[RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) also imports
[RootModulusMain](../Laguerre/RootModulusMain.lean), so the retained scope has
seven named root modules. Every `Laguerre` proof module belongs to their
transitive import closure. The [main README](../README.md) summarizes the
results; theorem numbers follow the
[manuscript](../paper/Generalized_Laguerre_Revised.tex).

## Public results

| Result | Representative declarations | Source |
| --- | --- | --- |
| Effective Theorem 1.1 for the actual polynomial and root action | `theorem_one_one_effective`, `theorem_one_one_effective_explicit` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Existential uniform theorem and irreducibility | `theorem_one_one`, `theorem_one_one_explicit`, `uniform_irreducibility` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Both normalized exponential Padé polynomials | `padeTable_uniform_effective` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Symmetric image in degrees 2 or 3 modulo 4 | `uniform_symmetric_mod_four_effective` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Exact computable set of reducible positive integral pairs | `effectiveReduciblePairs`, `mem_effectiveReduciblePairs`, `reducible_pairs_finite` | [TheoremOneOne](../Laguerre/TheoremOneOne.lean) |
| Root-modulus representation for every continuous actual branch | `root_modulus_theorem` | [RootModulusMain](../Laguerre/RootModulusMain.lean) |
| Explicit density, exact support, and strict mass bounds | `OrderedRootLogFamily.sharp_root_modulus_theorem`, `exists_ordered_root_branch_eq` | [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) |
| Arithmetic in degrees one through four and the quartic Pell criterion | `arithmetic_degree_le_four`, `quartic_galois_image_eq_alternating_iff_pell` | [LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) |
| Full generic symmetric action in characteristic zero | `generic_splittingField_galois_image_eq_top` | [GenericGalois](../Laguerre/GenericGalois.lean) |
| Proved finite-group criterion for Runge's method | `Effective.multiple_orbits_hermite_inertia_proved` | [EffectiveRungeGroups](../Laguerre/EffectiveRungeGroups.lean) |
| Actual fixed-field prime fibers and the unramified degree-one criterion | `Effective.card_primesOver_fixedField_eq_orbits`, `Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset` | [RungeArithmeticFixedField](../Laguerre/RungeArithmeticFixedField.lean) |

## Effective uniform arithmetic

The common degree cutoff is the closed natural expression

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000
```

For every `n ≥ theoremOneOneCutoff` and every positive integer `s`,
`theorem_one_one_effective_explicit` concludes

$$
H_{n,s}\text{ is irreducible over }\mathbb Q,\qquad
A_{\operatorname{Roots}(H_{n,s})}
\le \operatorname{im}\bigl(\operatorname{Gal}(H_{n,s})
\curvearrowright\operatorname{Roots}_{\mathbb C}(H_{n,s})\bigr).
$$

The theorem supplies every prime-distribution, logarithmic, factor, and
group estimate internally. Its cutoff uses natural arithmetic, powers,
factorials, maxima, and finite recursions. The decimal value and the
associated global reducibility search have not been evaluated.

### The effective proof chain

| Stage | Sources | Mathematical role |
| --- | --- | --- |
| Numerical prime certificate | [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean), [EffectivePrimeIntervals](../Laguerre/EffectivePrimeIntervals.lean), [EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean) | Prove $\lvert\vartheta(x)-x\rvert\le5x/(\log x)^2$ for $x\ge e^{2000000}$, then derive the required interval and counting bounds. |
| Uniform irreducibility | [EffectivePrimeHeights](../Laguerre/EffectivePrimeHeights.lean), [EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean), [EffectiveSmallParameter](../Laguerre/EffectiveSmallParameter.lean), [EffectiveIrreducibilityFromTheta](../Laguerre/EffectiveIrreducibilityFromTheta.lean) | Use the four-fiber height bound, the actual root gap, prime-square restrictions, and the tangent/Farey factor-degree bounds to cover all positive parameters. |
| Primitivity | [EffectiveBlockReduction](../Laguerre/EffectiveBlockReduction.lean), [EffectiveImaginaryWindow](../Laguerre/EffectiveImaginaryWindow.lean), [EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean), [EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean) | Reduce a hypothetical block system to an imaginary quadratic block, bound its parameter height, and exclude the resulting nearby-node configuration with the proved simultaneous estimate. |
| Alternating containment in primitive actions | [EffectiveSmallSupport](../Laguerre/EffectiveSmallSupport.lean), [EffectivePolynomialOddNodes](../Laguerre/EffectivePolynomialOddNodes.lean), [EffectiveSemiprimeWidths](../Laguerre/EffectiveSemiprimeWidths.lean), [EffectivePrimitivePolylog](../Laguerre/EffectivePrimitivePolylog.lean), [EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean) | Construct small-support permutations and transitive inertia packets; establish double transitivity and apply the elementary support theorem. The fixed-eight logarithm estimate reduces every remaining primitive case to the tenth logarithmic power range. |
| Final assembly | [EffectiveTheoremOneOne](../Laguerre/EffectiveTheoremOneOne.lean), [TheoremOneOne](../Laguerre/TheoremOneOne.lean) | Take the maximum of the irreducibility, primitivity, and primitive alternating cutoffs, then supply the numerical prime certificate. |

The irreducibility argument is more than the union of a small-parameter
range and a large-height range. The small-parameter proof treats
$s<n^{5/2}$; the reducible-height estimate, Farey alternative, and tangent
lower bound exclude a proper factor in the complementary range.
The [cutoff note](EFFECTIVE_CUTOFF_STATUS.md) records the actual natural
expressions and their comparisons.

The group argument uses the elementary double-transitivity and
small-support route. The [group note](DOUBLE_TRANSITIVITY_ROUTE.md) follows
its current effective assembly, including the full cost of deleting
smooth nodes.

### Proved logarithmic estimates

| Estimate used | Supplied coefficient and endpoint | Source |
| --- | --- | --- |
| Varying-rank prime logarithm estimate | `Slab.scalarNaturalCoefficient = 2^65 * 50000^4`, logarithmic exponent 4; `Slab.exponential_prime_logarithm_estimate_nat` | [ScalarNaturalCoefficient](../Laguerre/ScalarNaturalCoefficient.lean), [scalar proof note](SCALAR_LOGARITHM_PROOF.md) |
| Fixed-eight rational logarithm estimate | Coefficient `2^128`; `fixedEightRationalLogarithmEstimate_proved` | [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean), [Baker–Wüstholz sources](../BakerWustholz/README.md) |
| Simultaneous estimate for eight integral forms | Natural rank-33 coefficient `Multiform.Explicit.weakEightCoefficient` and exponent 132; `Multiform.Explicit.weak_integral_eight_explicit` | [ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean), [multiform proof note](MULTIFORM_LOGARITHM_PROOF.md) |

The [logarithmic input note](LOGARITHMIC_INPUT_REVIEW.md) gives the precise
height, independence, coefficient, and nonvanishing conditions. The
effective endpoint invokes the proved estimates with those conditions
discharged.

### Corollaries at the same cutoff

[PadeTable](../Laguerre/PadeTable.lean) identifies the actual normalized
Padé numerator and denominator, and
[GaloisTransport](../Laguerre/GaloisTransport.lean) transports their root
actions. The cutoff applies to the numerator degree independently of the
other table index, and likewise to the denominator degree.

[PositiveDiscriminant](../Laguerre/PositiveDiscriminant.lean) supplies the
discriminant argument giving the full symmetric image when
$n\equiv2,3\pmod4$.

[ReducibleExceptions](../Laguerre/ReducibleExceptions.lean) combines a
fixed-degree parameter bound with a finite decision procedure.
`mem_effectiveReduciblePairs` proves the exact equivalence

$$
(n,s)\in\texttt{effectiveReduciblePairs}
\iff n>0,\ s>0,\ H_{n,s}\text{ is reducible over }\mathbb Q.
$$

This finite-set construction proves the reducibility conclusion of
Corollary 1.2. The additional Galois-exception work is described below.

## Complete root-modulus theorem

For every $n\ge2$ and continuous choice $\alpha(s)$ of an actual root
for $s>0$, `root_modulus_theorem` constructs a unique finite positive
measure on $[0,n-1]$ with

$$
|\alpha(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t).
$$

The measure is absolutely continuous. The same theorem identifies a
purely imaginary Hermite root $w$, with $|\operatorname{Im}w|$ a zero
of Mathlib's probabilists' Hermite polynomial, such that

$$
\alpha(s)=-s+w\sqrt s+O(1),\qquad
\mu([0,n-1])=\frac{n-1}{3}+\frac{(\operatorname{Im}w)^2}{6}.
$$

The modulus excess is smooth, strictly increasing, strictly concave,
and has strict alternating derivative signs in every positive order.

| Ingredient | Representative declarations | Source |
| --- | --- | --- |
| Root geometry | `discr_H`, `centered_partial_trace`, `roots_on_nonreal_ray_unique` | [Discriminant](../Laguerre/Discriminant.lean), [Traces](../Laguerre/Traces.lean), [RootRaySeparation](../Laguerre/RootRaySeparation.lean) |
| Global analytic continuation | `exists_analytic_root_log_on_slitPlane`, `exists_holomorphic_root_modulus` | [RootRepGlobal](../Laguerre/RootRepGlobal.lean), [RootModulusContinuation](../Laguerre/RootModulusContinuation.lean) |
| Hermite asymptotics and remainder | `exists_holomorphic_root_modulus_complex_infty`, `exists_holomorphic_root_modulus_complex_infty_remainder` | [HermiteGlobalAsymptotics](../Laguerre/HermiteGlobalAsymptotics.lean), [HermiteRemainder](../Laguerre/HermiteRemainder.lean) |
| Measure construction and boundary density | `actualRootModulus_bernsteinMeasure_eq_candidate`, `actualRootModulus_candidate_spec` | [RootModulusMeasure](../Laguerre/RootModulusMeasure.lean), [RootModulusDensity](../Laguerre/RootModulusDensity.lean) |
| Exact support and coverage of all branches | `OrderedRootLogFamily.sharp_root_modulus_theorem`, `exists_ordered_root_branch_eq` | [RootModulusExactSupport](../Laguerre/RootModulusExactSupport.lean), [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) |

For ordered label $i$, set
$L_i=n-1-\min(i,n-1-i)$ and let $\theta_i$ be its Hermite mass.
The sharp theorem gives the explicit boundary-density measure, support
exactly $[0,L_i]$, and

$$
\frac{\theta_i s}{s+L_i}<|\alpha_i(s)|-s<\theta_i
\qquad(s>0).
$$

`exists_ordered_root_branch_eq` proves that every continuous actual branch
belongs to this ordered family. The
[root-measure note](ROOT_MEASURE_PROOF.md) explains the boundary
reconstruction, support, and uniqueness arguments.

## Arithmetic and geometric ingredients retained for the main proofs

| Topic | Representative declarations | Source |
| --- | --- | --- |
| Four-fiber arithmetic restriction | `four_fiber_prime_support` | [FourFiberTheorem](../Laguerre/FourFiberTheorem.lean) |
| Actual root packets and factor occupations | `Adelic.node_root_packets`, `Adelic.node_factor_occupation_dvd` | [LaguerreRootPackets](../Laguerre/LaguerreRootPackets.lean), [FactorOccupation](../Laguerre/FactorOccupation.lean) |
| Global matrix energy | `Adelic.adelic_matrix_energy`, `Adelic.laguerre_matrix_energy_budget` | [MatrixEnergy](../Laguerre/MatrixEnergy.lean), [LaguerreEnergy](../Laguerre/LaguerreEnergy.lean) |
| Factor-degree estimates | `farey_factor_degree`, `tangent_factor_degree` | [FactorPacketEnergy](../Laguerre/FactorPacketEnergy.lean), [UniformArithmetic](../Laguerre/UniformArithmetic.lean) |
| Actual Hermite jet surjectivity | `hermiteOddJetSurjectivity` | [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) |
| Imaginary quadratic block height | `RootBlock.imaginary_block_height_sixth` | [MainProvedJets](../Laguerre/MainProvedJets.lean) |

The block-height construction proves $\log s<1000n^6\log n$, which is
the bound used by the effective primitivity argument. The
[Hermite jet note](HERMITE_JET_PROOF.md) explains its rank and coefficient
estimates.

## Low degrees and the generic Galois group

[LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) proves
irreducibility and alternating containment in every degree from one
through four, for every positive integral parameter. Degrees two and
three have full symmetric image. In degree four the image equals $A_4$
exactly when

$$
(s+1)^2=3u^2+1
$$

for some $u\in\mathbb N$, and equals $S_4$ otherwise.

[GenericGalois](../Laguerre/GenericGalois.lean) proves the full symmetric
action over the rational function field of any characteristic-zero base
field, in every degree $n\ge2$. Generic irreducibility gives
transitivity. The actual inertia packet of width $n-1$ gives double
transitivity, and the packet of width two supplies a transposition.
The public endpoint concerns the polynomial's actual splitting field.

## Galois-exception finiteness and the remaining effective bound

[EffectiveRungeGroups](../Laguerre/EffectiveRungeGroups.lean) proves the
finite-group criterion for the Hermite inertia cycle type, with the
prime-cycle Jordan theorem supplied internally. For a transitive subgroup
missing the alternating group and a decomposition subgroup satisfying
the displayed normalizer condition, it gives more than one orbit on the
coset space.

[RungeArithmeticFixedField](../Laguerre/RungeArithmeticFixedField.lean)
identifies primes of the integral closure in the actual intermediate
fixed field with decomposition-group coset orbits. In the unramified
case, it identifies the existence of a degree-one prime with the
existence of a fixed coset.

The concrete Laguerre application is now proved.
[RungeLaguerreSpecialization](../Laguerre/RungeLaguerreSpecialization.lean)
constructs the actual unramified positive fiber and its specialized Galois
embedding. [RungeLaguerreInfinityOrbits](../Laguerre/RungeLaguerreInfinityOrbits.lean)
constructs the actual infinity places and proves multiple primes, hence
`ef<d`, for every eligible fixed-field cover.

The local DVR jet construction, integral primitive equation, conjugate
localizations, convergent Laurent realizations, and full analytic branch
factorization supply the entire Runge finiteness argument.
[CorollaryOneTwo](../Laguerre/CorollaryOneTwo.lean) concludes global
Galois-exception finiteness and combined arithmetic-exception finiteness
without any of these steps as an extra hypothesis.

[GaloisExceptionSearch](../Laguerre/GaloisExceptionSearch.lean) separately
provides total executable membership and exact bounded rows, using finite
certificates for the actual splitting-field degree. Constructing all Runge
data and a global parameter cutoff through executable representations
remains unfinished. The qualitative finiteness theorem is not an
executable stopping rule. See the [detailed proof note](GALOIS_EXCEPTION_PROOF.md).

## Verification

The [verification guide](README.md) describes the current gate:
build every retained source, check the
[literal public statements](Statements.lean), and audit transitive axiom
dependencies. The allowed axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The literal statement checks separately ensure that the
public arithmetic and root-modulus endpoints have the intended
polynomials, actions, quantifiers, and hypotheses.
