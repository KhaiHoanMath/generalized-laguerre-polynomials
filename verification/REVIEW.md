# Reading the manuscript alongside the Lean proofs

Khai-Hoan Nguyen-Dang, *Uniform irreducibility and Galois groups of generalized Laguerre polynomials*, Hexagon 2611.00087. Numbering below follows the [author's revised manuscript](../paper/Generalized_Laguerre_Revised.tex), preserved exactly as supplied.

## Status of Theorem 1.1

The Lean development does not yet establish the existence of the effective absolute degree bound in Theorem 1.1. It defines the Galois action on the complex roots of the specified rational polynomial. The formal end of the argument gives a degree threshold independent of the parameter **provided that** the preceding arithmetic and permutation-group estimates hold uniformly. These estimates occur as arguments to theorems. An axiom audit cannot decide whether such arguments have been supplied.

The hypotheses are meant to be read mathematically. Both parameter ranges of the irreducibility argument are now assembled from actual rational factors. The small range now has a complete proof: the uniform root gap `n/4 < ‖z‖-s+1`, prime-support, Padé, short-prime-interval, and prime-square arguments are all supplied internally. The large range requires the height bound derived from the explicit prime case of Matveev. The group argument still uses the primitive case, restrictions on invariant partitions, bounds for quadratic block fields, and a nearby-node exclusion. Cubic-range alternating containment and the full subpower obstruction under irreducibility are proved. The current main interface retains only Matveev's estimate and five reduced group estimates; no root-gap or boundary-sign input remains.

### New proofs for the uniform theorem

The current entry point is `uniform_from_matveev_and_reduced_group_estimates` in [Main.lean](../Laguerre/Main.lean). It derives the factor height from the prime specialization of Matveev's inequality and supplies the small-parameter arithmetic, tangent degree bound, Farey dichotomy, cubic alternating containment, full subpower block obstruction, and real quadratic block bound. The uniform root gap is now proved in [RootGapUniform](../Laguerre/RootGapUniform.lean), so no family-specific irreducibility input remains. The remaining group estimates are requested only for irreducible specializations above `s=n³/(10 log n)` and are displayed in `ReducedAlternatingInputs` in [AlternatingReduction](../Laguerre/AlternatingReduction.lean). The old records and conditional entry points are retained for compatibility.

[PrimeIntervals](../Laguerre/PrimeIntervals.lean) proves the actual shrinking prime count from the quantitative prime number theorem. The fourteen required PNT modules are vendored with a pinned source, retained authorship notices, and the complete Apache 2.0 license; their proof terms are included in the axiom audit. [SmallParameter](../Laguerre/SmallParameter.lean) then completes the small-range argument from the root gap. [CubicPrimitivity](../Laguerre/CubicPrimitivity.lean) supplies an actual long prime cycle and proves primitivity under irreducibility. [CubicAlternating](../Laguerre/CubicAlternating.lean) then applies the general prime-cycle Jordan theorem and completes alternating containment in this range, with no remaining primitive-case input. The two-module Jordan proof is pinned, attributed, and audited separately; see [its provenance](../PrimeCycleJordan/PROVENANCE.md).

[BlockPacketOccupation](../Laguerre/BlockPacketOccupation.lean) proves that a prime dividing a packet width divides every block occupation when it exceeds the block count and does not divide the node valuation. This follows from the rational degree of the actual block product and its p-adic norm. With the quantitative prime-width mass and deletion estimates, [BlockSubpower](../Laguerre/BlockSubpower.lean) excludes all block systems with at most `n^(101/200)` blocks in the subpower range.

The complementary case is proved in [BlockSubpowerLarge](../Laguerre/BlockSubpowerLarge.lean). The height-one Newton valuation is constructed in [HeightOneNewton](../Laguerre/HeightOneNewton.lean). The actual inertia fixed field is unramified at the chosen prime, and orbit products in that field force each nonunit inertia orbit to have at least the selected prime's size. Actual inertia fixes every unit-reduction root. Thus a block smaller than that prime lies entirely in one packet, and the exact packet cardinality forces the block size to divide the width. The prime-width and factorial-deletion argument selects a width violating that divisibility. All these arithmetic and action data are constructed internally in [HeightOnePackets](../Laguerre/HeightOnePackets.lean). The resulting full subpower theorem assumes irreducibility, which is exactly the case needed in Theorem 1.1's alternating-group reduction; no assertion for reducible specializations is claimed here.

[PairBlockLocal](../Laguerre/PairBlockLocal.lean) applies the same actual inertia theorem to blocks of size two. Odd widths divisible by three force every large-prime node valuation to be divisible by three. A finite factorization argument gives an actual positive cube-times-smooth decomposition. The global dense-power progression theorem is the remaining step in this pair-block route.

The standalone theorem `large_parameter_irreducible_of_matveev` in [UniformIrreducibility.lean](../Laguerre/UniformIrreducibility.lean) proves uniform irreducibility throughout `s ≥ n^(5/2)`, conditional only on `MatveevPrimeEstimate`. Its proof contains no supplied factor-degree, root-packet, or energy estimate. The pointwise theorem `irreducible_from_two_estimates` isolates exactly the small-parameter and reducible-height inputs.

The conclusion `∃ N, UniformFrom N` is an existential uniformity statement. The explicit numerical comparisons in the repository do not by themselves give a complete computable absolute threshold for Theorem 1.1. That effectivity claim and the final finite list of exceptional pairs must remain distinguished from the proved fixed-degree parameter cap and fixed-degree search.

The full general matrix energy inequality (Theorem 3.4) is proved in [MatrixEnergy.lean](../Laguerre/MatrixEnergy.lean). The new [LaguerreEnergy.lean](../Laguerre/LaguerreEnergy.lean) supplies its family-specific integrality, complex separation, prime norms and p-adic separation data. The archimedean argument uses a positive series for the chordal logarithmic kernel and circle averages. It includes unequal disk radii and tangencies.

### The Farey proof is now closed

| Step | Lean source and proved content |
| --- | --- |
| p-adic separation | [EnergyPadicSeparation](../Laguerre/EnergyPadicSeparation.lean): the Taylor expansion and differential equation bound the difference valuation by the root valuation plus `1/(p-1)` for `p≤n`, and plus zero for `p>n`. |
| Exact root packets | [RootPacketCount](../Laguerre/RootPacketCount.lean), [PacketOccupation](../Laguerre/PacketOccupation.lean), [LaguerreRootPackets](../Laguerre/LaguerreRootPackets.lean): weighted endpoints count roots with multiplicity; a node `p∣s+j`, `p>n`, gives exactly `n-j` roots of radius `r<1` and `j` roots of radius one. |
| Rational factor occupations | [FactorOccupation](../Laguerre/FactorOccupation.lean): the rational constant coefficient has integral p-adic valuation, giving `(n-j) ∣ e*k` for the actual number `k` selected by a monic rational factor. |
| Global factor energy | [PrimeNorms](../Laguerre/PrimeNorms.lean), [EnergyProjectors](../Laguerre/EnergyProjectors.lean): construct the prime norms and rational factor's invariant positive semidefinite charge matrix; prove the trace and energy bound. |
| Node selection and prime deletion | [FareyOccupation](../Laguerre/FareyOccupation.lean): prove the elementary prime count, exclude a possible close Farey denominator, and obtain the required large-prime logarithmic mass. |
| Complete factor-degree conclusion | [PacketEnergy](../Laguerre/PacketEnergy.lean), [FactorPacketEnergy](../Laguerre/FactorPacketEnergy.lean): identify exact packet energy, avoid repetition of large primes, and prove `farey_factor_degree` with the manuscript's constant `4800`. |

This proof does not assume the desired occupation divisibility, an inertia decomposition, the global factor-energy bound, or a prime-number-theorem estimate. The mathematical and numerical interfaces are independently reviewed in [AUDIT_2026-11-26.md](AUDIT_2026-11-26.md).

The partition side of Proposition 3.6 is proved in [BlockProjectors](../Laguerre/BlockProjectors.lean): the block matrix is a positive semidefinite idempotent with zero row sums and trace equal to the number of blocks minus one. Its exact occupation variance, sharp prime-support imbalance, and support divisibility are proved as well. [RootBlockEnergy](../Laguerre/RootBlockEnergy.lean) constructs the partition from an actual Galois block, transports it to the splitting field, and proves the global and finite-prime energy bounds with canonical prime norms. These ingredients now feed the completed small-count obstruction. They do not by themselves supply all fields of `ReducedAlternatingInputs`.

[PacketIrreducibility](../Laguerre/PacketIrreducibility.lean) proves the numerical criterion of Corollary 3.7 specialized to the Laguerre family, with an explicit finite set of admissible occupations and the exact integer minimum of `(nk-dN)²`. It also proves the purely local empty-occupation criterion for every positive integral parameter. The energy version assumes `n≥2` and `s≥n`, and its final finite inequalities must be rigorously verified in an application.

## Details in the author's revised copy

The earlier repository review recorded the following corrections. The present continuation uses the uploaded revised LaTeX as its working mathematical source; additional distinctions from the public preprint are recorded in the independent audit.

| Location | Change | Mathematical significance |
| --- | --- | --- |
| Lemma 4.12, first paragraph of the proof | Handle the identity before setting the number of moved letters to a positive integer. | For the identity, both sides of the last strict comparison are zero. The lemma itself applies to the identity vacuously. |
| Lemma 5.3, last paragraph of the proof | After Jordan's theorem gives a contradiction, conclude that the prime does not divide the subgroup order. Use the order-index formula to deduce divisibility of the index. | Supplies the second assertion of the lemma explicitly. |
| Introduction and Section 4.4.4 | Correct the possessive in Schur's name, the attribution of the Bessel irreducibility result, and one subject–verb agreement. | Editorial changes only. |

## Checks by part of the paper

**The new asymptotic construction.** [HermiteScaling](../Laguerre/HermiteScaling.lean) proves the identity `F_n(v,z)=v^n H_{n,v⁻²}(z/v−v⁻²)` and the Hermite fiber at `v=0`. [HermiteScalingDerivative](../Laguerre/HermiteScalingDerivative.lean) derives the parameter derivative `h_n'''/3` from the recurrence. [HermiteBranchAsymptotics](../Laguerre/HermiteBranchAsymptotics.lean) constructs analytic root germs and proves the real, imaginary, and modulus limits for actual Laguerre roots as `s→+∞`. In particular the modulus excess tends to `(n−1)/3+(Im z)²/6` at the branch associated with a Hermite root `z`. [HermiteModulusAsymptotics](../Laguerre/HermiteModulusAsymptotics.lean) adds the simultaneous reflection identity, an even normalized square-root germ, and the same exact limit for all complex approaches to the scaled origin. Its roots solve the actual Laguerre equation. [HermiteGlobalAsymptotics](../Laguerre/HermiteGlobalAsymptotics.lean) proves the matching with actual global branches on a right half-disc and transfers the limit to every complex approach to infinity in the slit plane. The theorem constructs one such global branch for each Hermite root. [HermiteRemainder](../Laguerre/HermiteRemainder.lean) proves the stronger `O(1/s)` remainder on the same full slit-plane filter by fourth-order Taylor expansion and evenness. The actual boundary sign is now proved by canonical logarithms and local crossing phases. Construction of the general positive representing measures remains unfinished.

[HermiteModulusReal](../Laguerre/HermiteModulusReal.lean) now proves the missing local reality identification: the two uncentered germs are conjugates for real scaling parameters, and the chosen square root is their actual modulus. [NegativeIntervals](../Laguerre/NegativeIntervals.lean) proves all roots positive and simple on `s<1−n`, and exact coefficient sign variation `m` on `−m<s<1−m`, giving positive-root multiplicity count at most `m`. [NegativeIntervalExact](../Laguerre/NegativeIntervalExact.lean) now supplies the matching lower bound: it persists all simple positive residual roots to one common nearby regular base, continues them through a convex strip, and preserves positivity and distinction. Thus the positive-root count is exactly `m`, including the edge cases `m=0` and `m=n`.

**Section 2 and Appendix A.** The formal proofs include the polynomial identities, the gamma integral, the count of real roots, the strict annulus and the strict bound for the real part of any partial sum of distinct centered roots (Proposition 2.2). The trace proof uses actual eigenvectors for the tridiagonal matrix and the diagonal weights of the projection onto their span. The two-cluster divisibility works for an arbitrary submultiset with integral sum. It gives the sharp gcd/lcm bounds of Proposition 2.4 and the unconditional fixed-degree irreducibility range. The lower bound for root moduli is formalized for every real s≥1, including the exact Schur constant, by the direct boundary-sign and maximum-principle argument. The modulo-prime trace argument in Proposition 2.11 uses a universal integral polynomial of subset sums and commutes with reduction at primes where roots coalesce. For Theorem 2.15, the proof runs from a reducible integral normalization over the rationals through the three exceptional centered traces and the two square-degree cases to the strict bound b³n⁶. The uniform nearby-integer height estimate, and hence the large-parameter irreducibility conclusion, are now derived conditionally from Matveev's precise prime-logarithm statement. In Appendix A, the global regular root covering, normalized holomorphic logarithms, holomorphic continuation of the actual modulus, analytic ramified germs at every singular fiber, simple positive residual roots, preservation of real-branch signs, and nonreal-ray separation are now proved in `RootRepGlobal`, `RootModulusContinuation`, `RootRepSingular`, `NegativeFibers`, `RootRepRealContinuation`, and `RootRaySeparation`. The exact positive-root counts between crossings and the global exterior complex limit are also proved in `NegativeIntervalExact` and `HermiteGlobalAsymptotics`. The canonical-log argument now proves the nonnegative boundary sign, including the exact phases of actual vanishing branches and persistence of positive residual branches. The Cauchy integral constructing the general representing measure remains unfinished. General measure uniqueness and the explicit absolutely continuous measure in degree two are proved. [BernsteinAnalysis](../Laguerre/BernsteinAnalysis.lean) now proves the full derivative formulas and smoothness for a finite representing measure, strict signs under positive mass away from zero, total-mass asymptotics, and the zero-endpoint limit when there is no atom at zero. [RootRepQuadraticAnalysis](../Laguerre/RootRepQuadraticAnalysis.lean) applies these results to the actual quadratic roots and identifies the mass as `1/2`.

**Section 3.** The proofs of the exact Padé Wronskian, nonvanishing of the factor resultant, the global lower bound (3.21), the tangent budget (3.16) for monic rational factors, and the prime-square obstruction are independent of the final uniformity assumptions. The other budget in Proposition 3.9 is stated with a geometric root-gap input; `quarter_root_gap_of_one_le` now supplies that input for every real parameter s≥1. The formal Newton-polygon argument proves multiplicativity of the extreme indices attaining a weighted Gauss norm, works with actual polynomial coefficients, and transfers the obstruction to rational factors. The full global energy inequality and its quantitative Farey application are proved. The small-parameter argument is now complete with no unproved mathematical input; its root gap is proved and its short-interval prime estimate follows from the audited quantitative PNT.

**Section 4.** The formal development includes prime-cycle and block criteria, the Hermite separation bound, and the passage from vanishing relative power traces to a cyclic intermediate extension. The imaginary quadratic estimate gives the stated constant 1000 from its analytic and arithmetic hypotheses. Among the outstanding steps are the simultaneous-logarithm and density estimates, construction of the required Laurent jets with the stated heights, and deduction of the trace identities from the geometric interpolation problem. The final reduction distinguishes real and imaginary quadratic block fields and checks the comparisons in Theorem 4.28.

**Section 5.** Eisenstein at the generic parameter gives a Lean proof of irreducibility over K(s) in characteristic zero. This assertion concerns a rational function field. For rational specializations the manuscript uses additional arithmetic. The cyclic normalizer calculation and the finite group criteria at infinity have formal proofs. The passage from the number of places at infinity to a computable list of integral points uses effective Runge theory. The development does not output the exceptional positive integral pairs of the paper. The proofs for degrees five through seven also give an independent group-theoretic route that avoids the classification of transitive groups.

**Section 6 and Appendix B.** The independent Python calculation recomputes all 28 printed residues modulo 479 from the defining falling-factorial coefficients. The Lean proof also treats the factorization certificate over the field of 17,903 elements. The weighted Gauss norm gives the irreducibility implication under the endpoint-valuation criterion for trimmed exponentials. For composita, the project proves the subdirect-product result for the alternating factors, the corresponding reduction to sign vectors, and the field-theoretic relation between products of signs and products of discriminant square classes. The full compositum theorem and the applications concerning Hodge groups, Tate classes, and products of Jacobians are not claimed as completed Lean theorems.

## References checked against the arguments

- Hajir's conjectures, his small-degree results, and the specialization at a fixed parameter should be distinguished from the manuscript's threshold uniform in every positive integral parameter. [Hajir, *Algebraic properties of a family of generalized Laguerre polynomials*](https://arxiv.org/abs/math/0406307)
- The square-discriminant classification used for Table 1 concerns a different input from alternating containment. Both are needed to identify the full Galois group. [Banerjee, Filaseta, Finch and Leidy, Théorème 2.1](https://doi.org/10.5802/jtnb.822)
- The fixed-point-ratio input into the primitive-group reduction is an external theorem. [Burness and Guralnick, Corollary 2](https://seis.bristol.ac.uk/~tb13602/docs/BG_fpr_revised.pdf)
- The single-factor ℓ-adic Lie algebra input in the Jacobian application concerns number fields, irreducible polynomials of degree greater than four, and symmetric or alternating Galois group. [Zarhin, *Very simple 2-adic representations and hyperelliptic jacobians*](https://arxiv.org/abs/math/0109014)

The computational certificate and the axiom audit can be rerun with the command in the repository README.


## The direct boundary-sign route to the root gap

The direct proof plan is now completely formalized, including its actual local sign provider.
[HermiteGlobalCoverage](../Laguerre/HermiteGlobalCoverage.lean) proves that every
actual root at every slit-plane parameter belongs to one of the constructed
Hermite branches. The full complex remainder is consequently available for
every actual root. [RootBoundaryLimits](../Laguerre/RootBoundaryLimits.lean)
constructs continuous upper boundary extensions of roots and moduli at every
real parameter, including the multiple-root fibers.

[RootParameterGeometry](../Laguerre/RootParameterGeometry.lean) proves the
Charlier ratio half-plane property directly from the degree recurrence.
Actual roots therefore avoid the nonnegative real axis throughout the slit
parameter plane. The canonical root logarithms `log(−F)+πi` are analytic
and have imaginary part in `(0,2π)`. The positive normalization at parameter
one gives the exact global formula
`Q=exp((L_F+L_G−2πi)/2)`. This is a proved identity; equality with an
arbitrary continued logarithm is not assumed.

[SingularRootMatching](../Laguerre/SingularRootMatching.lean) constructs a
complete family of ramified and residual germs near every singular fiber,
then matches every actual vanishing root branch with one fixed germ.
[SingularRootArguments](../Laguerre/SingularRootArguments.lean) proves the
exact canonical-log matching formula and the unique odd-grid index
`j : Fin (n−m)`. [ResidualCrossingGerm](../Laguerre/ResidualCrossingGerm.lean)
constructs actual positive residual root and logarithm germs even at a
critical parameter; positivity and one fixed phase, zero or `2π`, persist
on both neighboring real sides. The maximal rotated vanishing germ is
positive on the negative side by conjugation and simple-root uniqueness
in [CrossingPositiveGerm](../Laguerre/CrossingPositiveGerm.lean).

[RootCrossingAssembly](../Laguerre/RootCrossingAssembly.lean) now proves `rootModulusCrossingSignSamples` for every degree. Its actual phase data are constructed from the proved vanishing/residual dichotomy, with no additional matching or sign hypothesis.
[RootBoundaryInterval](../Laguerre/RootBoundaryInterval.lean) proves that a
single nonnegative sample supplies the sign throughout a regular negative
interval. [RootBoundaryInduction](../Laguerre/RootBoundaryInduction.lean)
performs the finite induction across the crossings. The boundary sign is
automatic on the positive axis, at the crossing points, and to the left of
all singularities.

[RootGapBoundary](../Laguerre/RootGapBoundary.lean) proves the rest of the
analytic argument. With `h(s)=Q(s)−s`, the complex asymptotics give a real
limit at infinity. The maximum modulus theorem applied to `exp(i h)` on
upper half-discs gives `Im h≥0` in the upper half-plane from its boundary
sign. Taking a vertical derivative at a positive real point then gives
`h′≥0`. The Schur-parameter bound propagates by monotonicity to every real
`s≥1`. [RootBoundaryGap](../Laguerre/RootBoundaryGap.lean) combines this
with actual Hermite coverage, giving the exact `n/4` gap needed in `Main`.

[RootGapUniform](../Laguerre/RootGapUniform.lean) supplies all these inputs internally and exports the unconditional gap theorem. This direct route proves the root gap without constructing a
representing measure. The slit-contour formula, integrability of the boundary
density, and full general representing-measure theorem remain separate
obligations. Theorem 1.1 still retains Matveev and the five reduced group estimates.
The theorem statements and their remaining inputs should be read
independently of the transitive axiom audit.
