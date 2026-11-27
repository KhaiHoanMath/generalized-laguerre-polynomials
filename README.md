# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean 4 companion to the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript source](paper/Generalized_Laguerre_Revised.tex) · [Public preprint on Hexagon](https://hexagonmath.org/pdf/2611.00087v1) · [Lean entry point](Laguerre.lean) · [Manuscript review and proof coverage](verification/REVIEW.md) · [Latest continuation and proof audit](verification/CONTINUATION_2026-11-27.md) · [Earlier proof audit](verification/AUDIT_2026-11-27.md)

The revised LaTeX source is the exact author-supplied copy used in this continuation. The theorem numbering below follows that copy.

**Formalization status. Theorem 1.1 remains conditional for arbitrary positive integral parameters.** The strongest general entry point now requires the rational Matveev estimate, a restricted primitive-group classification, the literal rational simultaneous-logarithm theorem, and surjectivity of a concrete finite Hermite odd-jet matrix. The nearby logarithmic coordinates and all their quantitative bounds are proved. The imaginary argument constructs actual common-disk branches, a common integral Taylor denominator, bounded polynomial representatives, and bounded integer lifts from that rank assertion; its remaining gap is the qualitative rank proof. The generic polynomial now has a proved full symmetric Galois group over every characteristic-zero field. Regular-normal, solvable-normal, and literal diagonal action obstructions are also proved. The three universal arithmetic/group inputs and the finite rank assertion remain open.

The existing unconditional results give irreducibility and alternating containment for **`0 < s ≤ n³/(10 log n)`**, and irreducibility and actual Galois primitivity for **`log s < n^(1/8)`**, each above a threshold independent of the positive integral parameter. Constructing an effective numerical cutoff remains unfinished. Every Galois conclusion concerns the actual root action. All missing results are visible theorem hypotheses; no `sorry` or additional axiom supplies them.

## Main declarations

Declaration names are in namespace `Laguerre`, with additional namespaces shown explicitly. Each linked file gives the exact hypotheses.

| Manuscript result | Public Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.1: uniform arithmetic | `uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity` | [Strongest conditional reduction](Laguerre/MainFiniteJets.lean); three universal inputs and a concrete finite-matrix rank assertion, listed below |
| Theorem 1.1 in the range `0 < s ≤ n³/(10 log n)` | `exists_cubic_parameter_arithmetic` | [Unconditional irreducibility and alternating containment, with one threshold independent of s](Laguerre/CubicArithmetic.lean) |
| Irreducibility and primitivity for `log s < n^(1/8)` | `exists_subexponential_parameter_irreducible_primitive` | [Unconditional, with one threshold independent of the positive integral parameter](Laguerre/SubexponentialArithmetic.lean); alternating containment in this range is proved separately from the universal classification alone |
| Theorem 1.1 in the range `0 < s < n^(5/2)` | `exists_small_parameter_arithmetic` | [Unconditional irreducibility and alternating containment, with one threshold independent of s](Laguerre/SmallParameterArithmetic.lean) |
| Theorem 1.1 in odd degree | `odd_degree_uniform_of_matveev_and_classification` | [Only the two universal inputs remain](Laguerre/MainClassification.lean); neither quadratic estimate is assumed |
| Corollary 1.2: effective finite exceptional set | `reducibleParameterRow`, `mem_reducibleParameterRow` | [Exact executable reducibility search in each fixed degree](Laguerre/ExceptionalPairsSearch.lean); the full effective Galois exception set and a uniform computable cutoff remain unfinished |
| Theorem 1.3: root-modulus representation | `measure_eq_of_bernsteinExcess_eq`, `quadratic_root_modulus_measure_unique` | [General uniqueness](Laguerre/RootRepresentation.lean), [degree-two existence and consequences](Laguerre/RootRepQuadraticAnalysis.lean), and general consequences from a supplied measure; arbitrary-degree existence remains unfinished |
| Corollary 1.4: exponential Padé table | `padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_jet_surjectivity` | [Both actual normalized polynomials inherit the four remaining inputs](Laguerre/MainFiniteJets.lean); [unconditional arithmetic in the corresponding cubic regions](Laguerre/CubicArithmetic.lean) |
| Proposition 3.21: uniform irreducibility | `uniform_irreducible_of_matveev` | [Matveev is the sole remaining input](Laguerre/UniformIrreducibility.lean); all family-specific analytic and arithmetic estimates are proved |
| Small-parameter irreducibility | `exists_small_parameter_irreducible` | [Complete proof](Laguerre/UniformIrreducibility.lean), using the proved general root gap and shrinking prime intervals |
| Prime intervals used in the Padé argument | `exists_prime_interval_lower` | [Proved from the audited quantitative PNT](Laguerre/PrimeIntervals.lean) |
| Cubic-range Galois action | `eventually_cubic_has_prime_cycle`, `exists_cubic_galois_primitive` | [Actual long prime cycle; primitivity under irreducibility](Laguerre/CubicPrimitivity.lean) |
| Cubic-range alternating containment | `exists_cubic_containsAlternating` | [Complete proof conditional only on irreducibility](Laguerre/CubicAlternating.lean), using the audited prime-cycle Jordan theorem |
| Full subpower block obstruction | `exists_no_subpower_block` | [Every nontrivial block system excluded under irreducibility in the stated range](Laguerre/BlockSubpowerLarge.lean); both block-count regimes proved |
| Actual inertia and packet support | `RootBlock.size_dvd_nodeWidth` | [Unit-root fixedness, orbit lower bound, and packet-cardinality divisibility constructed](Laguerre/HeightOnePackets.lean) |
| Cubic progression obstruction | `exists_rough_prime_non_cube` | [Proved for every fixed positive step and smoothness multiplier, uniformly for initial term at least `k^(5/2)`](Laguerre/ProgressionCubeUniform.lean) |
| Dense square and cube progressions | `exists_rough_prime_non_square_on_dense_set`, `exists_rough_prime_non_cube_on_dense_set` | [Square](Laguerre/ProgressionSquareUniform.lean) and [cube](Laguerre/ProgressionCubeUniform.lean) obstructions tolerate an omitted proportion at most `1/1000` |
| Exclusion of blocks of size two | `exists_no_pair_block` | [Complete proof above the cubic range, under irreducibility](Laguerre/PairBlockExclusion.lean) |
| Many-block parameter bound | `exists_many_blocks_height_of_matveev` | [Proved from `MatveevRationalEstimate`, with coefficient `24000·2^68` and a parameter-independent cutoff](Laguerre/BlockHeight.lean) |
| Uniform small support | `exists_smallSupport_all_parameters` | [Complete proof for every positive integral parameter under irreducibility](Laguerre/PrimitivePrimeOrder.lean) |
| Prime-order fixed-point ratio | `exists_prime_order_large_fixedPointRatio` | [An actual prime-order root permutation with ratio strictly greater than `1/√(p+1)`](Laguerre/PrimitivePrimeOrder.lean); classification remains separate |
| Finite subset and Cartesian action lemmas | `Primitive.even_homogeneous_subset_period_le_two`, `Primitive.cartesian_fixed_point_factorization`, `Primitive.cartesian_support_ne_three` | [Subset counting and period obstruction](Laguerre/PrimitiveSubsetCycles.lean), [Cartesian fixed points](Laguerre/PrimitiveCartesian.lean), and [minimum support](Laguerre/PrimitiveCartesianSupport.lean) proved |
| Exclusion of Cartesian root actions | `exists_no_cartesian_root_action` | [Actual root action excluded from every nontrivial Cartesian product model above the cubic range](Laguerre/PrimitiveCartesianExclusion.lean), under irreducibility; no Ford estimate or cyclic inertia generator is assumed |
| Exclusion of proper subset root actions | `exists_no_subset_root_action` | [Every action on ℓ-subsets with `2 ≤ ℓ < m/2` excluded above the cubic range](Laguerre/PrimitiveSubsetExclusion.lean), under irreducibility; the proof treats arbitrary inertia subgroups |
| Primitive alternating containment | `exists_primitive_containsAlternating_of_classification` | [All family-specific arithmetic proved](Laguerre/PrimitiveClassificationReduction.lean); the universal finite-group classification remains an explicit input |
| Structural two-block reduction | `exists_two_block_reduction_of_matveev` | [Every remaining block has exactly two translates and `sqrt n < log s`](Laguerre/TwoBlockReduction.lean), assuming rational Matveev |
| Actual nearby-node construction | `exists_nearbyBlockWitness` | [Nine multiplicatively independent nodes with actual power decompositions and controlled cofactors](Laguerre/NearbyBlockWitness.lean); no logarithmic-form estimate is assumed |
| Nearby-block exclusion | `exists_no_rootBlock_of_weighted_powers` | [All family arithmetic proved from one universal weighted-powers estimate](Laguerre/NearbyBlockExclusion.lean) |
| Actual imaginary quadratic traces | `RootBlock.conjugation_smul_eq_compl`, `RootBlock.polynomialTrace_difference_norm_sq` | [Conjugation, actual block-field membership, and integral squared norms proved](Laguerre/ImaginaryBlockTrace.lean) |
| Quantitative nearby logarithm coordinates | `WeightedNearbyPowerData.exists_simultaneousData` | [Original independent bases, one integer denominator, rational numerator/denominator heights, and the weighted height product constructed](Laguerre/NearbySimultaneousData.lean) |
| Weighted nearby powers from the literal logarithm theorem | `weightedNearbyPowerEstimate_of_simultaneous_logarithms` | [Complete reduction, including the absolute constant](Laguerre/NearbyLoxtonReduction.lean); only the simultaneous lower bound is assumed |
| Enlarged nearby-node window | `exists_no_rootBlock_of_simultaneous_logarithms_seventh` | [Actual block exclusion up to `log s ≤ n⁷`](Laguerre/NearbyLoxtonReduction.lean), assuming only the simultaneous logarithm theorem |
| Regular and diagonal root-action obstructions | `exists_no_regular_normal_root_action`, `exists_no_diagonal_root_action` | [Regular-normal exclusion](Laguerre/PrimitiveRegularNormalExclusion.lean) and [literal diagonal exclusion](Laguerre/PrimitiveDiagonalExclusion.lean); no classification or logarithm estimate assumed |
| Restricted primitive alternating containment | `exists_primitive_containsAlternating_of_nondiagonal_classification` | [All family-specific premises proved](Laguerre/PrimitiveClassificationNondiagonal.lean); remaining universal classification is explicit |
| Actual common Hermite disk | `exists_hermite_root_on_explicit_disk` | [Every actual Hermite root has a holomorphic branch on `|v| < 1/(n+1)`](Laguerre/HermiteBranchDisk.lean) |
| Actual integral Hermite Taylor representatives | `exists_bounded_integral_hermite_jet_representatives` | [Common denominator `(n!)^(4n²+2)` and coefficient bound `exp(8n³ log n)` proved](Laguerre/HermiteJetHeights.lean) |
| Imaginary height from qualitative matrix rank | `coarseIntegralHermiteJetInterpolation_of_surjectivity` | [Actual bounded integer jets constructed from concrete odd-jet surjectivity](Laguerre/HermiteJetSurjectivity.lean); [height bound `log s < 1000n⁶ log n`](Laguerre/ImaginaryJetInput.lean) follows |
| Generic symmetric Galois group | `generic_splittingField_galois_image_eq_top` | [Unconditional over every characteristic-zero field for every `n≥2`](Laguerre/GenericGalois.lean); actual inertia packets are constructed internally |
| Generic root-field primitivity | `generic_root_adjoin_isAtom` | [No proper intermediate field in the actual generic root extension](Laguerre/GenericRootField.lean), from the proved generic Galois group |
| Elementary Matveev cases and exact reduction | `matveev_one_term`, `matveev_of_no_cancellation`, `matveevRationalEstimate_iff_coprime_nondegenerate` | [One-term and no-cancellation proofs](Laguerre/MatveevElementary.lean); [equivalence with the nondegenerate coprime core](Laguerre/MatveevReduction.lean) |
| All sufficiently large n, uniformly for s ≥ n^(5/2) | `large_parameter_irreducible_of_matveev` | [Matveev's estimate is the sole unproved input](Laguerre/UniformIrreducibility.lean) |
| Lemma 3.20: Farey alternative | `farey_factor_degree` | [Proved for every actual monic rational factor under the lemma's size hypotheses](Laguerre/FactorPacketEnergy.lean) |
| Lemma 3.15: tangent factor-degree bound | `tangent_factor_degree` | [Proved](Laguerre/UniformArithmetic.lean) |
| Theorem 3.4: adelic matrix energy | `Adelic.adelic_matrix_energy` | [Proved for the stated general data](Laguerre/MatrixEnergy.lean) |
| Laguerre matrix energy and factor budget | `Adelic.laguerre_matrix_energy_budget`, `Adelic.factor_energy_budget` | [Family-specific data constructed and estimates proved](Laguerre/LaguerreEnergy.lean), [factor application](Laguerre/EnergyProjectors.lean) |
| Exact local root packets and occupations | `Adelic.node_root_packets`, `Adelic.node_factor_occupation_dvd` | [Root counts](Laguerre/LaguerreRootPackets.lean) and [divisibility for rational factors](Laguerre/FactorOccupation.lean) proved |
| Proposition 3.6: factor and block projectors | `Energy.chargeMatrix_blockMass`, `Energy.blockProjector_blockMass`, `Energy.blockProjector_prime_support_imbalance` | [Factor projector](Laguerre/EnergyProjectors.lean) and [block projector, occupation variance, and prime support bounds](Laguerre/BlockProjectors.lean) proved |
| Energy of an actual Galois block | `RootBlock.energyMatrix_data`, `RootBlock.laguerre_packet_energy_bound` | [Orbit partition, splitting-field transport, matrix properties, and global and finite-prime energy bounds constructed](Laguerre/RootBlockEnergy.lean) |
| Corollary 3.7 specialized to H | `irreducible_of_normalized_packet_minima` | [Finite numerical irreducibility criterion](Laguerre/PacketIrreducibility.lean) proved for n ≥ 2 and s ≥ n |
| Theorem 2.5: representing measure | General uniqueness; `quadratic_root_modulus_measure_unique` in degree two | [General existence remains unfinished](Laguerre/RootRepresentation.lean); [degree-two existence](Laguerre/RootRepQuadratic.lean) and [analytic consequences](Laguerre/RootRepQuadraticAnalysis.lean) proved |
| Appendix A: global root continuation | `exists_analytic_root_log_on_slitPlane` | [Holomorphic nonvanishing root branches and normalized logarithms](Laguerre/RootRepGlobal.lean) proved |
| Appendix A: holomorphic modulus | `exists_holomorphic_root_modulus` | [Holomorphic continuation agrees with the actual modulus on the positive axis](Laguerre/RootModulusContinuation.lean) |
| Appendix A: singular crossings | `exists_singular_root_asymptotics`, `negative_fiber_geometry` | [Analytic ramified germs with the exact crossing constant](Laguerre/RootRepSingular.lean), and [simple positive residual roots](Laguerre/NegativeFibers.lean) proved |
| Negative real parameter intervals | `positive_root_count_eq_negative_interval` | [Exactly m positive roots for −m < s < 1−m and m ≤ n](Laguerre/NegativeIntervalExact.lean), from actual continuation and Descartes |
| Proposition 2.7 and Appendix A: ray separation | `roots_on_nonreal_ray_unique` | [Distinct roots lie on distinct nonreal rays for every real parameter](Laguerre/RootRaySeparation.lean) |
| Hermite asymptotics underlying Corollary 2.6 | `exists_laguerre_root_hermite_asymptotics` | [Actual Laguerre root branches near infinity and all three asymptotic limits proved](Laguerre/HermiteBranchAsymptotics.lean) |
| Appendix A: global complex asymptotics | `exists_holomorphic_root_modulus_complex_infty` | [Every Hermite root determines actual global roots and a holomorphic modulus with the exact limit throughout the slit plane](Laguerre/HermiteGlobalAsymptotics.lean) |
| Appendix A: complex remainder | `exists_holomorphic_root_modulus_complex_infty_remainder` | [The actual global modulus satisfies `Q(s)=s+θ+O(1/s)` throughout the slit plane at infinity](Laguerre/HermiteRemainder.lean) |
| Coverage by Hermite branches | `exists_root_modulus_through_with_hermite_asymptotics` | [Every root at every positive real parameter belongs to a global branch with the full-slit asymptotics and remainder](Laguerre/HermiteCoverage.lean) |
| General root gap | `schur_root_gap_of_one_le`, `quarter_root_gap_nat` | [Complete proof for every real parameter at least one, with no degree cutoff or supplied analytic input](Laguerre/RootGapUniform.lean) |
| Strict increase in Theorem 1.3 | `strictMonoOn_root_modulus_excess` | [Every continuous choice of an actual root has strictly increasing modulus excess, in every degree at least two](Laguerre/RootModulusStrict.lean); no analytic parametrization or measure is assumed |

The new Farey proof starts with the polynomial coefficients. Weighted Newton endpoints count the roots of each local radius. The norm of a rational factor's constant coefficient gives the occupation divisibility. A Galois-invariant rank-one matrix then connects these counts to the global energy inequality. The prime-counting and correction-sum bounds needed here are proved by elementary estimates inside Lean; the Farey theorem has no external prime-distribution hypothesis.

For s ≥ n and log n ≥ 10000, and a positive semidefinite, Galois-invariant matrix Q with zero row sums, the proved elementary matrix budget is

$$
\mathcal E(Q)\le\operatorname{tr}(Q)
\left(\frac12\log s+\frac{31}{20}\log n+\log40\right).
$$

This uses the proved correction bound `S(n) ≤ (21/20) log n` and disks of radius `sqrt(s/n)/20`. Its constants differ from the manuscript's sharper prime-sum version. It implies the exact factor bound needed in Lemma 3.17, `E < 3 n x(1-x) log s`, and preserves the Farey constant 4800.

The numerical criterion minimizes the integer square `(nk-dN)²` over the finite admissible occupations `max(0,d-j) ≤ k ≤ min(d,n-j)` with `N=n-j` and `N ∣ e k`. It proves irreducibility if every candidate degree is excluded by an empty occupation set or by the explicit energy comparison. The purely local theorem `irreducible_of_packet_occupations` applies for every positive s. These criteria provide further routes for verified finite specializations.

## New steps toward Theorem 1.1

The small-parameter proof uses the now-proved root gap

$$
\frac n4<|z|-s+1\qquad(H_{n,s}(z)=0),
\qquad 0<s<n^{5/2}.
$$

[PrimeSupportSharp](Laguerre/PrimeSupportSharp.lean) proves the coefficient-one prime-support estimate and a bound for the number of distinct prime factors. These combine with the Padé budget to force a proper factor degree above `n/(400000 log n)`. The quantitative PNT gives more than `4d/(5 log n)` primes in `(n-d,n]`; the prime-square obstruction gives at most `8d/sqrt(n)+6` in the small-parameter range. The bounds contradict each other for all sufficiently large n. The complete argument is [SmallParameter](Laguerre/SmallParameter.lean).

The unconditional range is sharpened in [CubicArithmetic](Laguerre/CubicArithmetic.lean). If a proper factor has degree `d≤n/2`, the exact prime-square count now gives

$$
\pi(n)-\pi(n-d)\le \frac{6sd}{n^3}+6.
$$

For `s≤n³/(10 log n)`, this is at most `3d/(5 log n)+6`, while the proved prime interval theorem gives a strict lower bound `4d/(5 log n)`. The same Padé degree bound eventually gives `d>40 log n`, absorbing the rounding allowance. Thus irreducibility is unconditional throughout the full cubic range. Combining it with the proved long-cycle alternating-containment theorem gives `exists_cubic_parameter_arithmetic`. The Padé numerator and denominator inherit this stronger range with their exact degree and parameter substitutions.

[SubexponentialArithmetic](Laguerre/SubexponentialArithmetic.lean) exports a further direct consequence of the completed estimates. The tangent and Farey argument proves irreducibility whenever `log s < n^(1/8)`, after the small-parameter theorem is supplied internally. No logarithmic-form estimate is needed when this height inequality is the stated parameter range. The complete subpower obstruction also proves that every sufficiently large irreducible specialization with `log s ≤ sqrt n` is primitive. Combining the two gives unconditional irreducibility and primitivity for `s < exp(n^(1/8))`. The separate alternating-containment corollary takes only `BurnessGuralnickClassification`. The normalized Padé numerator and denominator inherit the unconditional irreducibility range with their respective parameter substitutions.

The PNT proof is an attributed, pinned dependency from **PrimeNumberTheoremAnd**, through its Lean 4.33 Goldbach port. The fourteen required source modules are included with their Apache 2.0 license; documentation metadata was removed without changing the mathematical proofs. [Provenance and exact source revision](PrimeNumberTheoremAnd/PROVENANCE.md). The verification script audits every declaration in this dependency as well as the Laguerre declarations.

The cubic prime selection, its actual Newton slope, divisibility of the splitting-field Galois order, and the resulting long prime cycle are proved in [CubicPrimes](Laguerre/CubicPrimes.lean), [CubicNewton](Laguerre/CubicNewton.lean), and [CubicPrimitivity](Laguerre/CubicPrimitivity.lean). [CubicAlternating](Laguerre/CubicAlternating.lean) applies the general prime-cycle Jordan theorem and proves alternating containment in this range conditional only on irreducibility. The two-module Jordan proof by Yawara Ishida is included from a pinned CFSG source revision with its Apache 2.0 license; it imports only Mathlib and is independently covered by the axiom audit. [Jordan provenance](PrimeCycleJordan/PROVENANCE.md).

The full subpower obstruction is now proved. Write `a` for the number of blocks and `b` for their size. If `a ≤ n^(101/200)`, [BlockPacketOccupation](Laguerre/BlockPacketOccupation.lean) obtains occupation divisibility from the degree of the actual block product, and [BlockSubpower](Laguerre/BlockSubpower.lean) gives an energy contradiction. If `a > n^(101/200)`, the block size is smaller than the selected width prime. The actual inertia group fixes every unit-reduction root, while the Newton slope forces each nonunit inertia orbit to have at least that prime's size. A block cannot mix the two packets, so `b` must divide the node width. Prime-width selection and factorial deletion produce a width violating this divisibility. [BlockSubpowerLarge](Laguerre/BlockSubpowerLarge.lean) assembles both cases. The argument constructs the inertia action and its fixed field; it does not require a cyclic inertia generator as an input.

The pair-block argument is now complete. [PairBlockLocal](Laguerre/PairBlockLocal.lean) proves that odd widths divisible by three force every large-prime node valuation to be divisible by three. [ProgressionCubeUniform](Laguerre/ProgressionCubeUniform.lean) proves that, for fixed positive integers `d,C`, every sufficiently long primitive progression `A+d*j`, `0≤j<k`, with `A≥k^(5/2)` has a prime `p>C*k` whose valuation in one term is not divisible by three. The cubic determinant estimate, maximal-valuation deletion, cofactor counting, and logarithmic mass argument are proved inside Lean. Normalization by the gcd of the initial term and the step then gives [PairBlockExclusion](Laguerre/PairBlockExclusion.lean). The square case is also proved in [ProgressionSquareUniform](Laguerre/ProgressionSquareUniform.lean), and both versions tolerate up to `k/1000` omitted indices. The full arbitrary-exponent theorem with the manuscript's optimized density constants is not claimed.

[BlockHeight](Laguerre/BlockHeight.lean) completes the many-block height argument. Actual inertia forces divisibility of node valuations by a prime `P∈(n/3,n/2]`. A maximal-valuation allocation and a two-budget selection choose the two widths `P,2P` with at most six assigned small primes and a combined cofactor logarithm at most `1000(log n)²`. Their exact power decompositions give a nonzero rational logarithmic form with at most eight terms. The explicit Matveev input yields

$$
\log s\le (24000\cdot2^{68})(\log n)^9
$$

whenever both the block size and the number of blocks are at least three, above a common degree cutoff. The witness, prime selection, logarithmic identity, and absorption of `log s/n` are all constructed in the proof.

[PrimitiveSmallSupportLocal](Laguerre/PrimitiveSmallSupportLocal.lean) constructs a nonidentity actual inertia element supported on at most the node width. The cubic progression obstruction applied to short progressions of triple widths gives arbitrarily small relative support above the cubic range. Three-cycles from cubic alternating containment handle the complementary range. [PrimitivePrimeOrder](Laguerre/PrimitivePrimeOrder.lean) therefore proves, for each positive integer `c`, a uniform cutoff after which there is a nonidentity Galois element with `c·support≤n`. A suitable power has prime order and no larger support. For `c=3`, its fixed-point ratio is at least `2/3>1/√(p+1)`. The classification theorem itself remains an input; its exceptional action models are now excluded by proofs.

The Cartesian exceptional actions are excluded above the cubic range. [PrimitiveInertiaFixed](Laguerre/PrimitiveInertiaFixed.lean) proves that the common fixed set of an actual inertia subgroup has exactly the complementary node label as its cardinality. [PrimitiveCartesianCounts](Laguerre/PrimitiveCartesianCounts.lean) counts the possible common fixed-set sizes: at proportion at least `(q−1)/q`, there are at most `4n/q²` proper candidate counts. Dense cubic progressions produce a node outside that set. [PrimitiveCartesianExclusion](Laguerre/PrimitiveCartesianExclusion.lean) assembles the contradiction for an equivariant Cartesian model of the actual roots.

The proper subset actions are also excluded. [PrimitiveSubsetCommonSupport](Laguerre/PrimitiveSubsetCommonSupport.lean) combines directed-boundary counting with averaging over the subgroup to prove `q·T ≤ 4m`, for `q≥1` and `1≤ℓ≤m/2`, where `T` is the union of the base supports, whenever the common fixed ℓ-subsets have proportion at least `(q−1)/q`. [PrimitiveSubsetFibers](Laguerre/PrimitiveSubsetFibers.lean) and [PrimitiveSubsetOrbitCounts](Laguerre/PrimitiveSubsetOrbitCounts.lean) encode each common fixed count by the histogram of nontrivial orbit sizes. A stars-and-bars bound and an integer binomial comparison give at most `64·binomial(m,ℓ)/q²` possible outputs, for `q=1000000` and sufficiently large `m`. [PrimitiveFixedCountGeneral](Laguerre/PrimitiveFixedCountGeneral.lean) supplies an actual inertia subgroup whose fixed count avoids that set. [PrimitiveSubsetExclusion](Laguerre/PrimitiveSubsetExclusion.lean) handles all `2 ≤ ℓ < m/2`, including the finitely bounded small-base case.

[PrimitiveClassificationReduction](Laguerre/PrimitiveClassificationReduction.lean) therefore obtains primitive alternating containment from one universal classification proposition, stated for arbitrary finite faithful primitive actions. [TwoBlockReduction](Laguerre/TwoBlockReduction.lean) isolates the remaining imprimitive case: exactly two blocks, with `sqrt n < log s`. Odd degree rules it out. [ImaginaryBlockTrace](Laguerre/ImaginaryBlockTrace.lean) supplies the actual conjugation and algebraic-integer norm steps for the imaginary quadratic case; the actual bounded integral jets are now constructed from the concrete finite odd-jet rank assertion in [HermiteJetSurjectivity](Laguerre/HermiteJetSurjectivity.lean), whose rank proof remains unfinished.

[NearbyBlockWitness](Laguerre/NearbyBlockWitness.lean) now constructs the arithmetic data for the final two-block obstruction. The widths are primes in `(n/2,n]`; actual inertia forces divisibility of all large-prime node valuations by the corresponding width. Maximal-valuation allocation and two-budget deletion retain more than `5^8` nodes with at most two assigned small primes and cofactor logarithm at most `1000(log n)²`. The proved independence lemma selects nine multiplicatively independent nodes. [NearbyBlockExclusion](Laguerre/NearbyBlockExclusion.lean) supplies the remaining scalar contradiction from the universal rank-eight weighted-powers estimate. Its quantification is purely arithmetic, with no polynomial or block in its data type; that universal estimate itself remains unproved. [NearbyLogForms](Laguerre/NearbyLogForms.lean) proves the rational independence of the eight log ratios, preservation of row independence in any representation by logarithmic bases, the exact power-factorization expansion, and `0<|Λᵢ|≤n/s`. The quantitative coordinate and height bounds are now proved in [NearbySimultaneousData](Laguerre/NearbySimultaneousData.lean), and [NearbyLoxtonReduction](Laguerre/NearbyLoxtonReduction.lean) proves the weighted-powers estimate from the literal simultaneous lower bound. That lower bound remains the sole input to this part of the argument.

[HermitePositiveNodes](Laguerre/HermitePositiveNodes.lean) constructs the ordered positive imaginary Hermite nodes. [HermitePositiveBranches](Laguerre/HermitePositiveBranches.lean) constructs their simultaneous analytic germs and the exact polynomial odd parts used by the block argument. These results, together with actual block-field integrality, supply the algebraic and qualitative analytic data. The continuation proves a numerical common disk, root and Taylor bounds, pole cancellation from finite odd-jet equations, and the full analytic height deduction in [ImaginaryPolynomialJets](Laguerre/ImaginaryPolynomialJets.lean). Existence of bounded integral coefficient arrays satisfying those equations remains necessary.

The analytic continuation starts from the actual polynomial family. Properness and local inverses give its root covering; simply connected lifting gives global branches and logarithms. At `s=-m`, the substitution `s=ρ^(n-m)-m`, `X=ρw` gives a polynomial family with exactly `n-m` simple limiting roots satisfying

$$
w^{n-m}=-c_m,
\qquad c_m=\frac{m!(n-m-1)!(n-m)!}{n!}>0.
$$

Its implicit root germs prove the complex asymptotics `X/ρ → w`. [RootRepRealContinuation](Laguerre/RootRepRealContinuation.lean) proves preservation of reality and sign on connected real regular parameter sets. [NegativeIntervalExact](Laguerre/NegativeIntervalExact.lean) continues the simple positive residual roots from each singular fiber through its adjacent regular strip and proves exactly `m` positive roots for `−m<s<1−m`, `m≤n`. [RootRaySeparation](Laguerre/RootRaySeparation.lean) proves the radial Wronskian identity and rules out two distinct roots on a nonreal ray for every real parameter. The actual local crossing signs and global nonnegative modulus boundary values are now proved in [RootCrossingAssembly](Laguerre/RootCrossingAssembly.lean) and [RootGapUniform](Laguerre/RootGapUniform.lean). The general representing-measure construction remains unfinished.

For finite positive measures on a compact nonnegative interval, [BernsteinAnalysis](Laguerre/BernsteinAnalysis.lean) proves smoothness, the derivative formulas, and convergence to the total mass. Positive mass away from zero gives all strict derivative signs, strict increase, and strict concavity. For the actual degree-two measure, [RootRepQuadraticAnalysis](Laguerre/RootRepQuadraticAnalysis.lean) proves that mass is 1/2 and discharges this positivity condition.

[HermiteScaling](Laguerre/HermiteScaling.lean) identifies the regular scaled family with the original Laguerre polynomial. [HermiteScalingDerivative](Laguerre/HermiteScalingDerivative.lean) proves its first parameter derivative is one third of the third Hermite derivative. The analytic implicit function theorem then constructs, at every Hermite root z, an actual Laguerre root for all sufficiently large real s with modulus excess tending to `(n−1)/3 + (Im z)²/6`. [BernsteinAsymptotics](Laguerre/BernsteinAsymptotics.lean) identifies this limit with the mass whenever the same branch has a representing measure. Global branch ordering is proved; construction of the general representing measure remains unfinished.

[HermiteModulusAsymptotics](Laguerre/HermiteModulusAsymptotics.lean) proves the simultaneous reflection identity and constructs an even holomorphic normalized square-root germ. With `s=v⁻²`, it gives actual paired Laguerre roots and the complex limit `q(v)/v²−v⁻² → (n−1)/3+(Im z)²/6` as `v→0`. [HermiteModulusReal](Laguerre/HermiteModulusReal.lean) proves that the paired roots are conjugate for real scaling parameters and that `q(v)/v²` equals their actual modulus. [HermiteGlobalAsymptotics](Laguerre/HermiteGlobalAsymptotics.lean) now proves the global matching identities on a right half-disc. The principal inverse square root then transfers the limit to `Q(s)−s` along every complex approach to infinity in the slit plane, including approaches arbitrarily close to the slit. The theorem constructs the global branches and assumes no matching condition. [HermiteRemainder](Laguerre/HermiteRemainder.lean) upgrades this to `Q(s)=s+θ+O(1/s)`, where `θ=(n−1)/3+(Im z)²/6`, by the fourth-order Taylor expansion of the even analytic germ. The remainder theorem constructs the actual global branches and assumes no matching condition.

[HermiteCoverage](Laguerre/HermiteCoverage.lean) proves that these branches cover every root at every positive parameter. The upper boundary extensions and their continuity are also proved. The shorter maximum-principle route is complete: the actual crossing phases give nonnegative boundary values, the maximum principle gives a nonnegative imaginary part in the upper half-plane, and the vertical derivative gives monotonicity of the modulus excess on the positive axis. The Schur-parameter estimate then gives the general root gap in [RootGapUniform](Laguerre/RootGapUniform.lean). No representing measure, boundary sign, or matching condition is supplied as a hypothesis to that theorem.

A second complete route, [RootBoundaryFullSign](Laguerre/RootBoundaryFullSign.lean), proves the sign for `n≥2` through an ordered family of actual boundary logarithms and then deduces the same root gap. The local crossing route covers every degree, with vacuous or elementary small-degree endpoints. The two routes are proved independently of the general representing-measure construction.

[RootModulusStrict](Laguerre/RootModulusStrict.lean) strengthens monotonicity to strict increase for every actual branch in degree at least two. The positive-axis excess is real analytic. Equality at two parameters would make it constant on their interval, and analytic uniqueness would make it constant on the whole positive axis. Its limit at zero is zero, while its Hermite limit is positive. This contradiction proves strict increase without assuming any measure. The complete Bernstein representation and its higher derivative signs still require the general measure construction.

## Selected unconditional results

The table gives representative results from the project. Each linked file contains the exact statement and its namespace.

| Paper or topic | What Lean proves | Source |
| --- | --- | --- |
| Normalization, differential equation, and Schur's discriminant | Exact coefficients, monicity, Appell derivative, recurrence, differential equation, and the resultant and discriminant formulas in every positive degree | [Basic](Laguerre/Basic.lean), [Discriminant](Laguerre/Discriminant.lean) |
| Section 2, root geometry | Gamma integral for positive real parameters, real-root counts, strict annulus, and the strict bound for every proper partial centered trace (`centered_partial_trace`), and the root-modulus gap at s=1 | [RealRoots](Laguerre/RealRoots.lean), [Annulus](Laguerre/Annulus.lean), [Traces](Laguerre/Traces.lean), [RootGap](Laguerre/RootGap.lean) |
| Degenerate fibers | The congruence of Lemma 2.3 for arbitrary submultisets with integral sum. Proposition 2.4 implies irreducibility for all integral s ≥ ⌊n²/4⌋ⁿ, n ≥ 2. Integral subset-trace polynomials over general coefficient rings, compatibility with reduction, and the radical divisibility of Proposition 2.11 | [TwoCluster](Laguerre/TwoCluster.lean), [ParameterCap](Laguerre/ParameterCap.lean), [IntegralTraces](Laguerre/IntegralTraces.lean), [Specialization](Laguerre/Specialization.lean) |
| Four-fiber estimate (Theorem 2.15) | Every reducible rational specialization with coprime positive numerator a and denominator b has two distinct labels i,j in {0,1,2,3} with rad((a+ib)(a+jb)) < b³n⁶ | [FourFiberTheorem](Laguerre/FourFiberTheorem.lean), [SquareFiberSupport](Laguerre/SquareFiberSupport.lean) |
| Padé arguments | Exact signed Wronskian, coprimality of the pair, nonvanishing of the resultant for any integral factor, archimedean estimates from the gamma integral, the global lower bound for the logarithm of the integer resultant, and the tangent budget for each original monic rational divisor | [Pade](Laguerre/Pade.lean), [PadeBounds](Laguerre/PadeBounds.lean), [PadeResultant](Laguerre/PadeResultant.lean), [PadeBudget](Laguerre/PadeBudget.lean) |
| Rational factors and prime squares | Multiplicativity of the extreme indices at each Gauss weight, the prime-square obstruction for rational factors, and the resulting count of primes | [Edges](Laguerre/Edges.lean), [PrimeSquare](Laguerre/PrimeSquare.lean) |
| Specializations | Quadratic irreducibility for positive rational parameters, cubic and quartic irreducibility for positive integers, and the full symmetric group in degree three. A joint endpoint-valuation criterion gives additional irreducible specializations in arbitrary degree | [Irreducibility](Laguerre/Irreducibility.lean), [SmallDegree](Laguerre/SmallDegree.lean), [Groups](Laguerre/Groups.lean), [ParameterPrimes](Laguerre/ParameterPrimes.lean) |
| Hermite roots and Laurent interpolation | Imaginary roots, a quantitative separation bound, Cauchy estimates, and the construction of a cyclic intermediate extension from the relevant vanishing relative traces | [Hermite](Laguerre/Hermite.lean), [Interpolation](Laguerre/Interpolation.lean), [Laurent](Laguerre/Laurent.lean) |
| Generic Galois group and finite groups | Full symmetric generic Galois image over K(s) in characteristic zero for every `n≥2`, root-field primitivity, the cyclic normalizer formula, and the discriminant criterion for the actual Galois image | [GenericGalois](Laguerre/GenericGalois.lean), [GenericRootField](Laguerre/GenericRootField.lean), [Effective](Laguerre/Effective.lean), [GaloisSign](Laguerre/GaloisSign.lean) |
| Trimmed exponentials | Unconditional irreducibility under the joint endpoint-valuation hypothesis. The conclusion here concerns irreducibility | [Trimmed](Laguerre/Trimmed.lean) |
| Appell certificate | Finite-field factorizations, nonzero specialized Sylvester resultants, nonvanishing of two universal obstruction polynomials, and eventual separation for each fixed nonexceptional scale | [Applications](Laguerre/Applications.lean), [AppellResultants](Laguerre/AppellResultants.lean), [AppellFibers](Laguerre/AppellFibers.lean) |

## Reading the uniform reductions

The current entry point is [uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity](Laguerre/MainFiniteJets.lean). Its conclusion is `∃ N, UniformFrom N`, where `UniformFrom N` requires irreducibility and alternating containment for every `n≥N` and every positive integral `s`. The exact remaining inputs are:

| Input | What is proved around it | What remains unproved |
| --- | --- | --- |
| `MatveevRationalEstimate` | Prime and eight-term specializations; one-term and no-cancellation cases; exact reduction to at least two nonzero, nonunit, coprime rational bases with cancellation | The uniform rational logarithmic lower bound in the genuinely cancelling case |
| `NondiagonalPrimitiveClassification` | Regular-normal and solvable-normal bounds; literal diagonal support bound and exclusion; actual high fixed-point-ratio elements; all Laguerre subset and Cartesian exclusions | The universal classification consequence for faithful primitive actions with no regular normal subgroup or literal diagonal model, at fixed-point ratio at least `4/5` |
| `SimultaneousRationalLogarithmLowerBound` | Quantitative extraction of the actual independent nearby bases, common denominator, coefficient heights, weighted height product, and complete deduction of `WeightedNearbyPowerEstimate` | The literal rational simultaneous logarithmic-form theorem quoted in Stewart's Lemma 1 |
| `HermiteOddJetSurjectivity` | Actual common-disk branches, common integral Taylor representatives and their coefficient bounds, the explicit rational matrix, bounded integer lifts, analytic jets, and imaginary block height; generic symmetric monodromy and root-field primitivity | Surjectivity of the concrete full odd-jet matrix; the global residue-duality argument connecting rank failure to the proved field obstruction |

The first three inputs are universal logarithmic or group-theoretic statements. The fourth is qualitative surjectivity of an explicit rational matrix depending only on the even degree and actual Hermite branches, for `n=2b` and `b≥2`. It is independent of the specialization parameter and the Galois block. [HermiteJetSurjectivity](Laguerre/HermiteJetSurjectivity.lean) gives its exact quantifiers and constructs all bounded integral jets from it. The original stronger fourth-power interpolation interface remains available.

The constructed common denominator is `q=(n!)^(4n²+2)`. Actual integral representatives have coefficients at most `exp(8n³ log n)`. Surjectivity of `J=A/q` gives integral lifts `AV=qcI`, for one common nonzero integer `c`, with coefficients at most `exp(11n⁶ log n)`. [ImaginaryHeightPower](Laguerre/ImaginaryHeightPower.lean) and [ImaginaryJetInput](Laguerre/ImaginaryJetInput.lean) derive `log s < 1000n⁶ log n`, which lies in the proved `log s≤n⁷` nearby-node window for sufficiently large degree. None of these denominator, coefficient-height, analytic, or integral-lifting estimates is an additional input.

The complete cubic-range arithmetic, root gap, factor and block reductions, all nearby-node arithmetic, regular-normal and diagonal exclusions, subset and Cartesian exclusions, and imaginary analytic construction are supplied internally. Earlier entry points, including [MainUniversal](Laguerre/MainUniversal.lean), remain available. The new Padé-table corollary in [MainFiniteJets](Laguerre/MainFiniteJets.lean) has exactly the same four inputs.

The rational logarithmic-form hypothesis is a stated specialization of Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers. II*, Corollary 2.3, p. 1219 ([primary PDF](https://www.mathnet.ru/links/5646f8921f46364ead641a660a874d86/im314_eng.pdf)). For rational numbers the corollary permits the coefficient `2^(6t+20)`. The source, height normalization, coefficient parameter, and harmless insertion of zero terms are recorded in [MatveevRational](Laguerre/MatveevRational.lean). This theorem has not been proved in Lean in this repository.

The finite-group input is a weakened consequence of Burness and Guralnick, *Fixed point ratios for finite primitive groups and applications*, Corollary 2 and Remark 2, article p. 5 ([published primary PDF](https://research-information.bris.ac.uk/ws/portalfiles/portal/352858685/1_s2.0_S0001870822005953_main.pdf)). Its original threshold is `1/sqrt(p+1)`; the current application only requires the proved specialization at fixed-point ratio at least `4/5`, after regular and literal diagonal models are excluded. The classification theorem itself has not been proved in this repository. A [pinned source and parameter review](verification/LOGARITHMIC_INPUT_REVIEW.md) explains why the inspected external logarithmic-form developments do not yet replace the required uniform Matveev input.

The exported existential conclusion records the uniform arithmetic assertion. Producing a complete computable absolute threshold from proved quantitative inputs, and the final list of exceptional pairs, is also unfinished. The existing fixed-degree search and parameter cap do not furnish that uniform list.

The [review](verification/REVIEW.md) describes the remaining constructions, including the general root-modulus measure, group estimates, Laurent jets, and Runge effectivity. The [independent audit](verification/AUDIT_2026-11-26.md) records the mathematical dependencies and distinguishes the revised manuscript from the public preprint.

## Reproducing the checks

The [verification guide](verification/README.md) explains the build, the axiom audit, the finite certificate, and how to inspect the mathematical hypotheses of a theorem.

The project pins Lean **4.33.1** and mathlib at **0df444a360eaa60ab8c11dca51a86af692955474**. With elan, Bash and Python 3.9 or later installed, run from the repository root

```sh
bash verification/check.sh --fetch-cache
```

The script downloads the mathlib cache for all project, PNT, and Jordan imports, builds all three libraries in dependency order, audits every declaration in those libraries, and recomputes the 28 printed residues in Appendix B. Subsequent local checks can omit `--fetch-cache`. The axiom audit permits only propositional extensionality, classical choice, and quotient soundness. An explicit hypothesis of a conditional theorem is visible in its type and is a separate mathematical obligation.

To inspect a particular statement after building, put the following in a Lean file.

```lean
import Laguerre

#check Laguerre.discr_H
#check Laguerre.centered_partial_trace
#check Laguerre.irreducible_of_parameter_ge_cap
#check Laguerre.four_fiber_prime_support
#check Laguerre.farey_factor_degree
#check Laguerre.large_parameter_irreducible_of_matveev
#check Laguerre.exists_small_parameter_irreducible
#check Laguerre.exists_small_parameter_arithmetic
#check Laguerre.exists_cubic_parameter_irreducible
#check Laguerre.exists_cubic_parameter_arithmetic
#check Laguerre.padeTable_cubic_parameter_arithmetic
#check Laguerre.exists_subexponential_parameter_irreducible
#check Laguerre.exists_primitive_of_log_le_sqrt
#check Laguerre.exists_subexponential_parameter_irreducible_primitive
#check Laguerre.exists_subexponential_parameter_arithmetic_of_classification
#check Laguerre.padeTable_subexponential_irreducible
#check Laguerre.uniform_irreducible_of_matveev
#check Laguerre.exists_cubic_galois_primitive
#check Laguerre.exists_cubic_containsAlternating
#check Laguerre.exists_no_subpower_block
#check Laguerre.exists_no_pair_block
#check Laguerre.exists_many_blocks_height_of_matveev
#check Laguerre.exists_smallSupport_all_parameters
#check Laguerre.exists_prime_order_large_fixedPointRatio
#check Laguerre.exists_no_subset_root_action
#check Laguerre.exists_primitive_containsAlternating_of_classification
#check Laguerre.odd_degree_uniform_of_matveev_and_classification
#check Laguerre.exists_holomorphic_root_modulus
#check Laguerre.exists_complex_root_pair_asymptotics
#check Laguerre.exists_holomorphic_root_modulus_complex_infty
#check Laguerre.exists_holomorphic_root_modulus_complex_infty_remainder
#check Laguerre.positive_root_count_eq_negative_interval
#check Laguerre.exists_root_modulus_through_with_hermite_asymptotics
#check Laguerre.quarter_root_gap_nat
#check Laguerre.exists_root_branch_strictMono_excess
#check Laguerre.strictMonoOn_root_modulus_excess
#check Laguerre.exists_nearbyBlockWitness
#check Laguerre.exists_no_rootBlock_of_weighted_powers
#check Laguerre.uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity
#check Laguerre.padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_jet_surjectivity
#check Laguerre.uniform_from_three_universal_estimates_and_imaginary_bound
#check Laguerre.uniform_from_matveev_classification_and_quadratic_estimates
#check Laguerre.uniform_from_matveev_and_three_group_estimates
#check Laguerre.padeTable_uniform
#check Laguerre.prime_square_obstruction
#check Laguerre.cubic_full_galois_group
#check Laguerre.alternating_from_common_threshold
#print axioms Laguerre.farey_factor_degree
#print Laguerre.MatveevRationalEstimate
#print Laguerre.NondiagonalPrimitiveClassification
#print Laguerre.SimultaneousRationalLogarithmLowerBound
#print Laguerre.HermiteOddJetSurjectivity
#print Laguerre.ResidualAlternatingInputs
#print Laguerre.BurnessGuralnickClassification
#print Laguerre.ResidualQuadraticInputs
#print Laguerre.WeightedNearbyPowerEstimate
#print axioms Laguerre.quarter_root_gap_nat
#print axioms Laguerre.exists_cubic_parameter_arithmetic
#print axioms Laguerre.strictMonoOn_root_modulus_excess
#print axioms Laguerre.uniform_from_three_universal_estimates_and_imaginary_bound
#print axioms Laguerre.uniform_from_matveev_and_three_group_estimates
#print axioms Laguerre.uniform_from_matveev_classification_and_quadratic_estimates
```
