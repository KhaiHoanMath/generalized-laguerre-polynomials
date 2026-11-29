# Detailed proof map

The complete effective arithmetic theorem is [TheoremOneOne](../Laguerre/TheoremOneOne.lean): `theorem_one_one_effective` proves `UniformFrom theoremOneOneCutoff` for a closed computable natural expression. [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) supplies the numerical prime certificate, and [EffectiveTheoremOneOne](../Laguerre/EffectiveTheoremOneOne.lean) combines the specified irreducibility, primitivity, and alternating-group cutoffs. The complete measure theorem is [RootModulusMain](../Laguerre/RootModulusMain.lean). Historical conditional interfaces remain available with their original hypotheses.

Lean 4 companion to the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript source](../paper/Generalized_Laguerre_Revised.tex) · [Public preprint on Hexagon](https://hexagonmath.org/pdf/2611.00087v1) · [Lean entry point](../Laguerre.lean) · [Manuscript review and proof coverage](REVIEW.md) · [Current proof audit](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md) · [Earlier arithmetic and Appell refinements](ARITHMETIC_REFINEMENTS_2026-11-29.md) · [Previous continuation](CONTINUATION_2026-11-28.md) · [Hermite jet proof](HERMITE_JET_PROOF.md)

The revised LaTeX source is the exact author-supplied copy used in this continuation. The theorem numbering below follows that copy.

**General arithmetic status.** The varying-rank scalar and nonsquare multiform logarithm estimates are proved. The scalar coefficient is `2^65 * 50000^4` with logarithmic power 4; the natural simultaneous coefficient at rank 33 has logarithmic exponent 132. The explicit Chebyshev estimate and the complete quantitative group arguments supply `theorem_one_one_effective`, with the actual irreducibility and Galois root-action conclusion for every positive integral parameter. Matveev's sharper numerical coefficient is not required or asserted.

Both conclusions are unconditional for `log s≤sqrt n*log n/5000`, for the sharper exact cutoff `4915200*(log(s+n)/log n)^2≤n`, and for `2n log n≤log s`. The retained window theorem reduced a hypothetical exception to a reducible member between these bounds; the completed scalar argument excludes that possibility beyond a common degree threshold. Earlier fixed-polynomial, fourth-root, near-quadratic, and high-parameter results remain proved specializations.

**Effective cutoff.** The paper's effectively computable absolute threshold is supplied by `theoremOneOneCutoff`, a natural expression assembled from arithmetic, powers, factorials, maxima, and finite recursions. The [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) records its full construction. The reducibility exception search has an exact computable finite-set witness; its enormous enumeration has not been executed. The arithmetic Runge and specialization bridges, computable fixed-degree Galois-exception rows, and the full exact exceptional set remain unfinished parts of Corollary 1.2.

## Small degrees and the unconditional Runge group criterion

| Declaration | Exact proved scope |
| --- | --- |
| `arithmetic_degree_le_four` | Actual rational irreducibility and alternating containment for `1 ≤ n ≤ 4` and every positive integral parameter. |
| `five_le_degree_of_arithmetic_exception` | Any positive integral arithmetic exception has degree at least five. |
| `symmetric_image_degree_two_or_three` | Actual full symmetric Galois image for both degrees and every positive integral parameter. |
| `quartic_galois_image_eq_alternating_iff_pell` | Exact quartic alternating image if and only if `(s+1)^2 = 3*u^2+1` for a natural `u`; the complementary square class gives the full symmetric image. |
| `Effective.jordanPrimeCycle_proved` | The historical Jordan interface is supplied by the proved prime-cycle theorem. |
| `Effective.multiple_orbits_hermite_inertia_proved` | Unconditional finite-group orbit criterion in every degree at least five, under its explicit normalizer and cycle-type hypotheses. Arithmetic inertia, specialization, and Runge bounds remain additional work. |

Sources: [LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) and [EffectiveRungeGroups](../Laguerre/EffectiveRungeGroups.lean).

## The complete arithmetic route

| Stage | Proved modules and content |
| --- | --- |
| Numerical prime input | [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) proves the actual theta error at `exp 2000000`. [EffectivePrimeIntervals](../Laguerre/EffectivePrimeIntervals.lean), [EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean), and [EffectiveSemiprimeWidths](../Laguerre/EffectiveSemiprimeWidths.lean) give specified prime and width cutoffs. |
| Integral directions and auxiliary polynomial | [IntegerKernelProjection](../Laguerre/IntegerKernelProjection.lean), [MultiformSiegel](../Laguerre/MultiformSiegel.lean), [MultiformAuxiliary](../Laguerre/MultiformAuxiliary.lean), and [MultiformAuxiliaryRows](../Laguerre/MultiformAuxiliaryRows.lean): bounded common-kernel directions, exact projection error, primitive integral coefficients, row heights, and the actual vanishing equations. |
| Analytic propagation | [MultiformAnalyticBounds](../Laguerre/MultiformAnalyticBounds.lean), [MultiformArithmeticBounds](../Laguerre/MultiformArithmeticBounds.lean), [MultiformTaylorBounds](../Laguerre/MultiformTaylorBounds.lean), and [MultiformPropagation](../Laguerre/MultiformPropagation.lean): coefficient mass, rational discreteness, projected mixed Taylor bounds, and exact enlarged-grid vanishing. |
| Proper character system | [MultiformZeroEstimate](../Laguerre/MultiformZeroEstimate.lean), [MultiformProperRank](../Laguerre/MultiformProperRank.lean), [MultiformConstruction](../Laguerre/MultiformConstruction.lean), and [MultiformBalancedConstruction](../Laguerre/MultiformBalancedConstruction.lean): the checked generic algebraic zero estimate produces a primitive proper subgroup and a bounded character basis. |
| Rank descent | [MultiformQuotientForms](../Laguerre/MultiformQuotientForms.lean), [MultiformReducedSystem](../Laguerre/MultiformReducedSystem.lean), [MultiformBalancedReduction](../Laguerre/MultiformBalancedReduction.lean), and [MultiformRankReduction](../Laguerre/MultiformRankReduction.lean): exact integer row reconstruction, independent reduced rational bases, quantitative bounds, square base cases, unbalanced-column elimination, and strong induction on rank. |
| Explicit multiform constant | [ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean) proves a computable natural rank recurrence. Its value at 33 covers every eight-form rank used in the application. |
| Actual Laguerre application | [WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) and [EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean) apply the proved eight-form estimate to the actual nearby nodes. [EffectiveImaginaryWindow](../Laguerre/EffectiveImaginaryWindow.lean), [EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean), and [EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean) supply complete natural cutoffs for the structural group arguments. |
| Scalar theorem and arithmetic assembly | [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean), [EffectivePrimeHeights](../Laguerre/EffectivePrimeHeights.lean), and [EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean) prove the scalar and height bounds. [EffectiveSmallParameter](../Laguerre/EffectiveSmallParameter.lean) supplies the complementary specified threshold; [EffectiveIrreducibilityFromTheta](../Laguerre/EffectiveIrreducibilityFromTheta.lean) combines the factor estimates. [TheoremOneOne](../Laguerre/TheoremOneOne.lean) supplies the numerical prime input and exports the full effective result. |

For every `1≤t≤r`, the completed theorem is `∃C>0, RationalMultiformEstimate r t C (4*r)`. Its inputs are positive rational bases with independent logarithms, independent integer form rows, height caps at least 2, and a coefficient bound at least 4. Its conclusion is

$$
\max_i|\Lambda_i|>\exp\!\left(-C\,\Omega^{1/t}(\log(B\Omega))^{4r}\right).
$$

One constant covers all eight-form ranks 9–33 with exponent 132. The sharper historical `SimultaneousRationalLogarithmLowerBound` and `IntegralNonsquareEightLogarithmEstimate` formulas are retained interfaces; their exact constants and logarithmic exponents are not asserted by this weaker, sufficient theorem.

## Main declarations

The current endpoints appear first. The [fixed-rank proof note](FIXED_RANK_LOGARITHM_PROOF.md), [local factor note](HIGH_NODE_FACTOR_PROOF.md), and older continuation records explain intermediate stages; their historical status paragraphs should be read with the current route above.

| New public endpoint | Exact scope |
| --- | --- |
| `theoremOneOneCutoff`, `theorem_one_one_effective`, `theorem_one_one_effective_explicit` | A closed computable cutoff and the complete uniform irreducibility/actual alternating-containment theorem. The existing `theorem_one_one` and `uniform_irreducibility` existential interfaces use this witness. |
| `padeTable_uniform_effective`, `uniform_symmetric_mod_four_effective` | Both normalized Padé polynomials and the full symmetric action in degrees 2 or 3 modulo 4, at the same specified cutoff. Existing existential forms are retained. |
| `effectiveReduciblePairs`, `mem_effectiveReduciblePairs`, `reducible_pairs_finite` | A computable finite set containing exactly every reducible positive integral pair. Its huge search is specified but not executed. The full Galois-exception set still requires fixed-degree Runge theory. |
| `Slab.exponential_prime_logarithm_estimate_proved` | Absolute exponential-rank scalar bound for arbitrary finite prime sets, with logarithmic exponent 4. |
| `Multiform.exists_rational_multiform_estimate` | Unconditional positive-rational simultaneous bound for every `1≤t≤r`, with height factor `Ω^(1/t)` and logarithmic exponent `4r`. |
| `Multiform.exists_weak_integral_eight_logarithm_estimate` | One absolute constant gives the required integral eight-form bound at every rank 9–33, with exponent 132. |
| `exists_containsAlternating_of_irreducible`, `exists_symmetric_of_irreducible` | All positive integral parameters above one degree threshold, under irreducibility only; the full symmetric conclusion applies in degrees 2 or 3 modulo 4. |
| `uniform_from_exponential_prime`, `uniform_from_prime`, `padeTable_uniform_from_prime` | Retained scalar-input assembly lemmas. The proved scalar instance is supplied internally by the explicit-large assembly in `TheoremOneOne`. |
| `exists_square_root_height_arithmetic`, `exists_square_root_parameter_arithmetic` | Both conclusions at the exact normalized square-root cutoff and throughout `log s≤sqrt n*log n/5000`. |
| `exists_arithmetic_of_log_ge_twice_degree`, `exists_arithmetic_counterexample_reducible_window` | Both conclusions for `2n log n≤log s`; the retained necessary window is now excluded by the unrestricted scalar argument. |
| `Appell.eventually_four_fibers_explicit_scale` | One threshold gives actual rational trace separation uniformly for all nonexceptional integer scales `2≤c≤n^(1/3472)`; the full Appell irreducibility theorem still needs its root and arithmetic inputs. |
| `Appell.traceAtScale_coefficient_parameter_degree`, `Appell.obstruction_bivariate_coefficient_degree` | Reciprocity proves the proper-trace bounds `14,62`, hence the actual obstruction bound `1736`, including specialization degree drops. |
| `exists_arithmetic_counterexample_rank_obstructions` | Retained unconditional alternative with growing small-prime support and actual quotient-independent imaginary-block data. The latter branch is now excluded beyond a common threshold. |
| `exists_nearby_large_log_quotient_independent`, `exists_imaginary_two_block_quotient_obstruction` | The actual reference and eight extracted-root logarithms are independent modulo the cofactor/exceptional-prime span; the rank-25 scalar Baker–Wüstholz estimate is supplied internally. |
| `uniform_from_prime_and_integral`, `padeTable_uniform_from_prime_and_integral` | Retained earlier interface with its original scalar and integral simultaneous hypotheses; superseded for the application by the unconditional endpoint above. |
| `exists_reducible_four_fiber_growing_rank`, `exists_reducible_four_fiber_small_prime_rank` | Unconditional: every sufficiently large reducible specialization supplies a small-radical pair with `log n<4096(r+2)log(r+2)`; at most five primes are at least `n`, and the corresponding small-prime bound is also proved. |
| `exists_odd_arithmetic_of_bounded_four_fiber_rank`, `exists_symmetric_three_mod_four_of_bounded_four_fiber_rank` | For each fixed rank bound `R`, one threshold `N(R)` gives both arithmetic conclusions in odd degree, and the full symmetric action in degree three modulo four, whenever every eligible four-fiber pair has rank at most `R`. No logarithmic estimate is assumed. |
| `factor_rational_density_bound`, `factor_degree_gcd_bound` | Unconditional reduced-denominator and actual gcd bounds for every proper monic rational factor, under the explicit large-parameter hypotheses. |
| `no_half_degree_factor_of_height` | Excludes a half-degree factor when `1200(log(s+n)/log n)²≤n`, under the same hypotheses. |
| `WeightedNearbyPowerData.exists_simultaneousData_common_denominator` | Actual selected basis and eight-row integer numerator matrix share one bounded nonzero determinant; the simultaneous transfer costs `K+1`. |
| `exists_nonsquareEight_iff_integral` | Equivalence between existence of the rational- and integral-matrix eight-form estimates; the general conversion is `K↦33K+33` for `K≥0`. |
| `galois_image_eq_top_of_mod_four`, `exists_quarter_parameter_symmetric` | Full symmetric action in degrees two or three modulo four wherever alternating containment holds; unconditional in the fourth-root region. |
| `fixedEightRationalLogarithmEstimate_proved` | Unconditional, coefficient `2^128`, from the audited complete Baker–Wüstholz proof. |
| `uniform_from_prime_and_nonsquare` | Retained earlier two-input interface; the simultaneous input is bypassed by the now-proved weaker multiform estimate. |
| `exists_arithmetic_counterexample_windows` | Retained earlier two-window alternative; the later square-root window and completed scalar argument exclude both branches beyond a common threshold. |
| `exists_near_quadratic_parameter_arithmetic`, `exists_middle_parameter_arithmetic`, `exists_high_parameter_arithmetic` | Unconditional complete arithmetic on the closed middle and unbounded upper ranges. |
| `exists_odd_degree_containsAlternating` | Every irreducible odd-degree specialization beyond one threshold, without a logarithmic premise. |
| `square_eight_integer_logarithm_estimate` | Unconditional square simultaneous estimate with coefficient 100. |
| `factor_high_power_node_occupation_of_degree_gap` | Corrected occupation divisibility with factorial background, under an explicit residue gap. |


For the concise current result table, see the [repository README](../README.md). New growing-exponent, two-packet, and complete measure proofs are summarized in the [current continuation](CONTINUATION_2026-11-28.md).

Declaration names are in namespace `Laguerre`, with additional namespaces shown explicitly. Each linked file gives the exact hypotheses.

| Manuscript result | Public Lean declaration | Status |
| --- | --- | --- |
| Retained lower region: fourth-root height | `exists_quarter_root_height_arithmetic`, `exists_quarter_parameter_arithmetic` | [Both arithmetic conclusions with one threshold, no logarithmic or classification premise](../Laguerre/QuarterRootParameterArithmetic.lean); exact quotient cutoff and `log s≤n^(1/4)*log n/16` |
| Fixed-rank group-height input | `exists_primitive_containsAlternating_of_eight`, `exists_two_block_reduction_of_eight` | [General fixed-eight interface](../Laguerre/FixedLogarithmGalois.lean); its coefficient `2^128` instance is now proved in [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) |
| Theorem 1.1: uniform arithmetic | `uniform_from_matveev_inner_socle_and_simultaneous` | [Retained classification-based reduction](../Laguerre/MainProvedJets.lean); three universal inputs, listed below; the Hermite jet assertion is proved internally |
| Theorem 1.1 in every fixed polynomial range `0<s≤n^A` | `exists_polynomial_parameter_arithmetic` | [Unconditional irreducibility and alternating containment](../Laguerre/PolynomialParameterArithmetic.lean); the threshold depends on the fixed exponent `A`, and is uniform in `s` |
| Theorem 1.1 in the quartic range `0<s≤n⁴` | `exists_quartic_parameter_arithmetic` | [Unconditional instance](../Laguerre/PolynomialParameterArithmetic.lean) of the preceding family |
| Theorem 1.1 in the range `0 < s ≤ n³/(10 log n)` | `exists_cubic_parameter_arithmetic` | [Unconditional irreducibility and alternating containment, with one threshold independent of s](../Laguerre/CubicArithmetic.lean) |
| Irreducibility and primitivity for `log s < n^(1/8)` | `exists_subexponential_parameter_irreducible_primitive` | [Unconditional, with one threshold independent of the positive integral parameter](../Laguerre/SubexponentialArithmetic.lean); alternating containment is also unconditional by [SubexponentialParameterArithmetic](../Laguerre/SubexponentialParameterArithmetic.lean) |
| Theorem 1.1 in the range `0 < s < n^(5/2)` | `exists_small_parameter_arithmetic` | [Unconditional irreducibility and alternating containment, with one threshold independent of s](../Laguerre/SmallParameterArithmetic.lean) |
| Theorem 1.1 in odd degree | `odd_degree_uniform_from_matveev_and_inner_socle` | [Retained classification-based interface](../Laguerre/MainProvedJets.lean) with its original Matveev and inner-socle hypotheses; unconditional odd-degree uniformity follows from `theorem_one_one` |
| Corollary 1.2: effective finite exceptional set | `effectiveReduciblePairs`, `mem_effectiveReduciblePairs` | [Exact computable finite set of all reducible positive integral pairs](../Laguerre/TheoremOneOne.lean); the full Galois-exception set remains unfinished |
| Theorem 1.3: root-modulus representation | `measure_eq_of_bernsteinExcess_eq`, `quadratic_root_modulus_measure_unique` | [General uniqueness](../Laguerre/RootRepresentation.lean), [degree-two existence and consequences](../Laguerre/RootRepQuadraticAnalysis.lean), and general consequences from a supplied measure; arbitrary-degree existence, absolute continuity, normalization, and strict derivative signs are proved in [RootModulusMain](../Laguerre/RootModulusMain.lean) |
| Corollary 1.4: exponential Padé table | `padeTable_uniform_from_prime_and_integral` | [Retained two-input interface](../Laguerre/IntegralLogarithmConsequences.lean); `padeTable_uniform_proved` supplies the unconditional conclusion, and the older classification-based interface remains in [MainProvedJets](../Laguerre/MainProvedJets.lean) |
| Corollary 1.4 in every fixed polynomial region | `padeTable_polynomial_parameter_arithmetic` | [Unconditional for `b+1≤a^A` in the numerator and `a+1≤b^A` in the denominator](../Laguerre/PolynomialParameterArithmetic.lean), with one threshold for each fixed `A` |
| Proposition 3.21: uniform irreducibility | `uniform_irreducible_of_matveev` | [Retained Matveev-input proof](../Laguerre/UniformIrreducibility.lean); the unconditional result is `uniform_irreducibility` in `TheoremOneOne` |
| Small-parameter irreducibility | `exists_small_parameter_irreducible` | [Complete proof](../Laguerre/UniformIrreducibility.lean), using the proved general root gap and shrinking prime intervals |
| Prime intervals used in the Padé argument | `exists_prime_interval_lower` | [Proved from the audited quantitative PNT](../Laguerre/PrimeIntervals.lean) |
| Cubic-range Galois action | `eventually_cubic_has_prime_cycle`, `exists_cubic_galois_primitive` | [Actual long prime cycle; primitivity under irreducibility](../Laguerre/CubicPrimitivity.lean) |
| Cubic-range alternating containment | `exists_cubic_containsAlternating` | [Complete proof conditional only on irreducibility](../Laguerre/CubicAlternating.lean), using the audited prime-cycle Jordan theorem |
| Full subpower block obstruction | `exists_no_subpower_block` | [Every nontrivial block system excluded under irreducibility in the stated range](../Laguerre/BlockSubpowerLarge.lean); both block-count regimes proved |
| Actual inertia and packet support | `RootBlock.size_dvd_nodeWidth` | [Unit-root fixedness, orbit lower bound, and packet-cardinality divisibility constructed](../Laguerre/HeightOnePackets.lean) |
| Cubic progression obstruction | `exists_rough_prime_non_cube` | [Proved for every fixed positive step and smoothness multiplier, uniformly for initial term at least `k^(5/2)`](../Laguerre/ProgressionCubeUniform.lean) |
| Dense square and cube progressions | `exists_rough_prime_non_square_on_dense_set`, `exists_rough_prime_non_cube_on_dense_set` | [Square](../Laguerre/ProgressionSquareUniform.lean) and [cube](../Laguerre/ProgressionCubeUniform.lean) obstructions tolerate an omitted proportion at most `1/1000` |
| Exclusion of blocks of size two | `exists_no_pair_block` | [Complete proof above the cubic range, under irreducibility](../Laguerre/PairBlockExclusion.lean) |
| Many-block parameter bound | `exists_many_blocks_height_of_matveev` | [Proved from `MatveevRationalEstimate`, with coefficient `24000·2^68` and a parameter-independent cutoff](../Laguerre/BlockHeight.lean) |
| Uniform small support | `exists_smallSupport_all_parameters` | [Complete proof for every positive integral parameter under irreducibility](../Laguerre/PrimitivePrimeOrder.lean) |
| Prime-order fixed-point ratio | `exists_prime_order_large_fixedPointRatio` | [An actual prime-order root permutation with ratio strictly greater than `1/√(p+1)`](../Laguerre/PrimitivePrimeOrder.lean); classification remains separate |
| Coprime inertia packet | `two_pretransitive_of_coprime_node` | [An actual proper packet with coprime slope numerator forces double transitivity under primitivity](../Laguerre/CoprimeInertiaPackets.lean); no cyclic inertia generator is assumed |
| Elementary double-transitive support bound | `Primitive.alternatingGroup_le_range_of_two_pretransitive_small_support` | [A nonidentity element moving at most one tenth of the letters forces alternating containment](../Laguerre/PrimitiveDoubleTransitive.lean); the proof uses commutator counts, without classification |
| Finite subset and Cartesian action lemmas | `Primitive.even_homogeneous_subset_period_le_two`, `Primitive.cartesian_fixed_point_factorization`, `Primitive.cartesian_support_ne_three` | [Subset counting and period obstruction](../Laguerre/PrimitiveSubsetCycles.lean), [Cartesian fixed points](../Laguerre/PrimitiveCartesian.lean), and [minimum support](../Laguerre/PrimitiveCartesianSupport.lean) proved |
| Exclusion of Cartesian root actions | `exists_no_cartesian_root_action` | [Actual root action excluded from every nontrivial Cartesian product model above the cubic range](../Laguerre/PrimitiveCartesianExclusion.lean), under irreducibility; no Ford estimate or cyclic inertia generator is assumed |
| Exclusion of proper subset root actions | `exists_no_subset_root_action` | [Every action on ℓ-subsets with `2 ≤ ℓ < m/2` excluded above the cubic range](../Laguerre/PrimitiveSubsetExclusion.lean), under irreducibility; the proof treats arbitrary inertia subgroups |
| Primitive alternating containment | `exists_primitive_containsAlternating_of_classification` | [All family-specific arithmetic proved](../Laguerre/PrimitiveClassificationReduction.lean); the universal finite-group classification remains an explicit input |
| Structural two-block reduction | `exists_two_block_reduction_of_matveev` | [Every remaining block has exactly two translates and `sqrt n < log s`](../Laguerre/TwoBlockReduction.lean), assuming rational Matveev |
| Actual nearby-node construction | `exists_nearbyBlockWitness` | [Nine multiplicatively independent nodes with actual power decompositions and controlled cofactors](../Laguerre/NearbyBlockWitness.lean); no logarithmic-form estimate is assumed |
| Nearby-block exclusion | `exists_no_rootBlock_of_weighted_powers` | [All family arithmetic proved from one universal weighted-powers estimate](../Laguerre/NearbyBlockExclusion.lean) |
| Actual imaginary quadratic traces | `RootBlock.conjugation_smul_eq_compl`, `RootBlock.polynomialTrace_difference_norm_sq` | [Conjugation, actual block-field membership, and integral squared norms proved](../Laguerre/ImaginaryBlockTrace.lean) |
| Quantitative nearby logarithm coordinates | `WeightedNearbyPowerData.exists_simultaneousData` | [Original independent bases, one integer denominator, rational numerator/denominator heights, and the weighted height product constructed](../Laguerre/NearbySimultaneousData.lean) |
| Weighted nearby powers from the literal logarithm theorem | `weightedNearbyPowerEstimate_of_simultaneous_logarithms` | [Complete reduction, including the absolute constant](../Laguerre/NearbyLoxtonReduction.lean); only the simultaneous lower bound is assumed |
| Enlarged nearby-node window | `exists_no_rootBlock_of_simultaneous_logarithms_seventh` | [Actual block exclusion up to `log s ≤ n⁷`](../Laguerre/NearbyLoxtonReduction.lean), assuming only the simultaneous logarithm theorem |
| Regular and diagonal root-action obstructions | `exists_no_regular_normal_root_action`, `exists_no_diagonal_root_action` | [Regular-normal exclusion](../Laguerre/PrimitiveRegularNormalExclusion.lean) and [literal diagonal exclusion](../Laguerre/PrimitiveDiagonalExclusion.lean); no classification or logarithm estimate assumed |
| Restricted primitive alternating containment | `exists_primitive_containsAlternating_of_inner_socle_classification` | [All family-specific premises proved](../Laguerre/PrimitiveClassificationAlmostSimple.lean); classification is required only for a prime-order element inside a nonabelian simple normal socle |
| Primitive socle reduction | `Primitive.primitive_action_socle_alternatives` | [Simple socle at rank one](../Laguerre/PrimitiveAlmostSimple.lean), [literal product and diagonal models at higher rank](../Laguerre/PrimitiveSocleProduct.lean), and [actual small-support elements inside the socle](../Laguerre/PrimitiveSocleInnerWitness.lean) |
| Actual common Hermite disk | `exists_hermite_root_on_explicit_disk` | [Every actual Hermite root has a holomorphic branch on `\|v\| < 1/(n+1)`](../Laguerre/HermiteBranchDisk.lean) |
| Actual integral Hermite Taylor representatives | `exists_bounded_integral_hermite_jet_representatives` | [Common denominator `(n!)^(4n²+2)` and coefficient bound `exp(8n³ log n)` proved](../Laguerre/HermiteJetHeights.lean) |
| Full odd Hermite jet rank | `hermiteOddJetSurjectivity` | [Unconditional surjectivity in every even degree `n≥4`](../Laguerre/HermiteOddJetRank.lean); finite trace duality and an exact symmetric-product contradiction |
| Integral analytic Hermite jets | `coarseIntegralHermiteJetInterpolation` | [Unconditional construction](../Laguerre/HermiteOddJetRank.lean), including the common denominator, cancellation, common disk, and sixth-power coefficient budget |
| Imaginary quadratic block height | `RootBlock.imaginary_block_height_sixth` | [Actual bound `log s < 1000n⁶ log n`](../Laguerre/MainProvedJets.lean), with no interpolation or rank premise; the manuscript's sharper fourth-power budget is not claimed |
| Generic symmetric Galois group | `generic_splittingField_galois_image_eq_top` | [Unconditional over every characteristic-zero field for every `n≥2`](../Laguerre/GenericGalois.lean); actual inertia packets are constructed internally |
| Generic root-field primitivity | `generic_root_adjoin_isAtom` | [No proper intermediate field in the actual generic root extension](../Laguerre/GenericRootField.lean), from the proved generic Galois group |
| Elementary Matveev cases and exact reduction | `matveev_one_term`, `matveev_of_no_cancellation`, `matveevRationalEstimate_iff_coprime_nondegenerate` | [One-term and no-cancellation proofs](../Laguerre/MatveevElementary.lean); [equivalence with the nondegenerate coprime core](../Laguerre/MatveevReduction.lean) |
| All sufficiently large n, uniformly for s ≥ n^(5/2) | `large_parameter_irreducible_of_matveev` | [Retained Matveev-input theorem](../Laguerre/UniformIrreducibility.lean); the unconditional all-parameter theorem now supersedes its premise |
| Lemma 3.20: Farey alternative | `farey_factor_degree` | [Proved for every actual monic rational factor under the lemma's size hypotheses](../Laguerre/FactorPacketEnergy.lean) |
| Lemma 3.15: tangent factor-degree bound | `tangent_factor_degree` | [Proved](../Laguerre/UniformArithmetic.lean) |
| Theorem 3.4: adelic matrix energy | `Adelic.adelic_matrix_energy` | [Proved for the stated general data](../Laguerre/MatrixEnergy.lean) |
| Laguerre matrix energy and factor budget | `Adelic.laguerre_matrix_energy_budget`, `Adelic.factor_energy_budget` | [Family-specific data constructed and estimates proved](../Laguerre/LaguerreEnergy.lean), [factor application](../Laguerre/EnergyProjectors.lean) |
| Exact local root packets and occupations | `Adelic.node_root_packets`, `Adelic.node_factor_occupation_dvd` | [Root counts](../Laguerre/LaguerreRootPackets.lean) and [divisibility for rational factors](../Laguerre/FactorOccupation.lean) proved |
| Proposition 3.6: factor and block projectors | `Energy.chargeMatrix_blockMass`, `Energy.blockProjector_blockMass`, `Energy.blockProjector_prime_support_imbalance` | [Factor projector](../Laguerre/EnergyProjectors.lean) and [block projector, occupation variance, and prime support bounds](../Laguerre/BlockProjectors.lean) proved |
| Energy of an actual Galois block | `RootBlock.energyMatrix_data`, `RootBlock.laguerre_packet_energy_bound` | [Orbit partition, splitting-field transport, matrix properties, and global and finite-prime energy bounds constructed](../Laguerre/RootBlockEnergy.lean) |
| Corollary 3.7 specialized to H | `irreducible_of_normalized_packet_minima` | [Finite numerical irreducibility criterion](../Laguerre/PacketIrreducibility.lean) proved for n ≥ 2 and s ≥ n |
| Theorem 2.5: representing measure | General uniqueness; `quadratic_root_modulus_measure_unique` in degree two | [General existence is proved](../Laguerre/RootModulusMeasure.lean); [degree-two existence](../Laguerre/RootRepQuadratic.lean) and [analytic consequences](../Laguerre/RootRepQuadraticAnalysis.lean) proved |
| Appendix A: global root continuation | `exists_analytic_root_log_on_slitPlane` | [Holomorphic nonvanishing root branches and normalized logarithms](../Laguerre/RootRepGlobal.lean) proved |
| Appendix A: holomorphic modulus | `exists_holomorphic_root_modulus` | [Holomorphic continuation agrees with the actual modulus on the positive axis](../Laguerre/RootModulusContinuation.lean) |
| Appendix A: singular crossings | `exists_singular_root_asymptotics`, `negative_fiber_geometry` | [Analytic ramified germs with the exact crossing constant](../Laguerre/RootRepSingular.lean), and [simple positive residual roots](../Laguerre/NegativeFibers.lean) proved |
| Negative real parameter intervals | `positive_root_count_eq_negative_interval` | [Exactly m positive roots for −m < s < 1−m and m ≤ n](../Laguerre/NegativeIntervalExact.lean), from actual continuation and Descartes |
| Proposition 2.7 and Appendix A: ray separation | `roots_on_nonreal_ray_unique` | [Distinct roots lie on distinct nonreal rays for every real parameter](../Laguerre/RootRaySeparation.lean) |
| Hermite asymptotics underlying Corollary 2.6 | `exists_laguerre_root_hermite_asymptotics` | [Actual Laguerre root branches near infinity and all three asymptotic limits proved](../Laguerre/HermiteBranchAsymptotics.lean) |
| Appendix A: global complex asymptotics | `exists_holomorphic_root_modulus_complex_infty` | [Every Hermite root determines actual global roots and a holomorphic modulus with the exact limit throughout the slit plane](../Laguerre/HermiteGlobalAsymptotics.lean) |
| Appendix A: complex remainder | `exists_holomorphic_root_modulus_complex_infty_remainder` | [The actual global modulus satisfies `Q(s)=s+θ+O(1/s)` throughout the slit plane at infinity](../Laguerre/HermiteRemainder.lean) |
| Coverage by Hermite branches | `exists_root_modulus_through_with_hermite_asymptotics` | [Every root at every positive real parameter belongs to a global branch with the full-slit asymptotics and remainder](../Laguerre/HermiteCoverage.lean) |
| General root gap | `schur_root_gap_of_one_le`, `quarter_root_gap_nat` | [Complete proof for every real parameter at least one, with no degree cutoff or supplied analytic input](../Laguerre/RootGapUniform.lean) |
| Strict increase in Theorem 1.3 | `strictMonoOn_root_modulus_excess` | [Every continuous choice of an actual root has strictly increasing modulus excess, in every degree at least two](../Laguerre/RootModulusStrict.lean); no analytic parametrization or measure is assumed |
| Sharp boundary support endpoint | `upper_modulus_im_eq_zero_on_sharp_tail` | [The actual modulus boundary has zero imaginary part for `t≤1−n`, including the singular endpoint](../Laguerre/RootBoundarySupport.lean); this supplies the endpoint for support in `[0,n−1]`, and the general representing measure is now constructed in [RootModulusMeasure](../Laguerre/RootModulusMeasure.lean) |
| Explicit boundary density | `integrableOn_rootModulusBoundaryDensity`, `actualRootModulus_bernsteinMeasure_eq_candidate`, `actualRootModulus_candidate_spec` | [Endpoint integrability and finiteness](../Laguerre/RootBoundaryDensity.lean); [the full Cayley change of variables identifies the candidate with the constructed measure and proves its transform and exact mass](../Laguerre/RootModulusDensity.lean) |
| Exact branch support and mass bounds | `OrderedRootLogFamily.sharp_root_modulus_theorem` | [Actual ordered branches, exact support `[0,n−1−j]`, strict mass bounds, and the same Hermite root](../Laguerre/RootModulusSharpMain.lean); [near-origin phase labels](../Laguerre/RootOriginLabels.lean) and [exact positive-root count](../Laguerre/RootBoundaryExactCount.lean) proved |

The new Farey proof starts with the polynomial coefficients. Weighted Newton endpoints count the roots of each local radius. The norm of a rational factor's constant coefficient gives the occupation divisibility. A Galois-invariant rank-one matrix then connects these counts to the global energy inequality. The prime-counting and correction-sum bounds needed here are proved by elementary estimates inside Lean; the Farey theorem has no external prime-distribution hypothesis.

For s ≥ n and log n ≥ 10000, and a positive semidefinite, Galois-invariant matrix Q with zero row sums, the proved elementary matrix budget is

$$
\mathcal E(Q)\le\operatorname{tr}(Q)
\left(\frac12\log s+\frac{31}{20}\log n+\log40\right).
$$

This uses the proved correction bound `S(n) ≤ (21/20) log n` and disks of radius `sqrt(s/n)/20`. Its constants differ from the manuscript's sharper prime-sum version. It implies the exact factor bound needed in Lemma 3.17, `E < 3 n x(1-x) log s`, and preserves the Farey constant 4800.

The numerical criterion minimizes the integer square `(nk-dN)²` over the finite admissible occupations `max(0,d-j) ≤ k ≤ min(d,n-j)` with `N=n-j` and `N ∣ e k`. It proves irreducibility if every candidate degree is excluded by an empty occupation set or by the explicit energy comparison. The purely local theorem `irreducible_of_packet_occupations` applies for every positive s. These criteria provide further routes for verified finite specializations.

## Retained development of the arithmetic and group arguments

This section records how the earlier interfaces were constructed. When a paragraph describes a classification or sharp logarithmic premise, it describes that retained route; the current multiform and Galois route above removes those premises from the application.

The small-parameter proof uses the now-proved root gap

$$
\frac n4<|z|-s+1\qquad(H_{n,s}(z)=0),
\qquad 0<s<n^{5/2}.
$$

[PrimeSupportSharp](../Laguerre/PrimeSupportSharp.lean) proves the coefficient-one prime-support estimate and a bound for the number of distinct prime factors. These combine with the Padé budget to force a proper factor degree above `n/(400000 log n)`. The quantitative PNT gives more than `4d/(5 log n)` primes in `(n-d,n]`; the prime-square obstruction gives at most `8d/sqrt(n)+6` in the small-parameter range. The bounds contradict each other for all sufficiently large n. The complete argument is [SmallParameter](../Laguerre/SmallParameter.lean).

The unconditional range is sharpened in [CubicArithmetic](../Laguerre/CubicArithmetic.lean). If a proper factor has degree `d≤n/2`, the exact prime-square count now gives

$$
\pi(n)-\pi(n-d)\le \frac{6sd}{n^3}+6.
$$

For `s≤n³/(10 log n)`, this is at most `3d/(5 log n)+6`, while the proved prime interval theorem gives a strict lower bound `4d/(5 log n)`. The same Padé degree bound eventually gives `d>40 log n`, absorbing the rounding allowance. Thus irreducibility is unconditional throughout the full cubic range. Combining it with the proved long-cycle alternating-containment theorem gives `exists_cubic_parameter_arithmetic`. The Padé numerator and denominator inherit this stronger range with their exact degree and parameter substitutions.

[SubexponentialArithmetic](../Laguerre/SubexponentialArithmetic.lean) exports a further direct consequence of the completed estimates. The tangent and Farey argument proves irreducibility whenever `log s < n^(1/8)`, after the small-parameter theorem is supplied internally. No logarithmic-form estimate is needed when this height inequality is the stated parameter range. The complete subpower obstruction also proves that every sufficiently large irreducible specialization with `log s ≤ sqrt n` is primitive. Combining the two gives unconditional irreducibility and primitivity for `s < exp(n^(1/8))`. The separate alternating-containment corollary takes only `BurnessGuralnickClassification`. The normalized Padé numerator and denominator inherit the unconditional irreducibility range with their respective parameter substitutions.

[PolynomialParameterArithmetic](../Laguerre/PolynomialParameterArithmetic.lean) now obtains alternating containment throughout **every fixed polynomial range**, using a different group argument. Fix an exponent `A` and put `a=A+2`. The rough-prime cubic progression theorem produces a node with a prime `p>n`, valuation `e` not divisible by three, and packet width `m≡3 mod 6a!`. The parameter bound gives `0<e<a`, hence `e|a!` and `gcd(m,e)=1`. Exact inertia orbit divisibility then forces the whole packet to be transitive. Jordan's proved fixing-subgroup criterion gives double transitivity. An elementary commutator-counting argument proves `n≤6m₀` when the minimum nonzero support `m₀` is at least four; the cases of support two and three use the proved swap and three-cycle theorems. The actual small-support witness therefore forces alternating containment. The [proof note](POLYNOMIAL_PARAMETER_PROOF.md) records all quantifiers and the [source provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md). This proof uses no Matveev estimate, simultaneous logarithm theorem, or primitive-group classification.

The PNT proof is an attributed, pinned dependency from **PrimeNumberTheoremAnd**, through its Lean 4.33 Goldbach port. The fourteen required source modules are included with their Apache 2.0 license; documentation metadata was removed without changing the mathematical proofs. [Provenance and exact source revision](../PrimeNumberTheoremAnd/PROVENANCE.md). The verification script audits every declaration in this dependency as well as the Laguerre declarations.

The cubic prime selection, its actual Newton slope, divisibility of the splitting-field Galois order, and the resulting long prime cycle are proved in [CubicPrimes](../Laguerre/CubicPrimes.lean), [CubicNewton](../Laguerre/CubicNewton.lean), and [CubicPrimitivity](../Laguerre/CubicPrimitivity.lean). [CubicAlternating](../Laguerre/CubicAlternating.lean) applies the general prime-cycle Jordan theorem and proves alternating containment in this range conditional only on irreducibility. The two-module Jordan proof by Yawara Ishida is included from a pinned CFSG source revision with its Apache 2.0 license; it imports only Mathlib and is independently covered by the axiom audit. [Jordan provenance](../PrimeCycleJordan/PROVENANCE.md).

The full subpower obstruction is now proved. Write `a` for the number of blocks and `b` for their size. If `a ≤ n^(101/200)`, [BlockPacketOccupation](../Laguerre/BlockPacketOccupation.lean) obtains occupation divisibility from the degree of the actual block product, and [BlockSubpower](../Laguerre/BlockSubpower.lean) gives an energy contradiction. If `a > n^(101/200)`, the block size is smaller than the selected width prime. The actual inertia group fixes every unit-reduction root, while the Newton slope forces each nonunit inertia orbit to have at least that prime's size. A block cannot mix the two packets, so `b` must divide the node width. Prime-width selection and factorial deletion produce a width violating this divisibility. [BlockSubpowerLarge](../Laguerre/BlockSubpowerLarge.lean) assembles both cases. The argument constructs the inertia action and its fixed field; it does not require a cyclic inertia generator as an input.

The pair-block argument is now complete. [PairBlockLocal](../Laguerre/PairBlockLocal.lean) proves that odd widths divisible by three force every large-prime node valuation to be divisible by three. [ProgressionCubeUniform](../Laguerre/ProgressionCubeUniform.lean) proves that, for fixed positive integers `d,C`, every sufficiently long primitive progression `A+d*j`, `0≤j<k`, with `A≥k^(5/2)` has a prime `p>C*k` whose valuation in one term is not divisible by three. The cubic determinant estimate, maximal-valuation deletion, cofactor counting, and logarithmic mass argument are proved inside Lean. Normalization by the gcd of the initial term and the step then gives [PairBlockExclusion](../Laguerre/PairBlockExclusion.lean). The square case is also proved in [ProgressionSquareUniform](../Laguerre/ProgressionSquareUniform.lean), and both versions tolerate up to `k/1000` omitted indices. The full arbitrary-exponent theorem with the manuscript's optimized density constants is not claimed.

[BlockHeight](../Laguerre/BlockHeight.lean) completes the many-block height argument. Actual inertia forces divisibility of node valuations by a prime `P∈(n/3,n/2]`. A maximal-valuation allocation and a two-budget selection choose the two widths `P,2P` with at most six assigned small primes and a combined cofactor logarithm at most `1000(log n)²`. Their exact power decompositions give a nonzero rational logarithmic form with at most eight terms. The explicit Matveev input yields

$$
\log s\le (24000\cdot2^{68})(\log n)^9
$$

whenever both the block size and the number of blocks are at least three, above a common degree cutoff. The witness, prime selection, logarithmic identity, and absorption of `log s/n` are all constructed in the proof.

[PrimitiveSmallSupportLocal](../Laguerre/PrimitiveSmallSupportLocal.lean) constructs a nonidentity actual inertia element supported on at most the node width. The cubic progression obstruction applied to short progressions of triple widths gives arbitrarily small relative support above the cubic range. Three-cycles from cubic alternating containment handle the complementary range. [PrimitivePrimeOrder](../Laguerre/PrimitivePrimeOrder.lean) therefore proves, for each positive integer `c`, a uniform cutoff after which there is a nonidentity Galois element with `c·support≤n`. A suitable power has prime order and no larger support. For `c=3`, its fixed-point ratio is at least `2/3>1/√(p+1)`. The classification theorem itself remains an input; its exceptional action models are now excluded by proofs.

The Cartesian exceptional actions are excluded above the cubic range. [PrimitiveInertiaFixed](../Laguerre/PrimitiveInertiaFixed.lean) proves that the common fixed set of an actual inertia subgroup has exactly the complementary node label as its cardinality. [PrimitiveCartesianCounts](../Laguerre/PrimitiveCartesianCounts.lean) counts the possible common fixed-set sizes: at proportion at least `(q−1)/q`, there are at most `4n/q²` proper candidate counts. Dense cubic progressions produce a node outside that set. [PrimitiveCartesianExclusion](../Laguerre/PrimitiveCartesianExclusion.lean) assembles the contradiction for an equivariant Cartesian model of the actual roots.

The proper subset actions are also excluded. [PrimitiveSubsetCommonSupport](../Laguerre/PrimitiveSubsetCommonSupport.lean) combines directed-boundary counting with averaging over the subgroup to prove `q·T ≤ 4m`, for `q≥1` and `1≤ℓ≤m/2`, where `T` is the union of the base supports, whenever the common fixed ℓ-subsets have proportion at least `(q−1)/q`. [PrimitiveSubsetFibers](../Laguerre/PrimitiveSubsetFibers.lean) and [PrimitiveSubsetOrbitCounts](../Laguerre/PrimitiveSubsetOrbitCounts.lean) encode each common fixed count by the histogram of nontrivial orbit sizes. A stars-and-bars bound and an integer binomial comparison give at most `64·binomial(m,ℓ)/q²` possible outputs, for `q=1000000` and sufficiently large `m`. [PrimitiveFixedCountGeneral](../Laguerre/PrimitiveFixedCountGeneral.lean) supplies an actual inertia subgroup whose fixed count avoids that set. [PrimitiveSubsetExclusion](../Laguerre/PrimitiveSubsetExclusion.lean) handles all `2 ≤ ℓ < m/2`, including the finitely bounded small-base case.

[PrimitiveClassificationAlmostSimple](../Laguerre/PrimitiveClassificationAlmostSimple.lean) reduces primitive alternating containment to the classification of prime-order elements inside a nonabelian simple socle. The regular, diagonal, and Cartesian alternatives are excluded by proved group and family arguments. A commutator construction places an actual small-support element inside the socle and a prime-order power preserves its support bound. [TwoBlockReduction](../Laguerre/TwoBlockReduction.lean) isolates the remaining imprimitive case: exactly two blocks, with `sqrt n < log s`. Odd degree rules it out. [ImaginaryBlockTrace](../Laguerre/ImaginaryBlockTrace.lean) supplies the actual conjugation and algebraic-integer norm steps. [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) now proves the full odd-jet surjectivity and constructs the required bounded integral jets without an interpolation premise.

The new rank proof is entirely algebraic once the actual formal Hermite branches are supplied. Finite Euler trace identities turn a nonzero matrix annihilator into a nonzero centered polynomial `W` of weighted degree at most `n−2`. Reflection forces each opposite-pair numerator to vanish to order `D+3`, where `D=2n²`. The product over all ordered distinct root pairs is a polynomial in the original parameter. Its nonvanishing follows from the proved generic doubly transitive Galois action and `n≥3`. Under `S=v⁻²`, its exact clearing order is `(2n−3)n(n−1)`, whereas the `n` designated opposite pairs force order at least `n(D+3)`. The surplus is `5n²`, contradicting the Laurent support of a nonzero polynomial in `v⁻²`. The [proof note](HERMITE_JET_PROOF.md) records the finite indices, coefficient identities, and all quantifiers.

[NearbyBlockWitness](../Laguerre/NearbyBlockWitness.lean) now constructs the arithmetic data for the final two-block obstruction. The widths are primes in `(n/2,n]`; actual inertia forces divisibility of all large-prime node valuations by the corresponding width. Maximal-valuation allocation and two-budget deletion retain more than `5^8` nodes with at most two assigned small primes and cofactor logarithm at most `1000(log n)²`. The proved independence lemma selects nine multiplicatively independent nodes. [NearbyBlockExclusion](../Laguerre/NearbyBlockExclusion.lean) supplies the retained numerical contradiction from the sharper universal rank-eight weighted-powers estimate. Its quantification is purely arithmetic, with no polynomial or block in its data type; that universal estimate itself remains unproved. [NearbyLogForms](../Laguerre/NearbyLogForms.lean) proves the rational independence of the eight log ratios, preservation of row independence in any representation by logarithmic bases, the exact power-factorization expansion, and `0<|Λᵢ|≤n/s`. The quantitative coordinate and height bounds are now proved in [NearbySimultaneousData](../Laguerre/NearbySimultaneousData.lean), and [NearbyLoxtonReduction](../Laguerre/NearbyLoxtonReduction.lean) proves the weighted-powers estimate from the literal simultaneous lower bound. That sharper lower bound is the sole input of the retained `NearbyLoxtonReduction` route. The current route instead applies the proved exponent 132 estimate through `WeakIntegralLogarithms`, which supplies the needed block exclusion without this historical premise.

[HermitePositiveNodes](../Laguerre/HermitePositiveNodes.lean) constructs the ordered positive imaginary Hermite nodes. [HermitePositiveBranches](../Laguerre/HermitePositiveBranches.lean) constructs their simultaneous analytic germs and the exact polynomial odd parts used by the block argument. These results, together with actual block-field integrality, supply the algebraic and qualitative analytic data. The continuation proves a numerical common disk, root and Taylor bounds, pole cancellation from finite odd-jet equations, and the full analytic height deduction in [ImaginaryPolynomialJets](../Laguerre/ImaginaryPolynomialJets.lean). The proved odd-jet rank and integral lifting now construct the bounded integral coefficient arrays satisfying those equations.

The analytic continuation starts from the actual polynomial family. Properness and local inverses give its root covering; simply connected lifting gives global branches and logarithms. At `s=-m`, the substitution `s=ρ^(n-m)-m`, `X=ρw` gives a polynomial family with exactly `n-m` simple limiting roots satisfying

$$
w^{n-m}=-c_m,
\qquad c_m=\frac{m!(n-m-1)!(n-m)!}{n!}>0.
$$

Its implicit root germs prove the complex asymptotics `X/ρ → w`. [RootRepRealContinuation](../Laguerre/RootRepRealContinuation.lean) proves preservation of reality and sign on connected real regular parameter sets. [NegativeIntervalExact](../Laguerre/NegativeIntervalExact.lean) continues the simple positive residual roots from each singular fiber through its adjacent regular strip and proves exactly `m` positive roots for `−m<s<1−m`, `m≤n`. [RootRaySeparation](../Laguerre/RootRaySeparation.lean) proves the radial Wronskian identity and rules out two distinct roots on a nonreal ray for every real parameter. The actual local crossing signs and global nonnegative modulus boundary values are now proved in [RootCrossingAssembly](../Laguerre/RootCrossingAssembly.lean) and [RootGapUniform](../Laguerre/RootGapUniform.lean). The general representing-measure construction is completed in [RootModulusMain](../Laguerre/RootModulusMain.lean).

For finite positive measures on a compact nonnegative interval, [BernsteinAnalysis](../Laguerre/BernsteinAnalysis.lean) proves smoothness, the derivative formulas, and convergence to the total mass. Positive mass away from zero gives all strict derivative signs, strict increase, and strict concavity. For the actual degree-two measure, [RootRepQuadraticAnalysis](../Laguerre/RootRepQuadraticAnalysis.lean) proves that mass is 1/2 and discharges this positivity condition.

[HermiteScaling](../Laguerre/HermiteScaling.lean) identifies the regular scaled family with the original Laguerre polynomial. [HermiteScalingDerivative](../Laguerre/HermiteScalingDerivative.lean) proves its first parameter derivative is one third of the third Hermite derivative. The analytic implicit function theorem then constructs, at every Hermite root z, an actual Laguerre root for all sufficiently large real s with modulus excess tending to `(n−1)/3 + (Im z)²/6`. [BernsteinAsymptotics](../Laguerre/BernsteinAsymptotics.lean) identifies this limit with the mass whenever the same branch has a representing measure. Global branch ordering and construction of the general representing measure are proved; see [RootModulusMain](../Laguerre/RootModulusMain.lean).

[HermiteModulusAsymptotics](../Laguerre/HermiteModulusAsymptotics.lean) proves the simultaneous reflection identity and constructs an even holomorphic normalized square-root germ. With `s=v⁻²`, it gives actual paired Laguerre roots and the complex limit `q(v)/v²−v⁻² → (n−1)/3+(Im z)²/6` as `v→0`. [HermiteModulusReal](../Laguerre/HermiteModulusReal.lean) proves that the paired roots are conjugate for real scaling parameters and that `q(v)/v²` equals their actual modulus. [HermiteGlobalAsymptotics](../Laguerre/HermiteGlobalAsymptotics.lean) now proves the global matching identities on a right half-disc. The principal inverse square root then transfers the limit to `Q(s)−s` along every complex approach to infinity in the slit plane, including approaches arbitrarily close to the slit. The theorem constructs the global branches and assumes no matching condition. [HermiteRemainder](../Laguerre/HermiteRemainder.lean) upgrades this to `Q(s)=s+θ+O(1/s)`, where `θ=(n−1)/3+(Im z)²/6`, by the fourth-order Taylor expansion of the even analytic germ. The remainder theorem constructs the actual global branches and assumes no matching condition.

[HermiteCoverage](../Laguerre/HermiteCoverage.lean) proves that these branches cover every root at every positive parameter. The upper boundary extensions and their continuity are also proved. The shorter maximum-principle route is complete: the actual crossing phases give nonnegative boundary values, the maximum principle gives a nonnegative imaginary part in the upper half-plane, and the vertical derivative gives monotonicity of the modulus excess on the positive axis. The Schur-parameter estimate then gives the general root gap in [RootGapUniform](../Laguerre/RootGapUniform.lean). No representing measure, boundary sign, or matching condition is supplied as a hypothesis to that theorem.

A second complete route, [RootBoundaryFullSign](../Laguerre/RootBoundaryFullSign.lean), proves the sign for `n≥2` through an ordered family of actual boundary logarithms and then deduces the same root gap. The local crossing route covers every degree, with vacuous or elementary small-degree endpoints. The two routes are proved independently of the general representing-measure construction.

[RootModulusStrict](../Laguerre/RootModulusStrict.lean) strengthens monotonicity to strict increase for every actual branch in degree at least two. The positive-axis excess is real analytic. Equality at two parameters would make it constant on their interval, and analytic uniqueness would make it constant on the whole positive axis. Its limit at zero is zero, while its Hermite limit is positive. This contradiction proves strict increase without assuming any measure. The general measure construction now supplies the complete Bernstein representation and all higher derivative signs in [RootModulusMain](../Laguerre/RootModulusMain.lean).

## Selected unconditional results

The table gives representative results from the project. Each linked file contains the exact statement and its namespace.

| Paper or topic | What Lean proves | Source |
| --- | --- | --- |
| Normalization, differential equation, and Schur's discriminant | Exact coefficients, monicity, Appell derivative, recurrence, differential equation, and the resultant and discriminant formulas in every positive degree | [Basic](../Laguerre/Basic.lean), [Discriminant](../Laguerre/Discriminant.lean) |
| Section 2, root geometry | Gamma integral for positive real parameters, real-root counts, strict annulus, and the strict bound for every proper partial centered trace (`centered_partial_trace`), and the root-modulus gap at s=1 | [RealRoots](../Laguerre/RealRoots.lean), [Annulus](../Laguerre/Annulus.lean), [Traces](../Laguerre/Traces.lean), [RootGap](../Laguerre/RootGap.lean) |
| Degenerate fibers | The congruence of Lemma 2.3 for arbitrary submultisets with integral sum. Proposition 2.4 implies irreducibility for all integral s ≥ ⌊n²/4⌋ⁿ, n ≥ 2. Integral subset-trace polynomials over general coefficient rings, compatibility with reduction, and the radical divisibility of Proposition 2.11 | [TwoCluster](../Laguerre/TwoCluster.lean), [ParameterCap](../Laguerre/ParameterCap.lean), [IntegralTraces](../Laguerre/IntegralTraces.lean), [Specialization](../Laguerre/Specialization.lean) |
| Four-fiber estimate (Theorem 2.15) | Every reducible rational specialization with coprime positive numerator a and denominator b has two distinct labels i,j in {0,1,2,3} with rad((a+ib)(a+jb)) < b³n⁶ | [FourFiberTheorem](../Laguerre/FourFiberTheorem.lean), [SquareFiberSupport](../Laguerre/SquareFiberSupport.lean) |
| Padé arguments | Exact signed Wronskian, coprimality of the pair, nonvanishing of the resultant for any integral factor, archimedean estimates from the gamma integral, the global lower bound for the logarithm of the integer resultant, and the tangent budget for each original monic rational divisor | [Pade](../Laguerre/Pade.lean), [PadeBounds](../Laguerre/PadeBounds.lean), [PadeResultant](../Laguerre/PadeResultant.lean), [PadeBudget](../Laguerre/PadeBudget.lean) |
| Rational factors and prime squares | Multiplicativity of the extreme indices at each Gauss weight, the prime-square obstruction for rational factors, and the resulting count of primes | [Edges](../Laguerre/Edges.lean), [PrimeSquare](../Laguerre/PrimeSquare.lean) |
| Specializations | Quadratic irreducibility for positive rational parameters, cubic and quartic irreducibility for positive integers, and the full symmetric group in degree three. A joint endpoint-valuation criterion gives additional irreducible specializations in arbitrary degree | [Irreducibility](../Laguerre/Irreducibility.lean), [SmallDegree](../Laguerre/SmallDegree.lean), [Groups](../Laguerre/Groups.lean), [ParameterPrimes](../Laguerre/ParameterPrimes.lean) |
| Hermite roots and Laurent interpolation | Imaginary roots, a quantitative separation bound, Cauchy estimates, and the construction of a cyclic intermediate extension from the relevant vanishing relative traces | [Hermite](../Laguerre/Hermite.lean), [Interpolation](../Laguerre/Interpolation.lean), [Laurent](../Laguerre/Laurent.lean) |
| Generic Galois group and finite groups | Full symmetric generic Galois image over K(s) in characteristic zero for every `n≥2`, root-field primitivity, the cyclic normalizer formula, and the discriminant criterion for the actual Galois image | [GenericGalois](../Laguerre/GenericGalois.lean), [GenericRootField](../Laguerre/GenericRootField.lean), [Effective](../Laguerre/Effective.lean), [GaloisSign](../Laguerre/GaloisSign.lean) |
| Trimmed exponentials | Irreducibility under the exact joint endpoint-valuation hypothesis; exact reduction and coefficient valuations; weighted Gauss endpoints and factor-degree restrictions; separability, exact discriminant valuation `e*(N-1)`, actual prime-width inertia cycles, and alternating/symmetric criteria under explicit node hypotheses. General composite-width cyclic inertia and the full uniform parameter-window application remain unfinished. | [Trimmed](../Laguerre/Trimmed.lean), [TrimmedNodes](../Laguerre/TrimmedNodes.lean), [TrimmedNewton](../Laguerre/TrimmedNewton.lean), [TrimmedSeparable](../Laguerre/TrimmedSeparable.lean), [TrimmedInertia](../Laguerre/TrimmedInertia.lean), [TrimmedDiscriminant](../Laguerre/TrimmedDiscriminant.lean) |
| Appell certificate and growing-scale separation | Finite-field factorizations, nonzero specialized Sylvester resultants, nonvanishing of two universal obstruction polynomials, and uniform separation for every nonexceptional scale `2≤c≤n^(1/3472)` | [Applications](../Laguerre/Applications.lean), [AppellResultants](../Laguerre/AppellResultants.lean), [AppellFibers](../Laguerre/AppellFibers.lean), [AppellUniformScales](../Laguerre/AppellUniformScales.lean) |
| Appell parameter degrees | Residual coefficient bound `2m−k`, reciprocal proper-trace weights `14,62`, and the Sylvester bound give the actual obstruction degree `1736`; variable swapping gives the uniform coefficient bound needed by Cauchy. | [AppellParameterDegrees](../Laguerre/AppellParameterDegrees.lean), [AppellReciprocity](../Laguerre/AppellReciprocity.lean), [AppellBivariateDegrees](../Laguerre/AppellBivariateDegrees.lean) |

## Reading the retained classification-based reduction

The current endpoint is the unconditional effective theorem `theorem_one_one_effective` in [TheoremOneOne](../Laguerre/TheoremOneOne.lean); `theorem_one_one` is its retained existential consequence. The scalar-input assembly lemmas remain in [ExponentialPrimeConsequences](../Laguerre/ExponentialPrimeConsequences.lean) and [MultiformGaloisConsequences](../Laguerre/MultiformGaloisConsequences.lean). The following section records the earlier classification-based interface and its original, stronger inputs. None of its classification or sharp simultaneous premises is needed by the current all-parameter Galois theorem.

The retained classification-based entry point is [uniform_from_matveev_inner_socle_and_simultaneous](../Laguerre/MainProvedJets.lean). Its conclusion is `∃ N, UniformFrom N`, where `UniformFrom N` requires irreducibility and alternating containment for every `n≥N` and every positive integral `s`. The explicit inputs of that retained interface are:

| Input | What is proved around it | What remains unproved |
| --- | --- | --- |
| `MatveevRationalEstimate` | Prime and eight-term specializations; one-term and no-cancellation cases; exact reduction to at least two nonzero, nonunit, coprime rational bases with cancellation | The uniform rational logarithmic lower bound in the genuinely cancelling case |
| `InnerSoclePrimitiveClassification` | The regular, diagonal, Cartesian, and simple-socle structural alternatives; actual high fixed-point-ratio prime-order elements inside the simple socle; all Laguerre subset and Cartesian exclusions | The universal classification consequence for a faithful primitive action with a nonabelian simple normal subgroup of trivial centralizer, for a prime-order element in that subgroup with fixed-point ratio at least `4/5` |
| `SimultaneousRationalLogarithmLowerBound` | Quantitative extraction of the actual independent nearby bases, common denominator, coefficient heights, weighted height product, and complete deduction of `WeightedNearbyPowerEstimate` | The literal rational simultaneous logarithmic-form theorem quoted in Stewart's Lemma 1 |

All three inputs are universal logarithmic or group-theoretic statements. The former fourth input, `HermiteOddJetSurjectivity`, is now a theorem in [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean), for every `n=2b` with `b≥2` and every actual family in its original quantifiers. The proof uses no specialized primitive classification or logarithmic lower bound. The original stronger fourth-power interpolation interface remains available, but that sharper numerical budget is not asserted by the new proof.

The constructed common denominator is `q=(n!)^(4n²+2)`. Actual integral representatives have coefficients at most `exp(8n³ log n)`. Surjectivity of `J=A/q` gives integral lifts `AV=qcI`, for one common nonzero integer `c`, with coefficients at most `exp(11n⁶ log n)`. [ImaginaryHeightPower](../Laguerre/ImaginaryHeightPower.lean) and [ImaginaryJetInput](../Laguerre/ImaginaryJetInput.lean) derive `log s < 1000n⁶ log n`, which lies in the proved `log s≤n⁷` nearby-node window for sufficiently large degree. None of these denominator, coefficient-height, analytic, or integral-lifting estimates is an additional input.

The complete cubic-range arithmetic, root gap, factor and block reductions, all nearby-node arithmetic, socle reduction and exceptional-action exclusions, and imaginary analytic construction are supplied internally. Earlier entry points, including [MainFiniteJets](../Laguerre/MainFiniteJets.lean), remain available for compatibility. The retained Padé-table corollary in [MainProvedJets](../Laguerre/MainProvedJets.lean) has exactly the same three inputs.

The rational logarithmic-form hypothesis is a stated specialization of Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers. II*, Corollary 2.3, p. 1219 ([primary publication and PDF](https://www.mathnet.ru/eng/im314)). For rational numbers the corollary permits the coefficient `2^(6t+20)`. The source, height normalization, coefficient parameter, and harmless insertion of zero terms are recorded in [MatveevRational](../Laguerre/MatveevRational.lean). This theorem has not been proved in Lean in this repository.

The finite-group input is a weakened consequence of Burness and Guralnick, *Fixed point ratios for finite primitive groups and applications*, Corollary 2 and Remark 2, article p. 5 ([published primary PDF](https://research-information.bris.ac.uk/ws/portalfiles/portal/352858685/1_s2.0_S0001870822005953_main.pdf)). Its original threshold is `1/sqrt(p+1)`; the current application only needs fixed-point ratio at least `4/5` for an element inside the nonabelian simple socle. The structural passage to that action and the actual socle element are proved. The residual classification theorem itself has not been proved in this repository. The adapted socle-coordinate arguments have [pinned provenance and licenses](../third_party/SocleProduct_PROVENANCE.md). A [pinned source and parameter review](LOGARITHMIC_INPUT_REVIEW.md) explains the limitations of the inspected external logarithmic-form endpoints. The new scalar torus construction supplies the weaker bound sufficient for the current unconditional theorem.

The current effective endpoint proves `UniformFrom theoremOneOneCutoff` for a specified computable natural expression. The existential theorem is an immediate consequence. The fixed-degree search and exact parameter cap then supply the computable reducibility list. This completes the quantitative clause of Theorem 1.1; the separate Runge step needed for irreducible Galois exceptions remains unfinished.

The [review](REVIEW.md) describes the remaining Runge and application work. Classification and sharper historical simultaneous inputs belong only to retained routes. The [earlier independent audit](AUDIT_2026-11-26.md) preserves the original proof-boundary analysis and distinguishes the revised manuscript from the public preprint.

## Reproducing the checks

The [verification guide](README.md) explains the build, the axiom audit, the finite certificate, and how to inspect the mathematical hypotheses of a theorem.

The project pins Lean **4.33.1** and mathlib at **0df444a360eaa60ab8c11dca51a86af692955474**. With elan, Bash and Python 3.9 or later installed, run from the repository root

```sh
bash verification/check.sh --fetch-cache
```

The script downloads the pinned Mathlib cache for all five local proof-library roots, verifies complete source/audit coverage, validates all their modules and both entry points through ordinary Lake source/dependency traces, rebuilds stale modules sequentially, checks the public contracts, audits every imported local declaration, and recomputes all 28 printed residues and both auxiliary resultants in Appendix B. Subsequent checks can omit `--fetch-cache`. The allowed axioms are propositional extensionality, classical choice, and quotient soundness; mathematical hypotheses of historical conditional interfaces remain visible in their types.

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
#check Laguerre.root_nonnegative_of_parameter_le_one_sub_degree
#check Laguerre.upper_modulus_im_eq_zero_on_sharp_tail
#check Laguerre.exists_origin_root_holder_bound
#check Laguerre.integrableOn_rootModulusBoundaryDensity
#check Laguerre.rootBoundaryCandidateMeasure_isFinite
#check Laguerre.rootBoundaryCandidateMeasure_noAtoms
#check Laguerre.exists_nearbyBlockWitness
#check Laguerre.exists_no_rootBlock_of_weighted_powers
#check Laguerre.uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity
#check Laguerre.padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_jet_surjectivity
#check Laguerre.uniform_from_matveev_inner_socle_and_simultaneous
#check Laguerre.padeTable_uniform_from_matveev_inner_socle_and_simultaneous
#check Laguerre.odd_degree_uniform_from_matveev_and_inner_socle
#check Laguerre.hermiteOddJetSurjectivity
#check Laguerre.coarseIntegralHermiteJetInterpolation
#check Laguerre.RootBlock.imaginary_block_height_sixth
#check Laguerre.JetDuality.dualNumerator_no_paired_high_cancellation
#check Laguerre.Primitive.primitive_action_socle_alternatives
#check Laguerre.exists_primitive_containsAlternating_of_inner_socle_classification
#check Laguerre.exists_polynomial_parameter_arithmetic
#check Laguerre.exists_quartic_parameter_arithmetic
#check Laguerre.padeTable_polynomial_parameter_arithmetic
#check Laguerre.two_pretransitive_of_coprime_node
#check Laguerre.Primitive.card_le_six_mul_minimal_support
#check Laguerre.exists_two_pretransitive_containsAlternating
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
#print Laguerre.InnerSoclePrimitiveClassification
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
#print axioms Laguerre.hermiteOddJetSurjectivity
#print axioms Laguerre.coarseIntegralHermiteJetInterpolation
#print axioms Laguerre.RootBlock.imaginary_block_height_sixth
#print axioms Laguerre.uniform_from_matveev_inner_socle_and_simultaneous
#print axioms Laguerre.exists_polynomial_parameter_arithmetic
#print axioms Laguerre.two_pretransitive_of_coprime_node
#print axioms Laguerre.Primitive.alternatingGroup_le_range_of_two_pretransitive_small_support
```
