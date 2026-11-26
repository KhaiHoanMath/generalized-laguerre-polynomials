# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean 4 companion to the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript source](paper/Generalized_Laguerre_Revised.tex) · [Public preprint on Hexagon](https://hexagonmath.org/pdf/2611.00087v1) · [Lean entry point](Laguerre.lean) · [Manuscript review and proof coverage](verification/REVIEW.md) · [Independent mathematical audit](verification/AUDIT_2026-11-26.md)

The revised LaTeX source is the exact author-supplied copy used in this continuation. The theorem numbering below follows that copy.

**Formalization status.** The uniform root gap and the full small-parameter irreducibility argument are proved, including the required shrinking prime intervals. Alternating containment is proved throughout the cubic range under irreducibility, and the full subpower block obstruction needed in the irreducible case is proved for actual Galois blocks. **Theorem 1.1 is still conditional in this development.** Its remaining inputs are Matveev's prime-logarithm estimate and five reduced group estimates. The root gap, boundary sign, branch matching, and all family-specific irreducibility estimates are supplied by proved theorems. No `sorry` or additional axiom supplies a missing mathematical result. The Galois conclusions use the action on the complex roots of the specified rational polynomial.

## Main declarations

Declaration names are in namespace `Laguerre`, with additional namespaces shown explicitly. Each linked file gives the exact hypotheses.

| Manuscript result | Public Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.1: uniform arithmetic | `uniform_from_matveev_and_reduced_group_estimates` | [Conditional reduction](Laguerre/Main.lean); exact remaining inputs listed below |
| Proposition 3.21: uniform irreducibility | `uniform_irreducible_of_matveev` | [Matveev is the sole remaining input](Laguerre/UniformIrreducibility.lean) |
| Small-parameter irreducibility | `exists_small_parameter_irreducible` | [Complete proof for all sufficiently large n and positive integral s < n^(5/2)](Laguerre/UniformIrreducibility.lean) |
| Prime intervals used in the Padé argument | `exists_prime_interval_lower` | [Proved from the audited quantitative PNT](Laguerre/PrimeIntervals.lean) |
| Cubic-range Galois action | `eventually_cubic_has_prime_cycle`, `exists_cubic_galois_primitive` | [Actual long prime cycle; primitivity under irreducibility](Laguerre/CubicPrimitivity.lean) |
| Cubic-range alternating containment | `exists_cubic_containsAlternating` | [Complete proof conditional only on irreducibility](Laguerre/CubicAlternating.lean), using the audited prime-cycle Jordan theorem |
| Full subpower block obstruction | `exists_no_subpower_block` | [Every nontrivial block system excluded under irreducibility in the stated range](Laguerre/BlockSubpowerLarge.lean); both block-count regimes proved |
| Actual inertia and packet support | `RootBlock.size_dvd_nodeWidth` | [Unit-root fixedness, orbit lower bound, and packet-cardinality divisibility constructed](Laguerre/HeightOnePackets.lean) |
| Local pair-block argument | `RootBlock.node_eq_smooth_mul_cube_of_pair` | [Actual cube-times-smooth decomposition at odd triple-width nodes](Laguerre/PairBlockLocal.lean); global progression exclusion remains |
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
| Coverage of all actual roots | `exists_global_hermite_modulus_for_root` | [Every root at every slit-plane parameter lies on an actual Hermite branch with the proved remainder](Laguerre/HermiteGlobalCoverage.lean) |
| Continuous upper boundary values | `continuousOn_upperBoundaryExtension_root`, `continuousOn_upperBoundaryExtension_modulus` | [Constructed at all real parameters, including singular fibers](Laguerre/RootBoundaryLimits.lean) |
| Canonical logarithms and modulus sign | `upperStripRootLog_slitPlane_spec`, `root_modulus_eq_upperStripRootLogs` | [Global argument range `(0,2π)` and the exact normalized exponential formula](Laguerre/RootParameterGeometry.lean) |
| Actual singular branch matching | `exists_actual_singular_log_matching` | [Complete root families, actual Puiseux matching, and exact odd-grid logarithmic phases](Laguerre/SingularRootArguments.lean) |
| Negative real roots | `negative_roots_unique`, `negative_root_count_eq_negative_interval` | [At most one negative root for every real parameter; exact count `(n−m) mod 2` between crossings](Laguerre/NegativeIntervalRealCount.lean) |
| Exact interval root counts | `real_root_count_eq_negative_interval`, `upper_half_plane_root_count_eq_negative_interval` | [Total real count `m+(n−m)%2`; each open half-plane count `(n−m)/2`](Laguerre/NegativeIntervalRootCounts.lean) |
| Actual boundary sign | `nonnegative_root_modulus_boundary` | [Complete proof for every degree](Laguerre/RootGapUniform.lean), from the actual local crossing theorem |
| Uniform root gap | `schur_root_gap_of_one_le`, `quarter_root_gap_of_one_le` | [Complete strict bounds for every actual root and every real s ≥ 1](Laguerre/RootGapUniform.lean); no boundary or measure hypothesis |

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

[PrimeSupportSharp](Laguerre/PrimeSupportSharp.lean) proves the coefficient-one prime-support estimate and a bound for the number of distinct prime factors. These combine with the Padé budget to force a proper factor degree above `n/(400000 log n)`. The quantitative PNT gives more than `4d/(5 log n)` primes in `(n-d,n]`; the prime-square obstruction gives at most `8d/sqrt(n)+6` in the small-parameter range. The bounds contradict each other for all sufficiently large n. The arithmetic argument is [SmallParameter](Laguerre/SmallParameter.lean); [UniformIrreducibility](Laguerre/UniformIrreducibility.lean) supplies the proved gap and exports the unconditional small-parameter theorem.

The PNT proof is an attributed, pinned dependency from **PrimeNumberTheoremAnd**, through its Lean 4.33 Goldbach port. The fourteen required source modules are included with their Apache 2.0 license; documentation metadata was removed without changing the mathematical proofs. [Provenance and exact source revision](PrimeNumberTheoremAnd/PROVENANCE.md). The verification script audits every declaration in this dependency as well as the Laguerre declarations.

The cubic prime selection, its actual Newton slope, divisibility of the splitting-field Galois order, and the resulting long prime cycle are proved in [CubicPrimes](Laguerre/CubicPrimes.lean), [CubicNewton](Laguerre/CubicNewton.lean), and [CubicPrimitivity](Laguerre/CubicPrimitivity.lean). [CubicAlternating](Laguerre/CubicAlternating.lean) applies the general prime-cycle Jordan theorem and proves alternating containment in this range conditional only on irreducibility. The two-module Jordan proof by Yawara Ishida is included from a pinned CFSG source revision with its Apache 2.0 license; it imports only Mathlib and is independently covered by the axiom audit. [Jordan provenance](PrimeCycleJordan/PROVENANCE.md).

The full subpower obstruction is now proved. Write `a` for the number of blocks and `b` for their size. If `a ≤ n^(101/200)`, [BlockPacketOccupation](Laguerre/BlockPacketOccupation.lean) obtains occupation divisibility from the degree of the actual block product, and [BlockSubpower](Laguerre/BlockSubpower.lean) gives an energy contradiction. If `a > n^(101/200)`, the block size is smaller than the selected width prime. The actual inertia group fixes every unit-reduction root, while the Newton slope forces each nonunit inertia orbit to have at least that prime's size. A block cannot mix the two packets, so `b` must divide the node width. Prime-width selection and factorial deletion produce a width violating this divisibility. [BlockSubpowerLarge](Laguerre/BlockSubpowerLarge.lean) assembles both cases. The argument constructs the inertia action and its fixed field; it does not require a cyclic inertia generator as an input.

The same local inertia theorem now proves the pair-block reduction in [PairBlockLocal](Laguerre/PairBlockLocal.lean). For a block of size two and an odd width divisible by three, every prime `p>n` dividing the corresponding node has valuation divisible by three. The node therefore has an actual decomposition `a*b³` with positive integers `a,b` and every prime divisor of `a` at most `n`. The global dense-power progression estimate needed to exclude all such nodes remains unfinished.

The analytic continuation now starts from the actual polynomial family. Properness and local inverses give its root covering; simply connected lifting gives global branches and logarithms. At `s=-m`, the substitution `s=ρ^(n-m)-m`, `X=ρw` gives a polynomial family with exactly `n-m` simple limiting roots satisfying

$$
w^{n-m}=-c_m,
\qquad c_m=\frac{m!(n-m-1)!(n-m)!}{n!}>0.
$$

Its implicit root germs prove the complex asymptotics `X/ρ → w`. [RootRepRealContinuation](Laguerre/RootRepRealContinuation.lean) proves preservation of reality and sign on connected real regular parameter sets. [NegativeIntervalExact](Laguerre/NegativeIntervalExact.lean) continues the simple positive residual roots from each singular fiber through its adjacent regular strip and proves exactly `m` positive roots for `−m<s<1−m`, `m≤n`. [RootRaySeparation](Laguerre/RootRaySeparation.lean) proves the radial Wronskian identity and rules out two distinct roots on a nonreal ray for every real parameter. The nonnegative negative-axis boundary sign is now proved by the direct route below. It uses canonical logarithms and local crossing signs, without requiring a simultaneous ordering of all branches. The general representing-measure construction remains unfinished.

For finite positive measures on a compact nonnegative interval, [BernsteinAnalysis](Laguerre/BernsteinAnalysis.lean) proves smoothness, the derivative formulas, and convergence to the total mass. Positive mass away from zero gives all strict derivative signs, strict increase, and strict concavity. For the actual degree-two measure, [RootRepQuadraticAnalysis](Laguerre/RootRepQuadraticAnalysis.lean) proves that mass is 1/2 and discharges this positivity condition.

[HermiteScaling](Laguerre/HermiteScaling.lean) identifies the regular scaled family with the original Laguerre polynomial. [HermiteScalingDerivative](Laguerre/HermiteScalingDerivative.lean) proves its first parameter derivative is one third of the third Hermite derivative. The analytic implicit function theorem then constructs, at every Hermite root z, an actual Laguerre root for all sufficiently large real s with modulus excess tending to `(n−1)/3 + (Im z)²/6`. [BernsteinAsymptotics](Laguerre/BernsteinAsymptotics.lean) identifies this limit with the mass whenever the same branch has a representing measure. The general representing-measure construction remains a separate obligation.

[HermiteModulusAsymptotics](Laguerre/HermiteModulusAsymptotics.lean) proves the simultaneous reflection identity and constructs an even holomorphic normalized square-root germ. With `s=v⁻²`, it gives actual paired Laguerre roots and the complex limit `q(v)/v²−v⁻² → (n−1)/3+(Im z)²/6` as `v→0`. [HermiteModulusReal](Laguerre/HermiteModulusReal.lean) proves that the paired roots are conjugate for real scaling parameters and that `q(v)/v²` equals their actual modulus. [HermiteGlobalAsymptotics](Laguerre/HermiteGlobalAsymptotics.lean) now proves the global matching identities on a right half-disc. The principal inverse square root then transfers the limit to `Q(s)−s` along every complex approach to infinity in the slit plane, including approaches arbitrarily close to the slit. The theorem constructs the global branches and assumes no matching condition. [HermiteRemainder](Laguerre/HermiteRemainder.lean) upgrades this to `Q(s)=s+θ+O(1/s)`, where `θ=(n−1)/3+(Im z)²/6`, by the fourth-order Taylor expansion of the even analytic germ. The remainder theorem constructs the actual global branches and assumes no matching condition.

## A direct analytic route to the root gap

[HermiteGlobalCoverage](Laguerre/HermiteGlobalCoverage.lean) now proves that the constructed global Hermite branches cover every actual root at every parameter in the slit plane. The proof enumerates all simple Hermite roots, proves that distinct germs give distinct global branches, and uses the exact degree to obtain completeness. Thus the global complex remainder is available for any actual root, with no supplied branch-matching hypothesis.

[RootBoundaryLimits](Laguerre/RootBoundaryLimits.lean) proves a general proper-map limit theorem with finite limiting fiber and connected image neighborhoods. Applied to the actual monic root projection, it constructs the upper boundary limit at every real parameter, including the negative integer crossings. Applied to the square map, it gives the corresponding continuous boundary extension of the actual modulus. [RootLogBoundary](Laguerre/RootLogBoundary.lean) constructs finite logarithm limits at nonzero boundary roots and holomorphic logarithm germs at regular boundary parameters.

The Charlier degree recurrence gives a useful additional geometric fact. For a nonnegative real polynomial argument and an upper-half-plane parameter, every successive polynomial-value ratio has positive imaginary part. Consequently every actual root over the entire slit parameter plane avoids the nonnegative real axis. [RootParameterGeometry](Laguerre/RootParameterGeometry.lean) therefore constructs the canonical logarithm

$$
L_F(s)=\log(-F(s))+\pi i,\qquad 0<\operatorname{Im}L_F(s)<2\pi,
$$

and proves, for the actual normalized root modulus,

$$
Q(s)=\exp\left(\frac{L_F(s)+L_G(s)-2\pi i}{2}\right).
$$

The normalization at parameter one determines this identity globally. No logarithm-sheet or winding assumption is added. [SingularRootMatching](Laguerre/SingularRootMatching.lean) proves completeness of the actual ramified and residual germs near a crossing. [SingularRootArguments](Laguerre/SingularRootArguments.lean) then matches every vanishing actual branch with one germ and proves its exact canonical logarithm formula and odd-grid phase. [CrossingParameterCharts](Laguerre/CrossingParameterCharts.lean) supplies analytic charts across the two real sides; [CrossingPositiveGerm](Laguerre/CrossingPositiveGerm.lean) proves positivity of the maximal rotated germ by conjugation and simple-root uniqueness. [SingularRootBoundaryPhases](Laguerre/SingularRootBoundaryPhases.lean) transfers the exact logarithm formulas to both real boundary sides and proves their limiting phases. [ResidualCrossingGerm](Laguerre/ResidualCrossingGerm.lean) provides positive residual germs with constant endpoint phase. [CrossingPhaseSigns](Laguerre/CrossingPhaseSigns.lean) checks all phase inequalities, including equality at the maximal phase. [RootCrossingAssembly](Laguerre/RootCrossingAssembly.lean) constructs all actual phase data and proves the crossing-sign theorem unconditionally for every degree.

The global deduction is also complete. [RootBoundaryInterval](Laguerre/RootBoundaryInterval.lean) shows that one nonnegative imaginary boundary sample suffices on an entire regular negative interval: if the modulus is real once, root continuation and ray separation make it real throughout. [RootBoundaryInduction](Laguerre/RootBoundaryInduction.lean) performs the finite induction across all crossings. [RootGapBoundary](Laguerre/RootGapBoundary.lean) applies the maximum modulus principle to `exp(i(Q(s)−s))` on upper half-discs, using the real limit at infinity. This gives `Im(Q(s)−s)≥0` in the upper half-plane; the vertical derivative then proves that `Q(s)−s` is nondecreasing for positive real `s`. The proved Schur estimate at `s=1` yields the stronger bound

$$
\texttt{schurConstant}\,(n+1)<|z|-s+1\qquad(s\geq1),
$$

and hence the `n/4` bound required by the arithmetic argument. [RootGapUniform](Laguerre/RootGapUniform.lean) supplies the boundary sign internally, so these exported gap theorems have no boundary, branch-matching, or measure hypothesis. The measure construction and its full derivative-sign conclusions are separate from this direct route.

## Selected unconditional results

The table gives representative results from the project. Each linked file contains the exact statement and its namespace.

| Paper or topic | What Lean proves | Source |
| --- | --- | --- |
| Normalization, differential equation, and Schur's discriminant | Exact coefficients, monicity, Appell derivative, recurrence, differential equation, and the resultant and discriminant formulas in every positive degree | [Basic](Laguerre/Basic.lean), [Discriminant](Laguerre/Discriminant.lean) |
| Section 2, root geometry | Gamma integral for positive real parameters, real-root counts, strict annulus, and the strict bound for every proper partial centered trace (`centered_partial_trace`), and the root-modulus gap for every real s ≥ 1 | [RealRoots](Laguerre/RealRoots.lean), [Annulus](Laguerre/Annulus.lean), [Traces](Laguerre/Traces.lean), [RootGapUniform](Laguerre/RootGapUniform.lean) |
| Degenerate fibers | The congruence of Lemma 2.3 for arbitrary submultisets with integral sum. Proposition 2.4 implies irreducibility for all integral s ≥ ⌊n²/4⌋ⁿ, n ≥ 2. Integral subset-trace polynomials over general coefficient rings, compatibility with reduction, and the radical divisibility of Proposition 2.11 | [TwoCluster](Laguerre/TwoCluster.lean), [ParameterCap](Laguerre/ParameterCap.lean), [IntegralTraces](Laguerre/IntegralTraces.lean), [Specialization](Laguerre/Specialization.lean) |
| Four-fiber estimate (Theorem 2.15) | Every reducible rational specialization with coprime positive numerator a and denominator b has two distinct labels i,j in {0,1,2,3} with rad((a+ib)(a+jb)) < b³n⁶ | [FourFiberTheorem](Laguerre/FourFiberTheorem.lean), [SquareFiberSupport](Laguerre/SquareFiberSupport.lean) |
| Padé arguments | Exact signed Wronskian, coprimality of the pair, nonvanishing of the resultant for any integral factor, archimedean estimates from the gamma integral, the global lower bound for the logarithm of the integer resultant, and the tangent budget for each original monic rational divisor | [Pade](Laguerre/Pade.lean), [PadeBounds](Laguerre/PadeBounds.lean), [PadeResultant](Laguerre/PadeResultant.lean), [PadeBudget](Laguerre/PadeBudget.lean) |
| Rational factors and prime squares | Multiplicativity of the extreme indices at each Gauss weight, the prime-square obstruction for rational factors, and the resulting count of primes | [Edges](Laguerre/Edges.lean), [PrimeSquare](Laguerre/PrimeSquare.lean) |
| Specializations | Quadratic irreducibility for positive rational parameters, cubic and quartic irreducibility for positive integers, and the full symmetric group in degree three. A joint endpoint-valuation criterion gives additional irreducible specializations in arbitrary degree | [Irreducibility](Laguerre/Irreducibility.lean), [SmallDegree](Laguerre/SmallDegree.lean), [Groups](Laguerre/Groups.lean), [ParameterPrimes](Laguerre/ParameterPrimes.lean) |
| Hermite roots and Laurent interpolation | Imaginary roots, a quantitative separation bound, Cauchy estimates, and the construction of a cyclic intermediate extension from the relevant vanishing relative traces | [Hermite](Laguerre/Hermite.lean), [Interpolation](Laguerre/Interpolation.lean), [Laurent](Laguerre/Laurent.lean) |
| Generic irreducibility and finite groups | Irreducibility over K(s) in characteristic zero, the cyclic normalizer formula, the discriminant criterion for the actual Galois image, and the finite-group obstruction at infinity in degrees five through seven | [Effective](Laguerre/Effective.lean), [GaloisSign](Laguerre/GaloisSign.lean) |
| Trimmed exponentials | Unconditional irreducibility under the joint endpoint-valuation hypothesis. The conclusion here concerns irreducibility | [Trimmed](Laguerre/Trimmed.lean) |
| Appell certificate | Finite-field factorizations, nonzero specialized Sylvester resultants, nonvanishing of two universal obstruction polynomials, and eventual separation for each fixed nonexceptional scale | [Applications](Laguerre/Applications.lean), [AppellResultants](Laguerre/AppellResultants.lean), [AppellFibers](Laguerre/AppellFibers.lean) |

## Reading the uniform reductions

The current entry point is [uniform_from_matveev_and_reduced_group_estimates](Laguerre/Main.lean). Earlier interfaces through explicit root gaps or crossing signs remain available for compatibility. Its conclusion is `∃ N, UniformFrom N`, where `UniformFrom N` requires irreducibility and alternating containment for every n ≥ N and every positive integral s. The five group estimates are requested only for irreducible specializations above the cubic range, `s > n³/(10 log n)`. The following inputs still need proofs:

| Input | Exact remaining obligation |
| --- | --- |
| `MatveevPrimeEstimate` | The stated external lower bound for nonzero rational-prime logarithmic forms |
| `ReducedAlternatingInputs.primitive` | Alternating containment for a primitive root action |
| `.pairs` | Exclusion of blocks of size two above the cubic range |
| `.many_blocks` | The logarithmic parameter cap for at least three blocks of size at least three |
| `.imaginary_quadratic` | The height bound for an imaginary quadratic block field |
| `.nearby_nodes` | Exclusion of block systems in the specified polynomial height interval |

The global root coverage, continuous boundary extensions, canonical logarithms, actual local branch matching, global boundary sign and root gap, tangent and Farey bounds, full small-parameter arithmetic, reduction of height to Matveev, cubic-range alternating containment, full subpower block obstruction, and real quadratic block bound are supplied by proved theorems. [AlternatingReduction](Laguerre/AlternatingReduction.lean) assembles the reduced group interface. Earlier entry points remain available for compatibility and ask for estimates now derived by the current interface.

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
#check Laguerre.uniform_irreducible_of_matveev
#check Laguerre.exists_cubic_galois_primitive
#check Laguerre.exists_cubic_containsAlternating
#check Laguerre.exists_no_subpower_block
#check Laguerre.exists_holomorphic_root_modulus
#check Laguerre.exists_complex_root_pair_asymptotics
#check Laguerre.exists_holomorphic_root_modulus_complex_infty
#check Laguerre.exists_holomorphic_root_modulus_complex_infty_remainder
#check Laguerre.positive_root_count_eq_negative_interval
#check Laguerre.exists_global_hermite_modulus_for_root
#check Laguerre.exists_actual_singular_log_matching
#check Laguerre.nonnegative_root_modulus_boundary
#check Laguerre.schur_root_gap_of_one_le
#check Laguerre.quarter_root_gap_of_one_le
#check Laguerre.uniform_from_matveev_and_reduced_group_estimates
#check Laguerre.prime_square_obstruction
#check Laguerre.cubic_full_galois_group
#check Laguerre.alternating_from_common_threshold
#print axioms Laguerre.farey_factor_degree
#print Laguerre.ReducedAlternatingInputs
#print axioms Laguerre.quarter_root_gap_of_one_le
#print axioms Laguerre.uniform_from_matveev_and_reduced_group_estimates
```
