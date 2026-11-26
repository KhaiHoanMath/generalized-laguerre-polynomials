# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean 4 companion to the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript source](paper/Generalized_Laguerre_Revised.tex) · [Public preprint on Hexagon](https://hexagonmath.org/pdf/2611.00087v1) · [Lean entry point](Laguerre.lean) · [Manuscript review and proof coverage](verification/REVIEW.md) · [Independent mathematical audit](verification/AUDIT_2026-11-26.md)

The revised LaTeX source is the exact author-supplied copy used in this continuation. The theorem numbering below follows that copy.

**Formalization status.** The Farey factor-degree dichotomy is now proved for the actual Laguerre polynomial, including all local root counts, rational factor occupations, and global energy estimates. **Theorem 1.1 is still conditional in this development.** Its strongest current reduction requires Matveev's prime-logarithm estimate, irreducibility in the small-parameter range, and seven group estimates. No `sorry` or additional axiom is used to supply these missing mathematical results. The Galois conclusions use the action on the complex roots of the specified rational polynomial.

## Main declarations

Declaration names are in namespace `Laguerre`, with additional namespaces shown explicitly. Each linked file gives the exact hypotheses.

| Manuscript result | Public Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.1: uniform arithmetic | `uniform_from_small_parameter_and_group_estimates` | [Conditional reduction](Laguerre/Main.lean); remaining inputs listed below |
| Proposition 3.21: uniform irreducibility | `uniform_irreducible_of_small_parameter` | [Conditional only on Matveev and the small-parameter range](Laguerre/UniformIrreducibility.lean) |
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
| Hermite asymptotics underlying Corollary 2.6 | `exists_laguerre_root_hermite_asymptotics` | [Actual Laguerre root branches near infinity and all three asymptotic limits proved](Laguerre/HermiteBranchAsymptotics.lean) |

The new Farey proof starts with the polynomial coefficients. Weighted Newton endpoints count the roots of each local radius. The norm of a rational factor's constant coefficient gives the occupation divisibility. A Galois-invariant rank-one matrix then connects these counts to the global energy inequality. The prime-counting and correction-sum bounds needed here are proved by elementary estimates inside Lean; the Farey theorem has no external prime-distribution hypothesis.

For s ≥ n and log n ≥ 10000, and a positive semidefinite, Galois-invariant matrix Q with zero row sums, the proved elementary matrix budget is

$$
\mathcal E(Q)\le\operatorname{tr}(Q)
\left(\frac12\log s+\frac{31}{20}\log n+\log40\right).
$$

This uses the proved correction bound `S(n) ≤ (21/20) log n` and disks of radius `sqrt(s/n)/20`. Its constants differ from the manuscript's sharper prime-sum version. It implies the exact factor bound needed in Lemma 3.17, `E < 3 n x(1-x) log s`, and preserves the Farey constant 4800.

The numerical criterion minimizes the integer square `(nk-dN)²` over the finite admissible occupations `max(0,d-j) ≤ k ≤ min(d,n-j)` with `N=n-j` and `N ∣ e k`. It proves irreducibility if every candidate degree is excluded by an empty occupation set or by the explicit energy comparison. The purely local theorem `irreducible_of_packet_occupations` applies for every positive s. These criteria provide further routes for verified finite specializations; they do not supply the missing uniform small-parameter estimate automatically.

For finite positive measures on a compact nonnegative interval, [BernsteinAnalysis](Laguerre/BernsteinAnalysis.lean) proves smoothness, the derivative formulas, and convergence to the total mass. Positive mass away from zero gives all strict derivative signs, strict increase, and strict concavity. For the actual degree-two measure, [RootRepQuadraticAnalysis](Laguerre/RootRepQuadraticAnalysis.lean) proves that mass is 1/2 and discharges this positivity condition.

[HermiteScaling](Laguerre/HermiteScaling.lean) identifies the regular scaled family with the original Laguerre polynomial. [HermiteScalingDerivative](Laguerre/HermiteScalingDerivative.lean) proves its first parameter derivative is one third of the third Hermite derivative. The analytic implicit function theorem then constructs, at every Hermite root z, an actual Laguerre root for all sufficiently large real s with modulus excess tending to `(n−1)/3 + (Im z)²/6`. [BernsteinAsymptotics](Laguerre/BernsteinAsymptotics.lean) identifies this limit with the mass whenever the same branch has a representing measure. The global branch ordering and general representing-measure construction remain separate obligations.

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
| Generic irreducibility and finite groups | Irreducibility over K(s) in characteristic zero, the cyclic normalizer formula, the discriminant criterion for the actual Galois image, and the finite-group obstruction at infinity in degrees five through seven | [Effective](Laguerre/Effective.lean), [GaloisSign](Laguerre/GaloisSign.lean) |
| Trimmed exponentials | Unconditional irreducibility under the joint endpoint-valuation hypothesis. The conclusion here concerns irreducibility | [Trimmed](Laguerre/Trimmed.lean) |
| Appell certificate | Finite-field factorizations, nonzero specialized Sylvester resultants, nonvanishing of two universal obstruction polynomials, and eventual separation for each fixed nonexceptional scale | [Applications](Laguerre/Applications.lean), [AppellResultants](Laguerre/AppellResultants.lean), [AppellFibers](Laguerre/AppellFibers.lean) |

## Reading the uniform reductions

The current entry point is [uniform_from_small_parameter_and_group_estimates](Laguerre/Main.lean). Its conclusion is `∃ N, UniformFrom N`, where `UniformFrom N` requires irreducibility and alternating containment for every n ≥ N and every positive integral s. The following inputs still need proofs:

| Input | Exact remaining obligation |
| --- | --- |
| `MatveevPrimeEstimate` | The stated external lower bound for nonzero rational-prime logarithmic forms |
| `small` | Uniform irreducibility for positive integers s < n^(5/2) |
| `RemainingAlternatingInputs.cubic` | Alternating containment in the cubic parameter range, assuming irreducibility |
| `.primitive` | Alternating containment for a primitive root action |
| `.subpower` | Exclusion of block systems in the stated subpower height range |
| `.pairs` | Exclusion of blocks of size two above the cubic range |
| `.many_blocks` | The logarithmic parameter cap for at least three blocks of size at least three |
| `.imaginary_quadratic` | The height bound for an imaginary quadratic block field |
| `.nearby_nodes` | Exclusion of block systems in the specified polynomial height interval |

The tangent and Farey bounds, the reduction of height to Matveev, and the real quadratic block bound are supplied by proved theorems. The earlier interfaces `uniform_from_estimates` and `uniform_from_remaining_estimates` remain available for compatibility, but ask for estimates that the new interface now derives.

The exported existential conclusion records the uniform arithmetic assertion. Producing a complete computable absolute threshold from proved quantitative inputs, and the final list of exceptional pairs, is also unfinished. The existing fixed-degree search and parameter cap do not furnish that uniform list.

The [review](verification/REVIEW.md) describes the missing constructions, including general root-modulus existence, the small-parameter prime-interval argument, group estimates, Laurent jets, and Runge effectivity. The [independent audit](verification/AUDIT_2026-11-26.md) checks the new Farey interfaces and distinguishes the uploaded manuscript from the public preprint.

## Reproducing the checks

The [verification guide](verification/README.md) explains the build, the axiom audit, the finite certificate, and how to inspect the mathematical hypotheses of a theorem.

The project pins Lean **4.33.1** and mathlib at **0df444a360eaa60ab8c11dca51a86af692955474**. With elan, Bash and Python 3.9 or later installed, run from the repository root

```sh
bash verification/check.sh --fetch-cache
```

The script downloads the mathlib cache for the imports, builds the project, audits the transitive dependencies of all project declarations, and recomputes the 28 printed residues in Appendix B. Subsequent local checks can omit `--fetch-cache`. The axiom audit permits only propositional extensionality, classical choice, and quotient soundness. An explicit hypothesis of a conditional theorem is visible in its type and is a separate mathematical obligation.

To inspect a particular statement after building, put the following in a Lean file.

```lean
import Laguerre

#check Laguerre.discr_H
#check Laguerre.centered_partial_trace
#check Laguerre.irreducible_of_parameter_ge_cap
#check Laguerre.four_fiber_prime_support
#check Laguerre.farey_factor_degree
#check Laguerre.large_parameter_irreducible_of_matveev
#check Laguerre.uniform_from_small_parameter_and_group_estimates
#check Laguerre.prime_square_obstruction
#check Laguerre.cubic_full_galois_group
#check Laguerre.alternating_from_common_threshold
#print axioms Laguerre.farey_factor_degree
#print axioms Laguerre.uniform_from_small_parameter_and_group_estimates
```
