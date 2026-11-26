# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean 4 companion to the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Paper on Hexagon](https://hexagonmath.org/pdf/2611.00087v1) · [Lean entry point](Laguerre.lean) · [Manuscript review and proof coverage](verification/REVIEW.md)

**Formalization status.** The project contains unconditional proofs of the results listed below and conditional reductions for the uniform theorem. The existence of an effective degree bound valid for every positive integer parameter is still open in this Lean development. The main declarations use the Galois action on the complex roots of the actual polynomial.

## Proofs added in the continuation

- [Adelic matrix energy](Laguerre/MatrixEnergy.lean) proves Theorem 3.4 for the roots in a finite Galois splitting field. It combines the [local valuation inequality](Laguerre/GlobalEnergy.lean), the [product formula with Galois-invariant real weights](Laguerre/AdelicProduct.lean) and the [archimedean disk inequality](Laguerre/EnergyArchimedean.lean). [Complex root separation](Laguerre/EnergyComplexSeparation.lean) holds for every real parameter s ≥ n with the stronger constant 1/10.
- [Lemma 3.15](Laguerre/UniformArithmetic.lean) proves the tangent factor-degree bound for actual rational factors. [Lemma 4.20](Laguerre/QuadraticHeight.lean) proves the real quadratic block height bound from the block stabilizer's fixed field. The [height of reducible specializations](Laguerre/LogarithmicFormsFibers.lean) now follows from the precise external prime-log estimate of Matveev.
- [Root moduli](Laguerre/RootRepresentation.lean) has a uniqueness proof in all degrees, [locally analytic root branches](Laguerre/RootRepContinuation.lean), and an [explicit absolutely continuous representing measure in degree two](Laguerre/RootRepQuadratic.lean).
- [Quartic Galois groups](Laguerre/ExceptionalPairs.lean) contain the alternating group at every positive integral parameter. The [verified finite search](Laguerre/ExceptionalPairsSearch.lean) describes exactly the reducible positive parameters in each fixed degree.
- [Theorem 1.1](Laguerre/Main.lean) has a stronger conditional end theorem, `uniform_from_remaining_estimates`. Its hypotheses omit the tangent and real quadratic estimates. The prime case of Matveev, the small-parameter and Farey bounds, and seven group estimates remain inputs to that theorem.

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

The conditional assembly [uniform_from_estimates](Laguerre/Main.lean) states precisely which estimates suffice for Theorem 1.1 and gives the resulting threshold. In [Uniformity](Laguerre/Uniformity.lean), `irreducible_of_four_estimates` applies the small-parameter, height, tangent, and Farey estimates to a monic proper divisor of the actual specialization. In [Alternating](Laguerre/Alternating.lean), `alternating_from_common_threshold` constructs the field of a Galois block, proves that its degree equals the number of blocks, and checks the final real and imaginary quadratic contradictions under the recorded estimates.

The [review](verification/REVIEW.md) identifies which parts of the manuscript still require proofs in Lean, including the general root-modulus existence theorem, applications of energy to specializations, logarithmic forms, Laurent jets, and Runge effectivity.

## Reproducing the checks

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
#check Laguerre.prime_square_obstruction
#check Laguerre.cubic_full_galois_group
#check Laguerre.alternating_from_common_threshold
```
