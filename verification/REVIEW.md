# Reading the manuscript alongside the Lean proofs

Khai-Hoan Nguyen-Dang, *Uniform irreducibility and Galois groups of generalized Laguerre polynomials*, Hexagon 2611.00087. Numbering below follows the author's manuscript.

## Status of Theorem 1.1

The Lean development does not yet establish the existence of the effective absolute degree bound in Theorem 1.1. It defines the Galois action on the complex roots of the specified rational polynomial. The formal end of the argument gives a degree threshold independent of the parameter **provided that** the preceding arithmetic and permutation-group estimates hold uniformly. These estimates occur as arguments to theorems. An axiom audit cannot decide whether such arguments have been supplied.

The two records of estimates are meant to be read mathematically. The irreducibility argument uses the small-parameter range, a height bound on reducible specializations, the tangent lower bound for a factor degree, and the Farey alternative. The group argument uses the cubic range, the primitive case, restrictions on invariant partitions, bounds for quadratic block fields, and the exclusion of a parameter interval by nearby prime valuations. The code proves the final contradictions, constructs the block field from a genuine Galois action, and checks the numerical comparisons. It still requires proofs furnishing the records for all sufficiently large degrees.

### New proofs for the uniform theorem

The current entry point is `uniform_from_remaining_estimates` in [Main.lean](../Laguerre/Main.lean). It derives the factor height from the prime specialization of Matveev's inequality. It proves the tangent factor-degree estimate and the real quadratic block bound outright. The two family-specific arithmetic inputs are the small-parameter range and the Farey dichotomy. The primitive and imprimitive group estimates, including the imaginary quadratic case, are displayed in `RemainingAlternatingInputs`.

The full general matrix energy inequality (Theorem 3.4) has a proof in [MatrixEnergy.lean](../Laguerre/MatrixEnergy.lean). The arithmetic applications require further information about prime packets and factor occupations. The archimedean argument uses a positive series for the chordal logarithmic kernel and circle averages. It includes unequal disk radii and tangencies.

## Corrections in the author's revised copy

| Location | Change | Mathematical significance |
| --- | --- | --- |
| Lemma 4.12, first paragraph of the proof | Handle the identity before setting the number of moved letters to a positive integer. | For the identity, both sides of the last strict comparison are zero. The lemma itself applies to the identity vacuously. |
| Lemma 5.3, last paragraph of the proof | After Jordan's theorem gives a contradiction, conclude that the prime does not divide the subgroup order. Use the order-index formula to deduce divisibility of the index. | Supplies the second assertion of the lemma explicitly. |
| Introduction and Section 4.4.4 | Correct the possessive in Schur's name, the attribution of the Bessel irreducibility result, and one subject–verb agreement. | Editorial changes only. |

The differences between the original and revised LaTeX are confined to these five short passages. The revised PDF has 74 pages. Comparing the extracted text page by page gives changes on pages 1, 42, 50 and 58.

## Checks by part of the paper

**Section 2 and Appendix A.** The formal proofs include the polynomial identities, the gamma integral, the count of real roots, the strict annulus and the strict bound for the real part of any partial sum of distinct centered roots (Proposition 2.2). The trace proof uses actual eigenvectors for the tridiagonal matrix and the diagonal weights of the projection onto their span. The two-cluster divisibility works for an arbitrary submultiset with integral sum. It gives the sharp gcd/lcm bounds of Proposition 2.4 and the unconditional fixed-degree irreducibility range. The lower bound for root moduli is formalized at s=1, including the exact constant, and its extension to larger parameters follows conditionally from the representing measure. The modulo-prime trace argument in Proposition 2.11 uses a universal integral polynomial of subset sums and commutes with reduction at primes where roots coalesce. For Theorem 2.15, the proof runs from a reducible integral normalization over the rationals through the three exceptional centered traces and the two square-degree cases to the strict bound b³n⁶. Deducing the large-parameter irreducibility theorem from that radical bound still needs the uniform estimate for nearby integers obtained from linear forms in logarithms. In Appendix A, the leading balance at a singular fiber gives an increase of π/(n−m) in the argument of each branch tending to zero. Reading the boundary values on the cut gives the density Im q(−t+i0)/(πt), with the sign in the manuscript. The holomorphic continuation, the ordering of the branches through all singular fibers, and the Cauchy integral establishing Theorem 2.5 remain outside the Lean proof.

**Section 3.** The proofs of the exact Padé Wronskian, nonvanishing of the factor resultant, the global lower bound (3.21), the tangent budget (3.16) for monic rational factors, and the prime-square obstruction are independent of the final uniformity assumptions. The other budget in Proposition 3.9 takes the geometric root gap as input for general parameters; at s=1 it is unconditional. The formal Newton-polygon argument proves multiplicativity of the extreme indices attaining a weighted Gauss norm, works with actual polynomial coefficients, and transfers the obstruction to rational factors. The full global energy inequality is proved in this revision. Its quantitative uses in the Farey and small-parameter ranges are separate steps of Proposition 3.21.

**Section 4.** The formal development includes prime-cycle and block criteria, the Hermite separation bound, and the passage from vanishing relative power traces to a cyclic intermediate extension. The imaginary quadratic estimate gives the stated constant 1000 from its analytic and arithmetic hypotheses. Among the outstanding steps are the simultaneous-logarithm and density estimates, construction of the required Laurent jets with the stated heights, and deduction of the trace identities from the geometric interpolation problem. The final reduction distinguishes real and imaginary quadratic block fields and checks the comparisons in Theorem 4.28.

**Section 5.** Eisenstein at the generic parameter gives a Lean proof of irreducibility over K(s) in characteristic zero. This assertion concerns a rational function field. For rational specializations the manuscript uses additional arithmetic. The cyclic normalizer calculation and the finite group criteria at infinity have formal proofs. The passage from the number of places at infinity to a computable list of integral points uses effective Runge theory. The development does not output the exceptional positive integral pairs of the paper. The proofs for degrees five through seven also give an independent group-theoretic route that avoids the classification of transitive groups.

**Section 6 and Appendix B.** The independent Python calculation recomputes all 28 printed residues modulo 479 from the defining falling-factorial coefficients. The Lean proof also treats the factorization certificate over the field of 17,903 elements. The weighted Gauss norm gives the irreducibility implication under the endpoint-valuation criterion for trimmed exponentials. For composita, the project proves the subdirect-product result for the alternating factors, the corresponding reduction to sign vectors, and the field-theoretic relation between products of signs and products of discriminant square classes. The full compositum theorem and the applications concerning Hodge groups, Tate classes, and products of Jacobians are not claimed as completed Lean theorems.

## References checked against the arguments

- Hajir's conjectures, his small-degree results, and the specialization at a fixed parameter should be distinguished from the manuscript's threshold uniform in every positive integral parameter. [Hajir, *Algebraic properties of a family of generalized Laguerre polynomials*](https://arxiv.org/abs/math/0406307)
- The square-discriminant classification used for Table 1 concerns a different input from alternating containment. Both are needed to identify the full Galois group. [Banerjee, Filaseta, Finch and Leidy, Théorème 2.1](https://doi.org/10.5802/jtnb.822)
- The fixed-point-ratio input into the primitive-group reduction is an external theorem. [Burness and Guralnick, Corollary 2](https://seis.bristol.ac.uk/~tb13602/docs/BG_fpr_revised.pdf)
- The single-factor ℓ-adic Lie algebra input in the Jacobian application concerns number fields, irreducible polynomials of degree greater than four, and symmetric or alternating Galois group. [Zarhin, *Very simple 2-adic representations and hyperelliptic jacobians*](https://arxiv.org/abs/math/0109014)

The computational certificate and the axiom audit can be rerun with the command in the repository README.
