# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean proofs and verification programs for the paper by **Khai-Hoan Nguyen-Dang**. The family is

$$
H_{n,s}(X)=\sum_{k=0}^{n}\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) · [Public preprint](https://hexagonmath.org/pdf/2611.00087v1) · [Verification guide](verification/README.md) · [Detailed proof map](verification/PROOF_MAP.md)

**The Lean formalization of Theorem 1.1 remains conditional for arbitrary positive integral parameters.** The current endpoint requires a varying-rank prime-logarithm estimate and an eight-form simultaneous estimate with **integer coefficient matrices**, at ranks 9–33. The fixed-rank Baker–Wüstholz theorem is proved in the repository. A complete effective numerical cutoff and the full exceptional-pair enumeration are still unfinished.

**Theorem 1.3 is proved for every degree `n≥2` and every continuous actual root branch.** Its representing measure, uniqueness, exact Hermite mass, explicit density, branch-dependent support, and strict derivative signs are constructed without an additional analytic premise.

## Main results

Declaration names are in namespace `Laguerre`. Their exact types specify all hypotheses.

| Manuscript result | Public Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1: uniform irreducibility and alternating containment | [`uniform_from_prime_and_integral`](Laguerre/IntegralLogarithmConsequences.lean) | All positive integral parameters, with the two explicit inputs below |
| Theorem 1.1: unconditional lower region | [`exists_quarter_root_height_arithmetic`, `exists_quarter_parameter_arithmetic`](Laguerre/QuarterRootParameterArithmetic.lean) | One absolute threshold for the fourth-root logarithmic region |
| Theorem 1.1: unconditional middle and upper regions | [`exists_near_quadratic_parameter_arithmetic`, `exists_high_parameter_arithmetic`](Laguerre/BakerWustholzConsequences.lean) | Both conclusions on the parameter intervals below |
| Corollary 1.2: exceptional pairs | [`reducibleParameterRow`](Laguerre/ExceptionalPairsSearch.lean), [`Effective.exceptionalPairsBelow_spec`](Laguerre/Effective.lean) | Exact fixed-degree reducibility search and finite-list assembly; the complete effective uniform enumeration remains unfinished |
| Theorem 1.3: root-modulus representation | [`root_modulus_theorem`](Laguerre/RootModulusMain.lean) | Complete representing measure, uniqueness, Hermite limit, mass, and derivative signs |
| Theorem 1.3: exact density and support | [`OrderedRootLogFamily.sharp_root_modulus_theorem`](Laguerre/RootModulusSharpMain.lean) | Explicit density, exact support, and strict mass bounds for every ordered branch |
| Corollary 1.4: exponential Padé table | [`padeTable_uniform_from_prime_and_integral`](Laguerre/IntegralLogarithmConsequences.lean) | Both actual normalized polynomials, with the same two inputs and the exact shifts |
| Generic Galois group | [`generic_splittingField_galois_image_eq_top`](Laguerre/GenericGalois.lean) | Full symmetric action over every characteristic-zero rational function field, for `n≥2` |
| Small-degree irreducibility | [`quadratic_irreducible`](Laguerre/Irreducibility.lean), [`irreducible_H_three`, `irreducible_H_four`](Laguerre/SmallDegree.lean) | Every positive integral parameter; the quadratic theorem also permits positive rational parameters |
| Two-scale Appell application | [`Appell.eventually_four_fibers_explicit_scale`](Laguerre/AppellUniformScales.lean) | Uniform rational trace separation for all nonexceptional scales `2≤c≤n^(1/3472)`; the full Appell irreducibility theorem remains unfinished |

`ContainsAlternating` means containment in the image of the **actual Galois action on the complex roots**. `UniformFrom N` quantifies over every `n≥N` and every positive integral `s`. Earlier interfaces and the complete theorem inventory are retained in the [proof map](verification/PROOF_MAP.md).

## What remains for unrestricted Theorem 1.1

The strongest current endpoint is

```lean
(hPrime : MatveevPrimeEstimate) {K : ℝ}
(hSL : IntegralNonsquareEightLogarithmEstimate K) :
  ∃ N : ℕ, UniformFrom N
```

| Explicit input | Required content |
| --- | --- |
| [`MatveevPrimeEstimate`](Laguerre/LogarithmicForms.lean) | A nonzero form in a varying number of distinct prime logarithms, with exponential rank dependence and logarithmic dependence on the coefficient bound. This is the prime specialization of [Matveev, Corollary 2.3](https://www.mathnet.ru/eng/im314). |
| [`IntegralNonsquareEightLogarithmEstimate K`](Laguerre/IntegralSimultaneousLogarithms.lean) | Eight independent forms with integer coefficients in 9–33 independent positive integer logarithms, with the essential eighth-root height-product bound. The source is [Stewart, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf), following Loxton. |

Both are theorem parameters, not additional axioms. A successful axiom audit checks the implications proved from them; it does not supply the missing estimates.

The [complete Baker–Wüstholz proof](BakerWustholz/README.md) supplies the fixed-eight rational estimate with coefficient `2^128`. Its general fixed-rank consequence now also gives a quantitative restriction on every possible reducible example. Its rank dependence has not been shown to imply the required varying-rank Matveev bound. The square eight-form case is proved separately; the actual nearby-node basis has rank at least nine.

## Unconditional parameter regions

Write
$$
Q(n)=\frac{n^2}{128000\cdot2^{128}(\log n)^7}.
$$

For sufficiently large degree, **both irreducibility and alternating containment** are proved on each of these regions, with thresholds independent of the positive integral parameter:

| Region | Bound |
| --- | --- |
| Lower | `log s ≤ n^(1/4) log n / 16`; the sharper exact cutoff is `log(s+n)/log n ≤ (n/4800)^(1/4)` |
| Middle | `2n log n ≤ log s ≤ Q(n)` |
| Upper | `1000n⁶ log n ≤ log s` |

The [counterexample-window theorem](Laguerre/BakerWustholzConsequences.lean) confines every remaining possibility to:

| Possible failure | Necessary location and structure |
| --- | --- |
| Reducibility | `n^(1/4) log n / 16 < log s < 2n log n` |
| Irreducibility with failure of alternating containment | An actual system of two blocks with imaginary quadratic block field, and `Q(n) < log s < 1000n⁶ log n` |

In odd degree, irreducibility alone gives alternating containment above one absolute threshold; the unconditional upper interval already starts at `2n log n`. The [Padé consequences](Laguerre/BakerWustholzConsequences.lean) and [lower-region Padé theorem](Laguerre/QuarterRootParameterArithmetic.lean) use the actual shifts `b+1` and `a+1`.

The new [`exists_arithmetic_counterexample_rank_obstructions`](Laguerre/ArithmeticRankObstructions.lean) strengthens both alternatives: it attaches the small-prime-rank bound to reducible members and a literal nine-dimensional quotient-independence condition to every surviving imaginary two-block witness.

## Further proved restrictions on the remaining cases

### Prime rank of a reducible specialization

The [bounded-rank logarithm argument](Laguerre/BoundedPrimeLogarithms.lean) is unconditional. Its [four-fiber consequence](Laguerre/BoundedPrimeIrreducibility.lean) proves that a sufficiently large reducible specialization has indices `0≤i<j≤3` such that
$$
\operatorname{rad}((s+i)(s+j))<n^6,
\qquad
\log n<4096(r+2)\log(r+2),
\quad
r=\omega((s+i)(s+j)).
$$
In fact, the rank inequality holds for **every** such small-radical pair. Any fixed rank bound is therefore excluded eventually. The numerical inequality gives a necessary prime rank of order at least `log n/log log n`; it does not exclude the full varying-rank case.

The [small-prime refinement](Laguerre/SmallPrimeSupport.lean) shows that at most five prime divisors of the pair can be at least `n`. Writing `q` for the number strictly below `n`, the strengthened endpoint `exists_reducible_four_fiber_small_prime_rank` proves `log n<4096(q+7)log(q+7)`. The necessarily growing support is therefore among the smaller primes.

For each fixed `R`, [ArithmeticRankObstructions](Laguerre/ArithmeticRankObstructions.lean) gives one threshold `N(R)` such that bounding the prime rank of every eligible small-radical pair by `R` proves both arithmetic conclusions in odd degree. In degree `3 (mod 4)` it proves the full symmetric action. These criteria have no analytic premise; their thresholds depend on the prescribed rank bound.

### Exact denominators in the factor-degree argument

Let `f` be an actual proper monic rational factor, with degree `d`, and write `d/n=a/b` in lowest terms. When `log n≥10000` and `s≥n^(5/2)`, [FactorDegreeDenominator](Laguerre/FactorDegreeDenominator.lean) proves
$$
n<1200a(b-a)\left(\frac{\log(s+n)}{\log n}\right)^2,
\qquad
\gcd(d,n)^2<300n\left(\frac{\log(s+n)}{\log n}\right)^2.
$$
Thus a half-degree factor is impossible if `1200(log(s+n)/log n)^2≤n`. The proof retains the exact reduced denominator through the [packet-energy calculation](Laguerre/RationalDensityEnergy.lean).

### Integral simultaneous coordinates

The [actual nearby-node construction](Laguerre/NearbyIntegralLogarithms.lean) now retains one nonzero integer denominator `D` for all eight rows. Both `|D|` and the integer numerators satisfy the original coefficient bound. Passing from an integer-matrix estimate to these actual forms costs only `K+1`. The general rational-matrix conversion is also proved, with coefficient `33K+33` for `K≥0`.

### Full symmetric action in two degree classes

[PositiveDiscriminant](Laguerre/PositiveDiscriminant.lean) proves that Schur's discriminant is negative for every positive rational parameter when `n≡2` or `3 (mod 4)`. In these degrees, every alternating-containment result upgrades to the full symmetric action. The exported `exists_quarter_parameter_symmetric` gives this unconditionally in the fourth-root region. The unrestricted `uniform_symmetric_three_mod_four_from_prime` needs only the prime estimate in degree `3 (mod 4)`. More generally, `galois_image_dichotomy_of_containsAlternating` identifies the exact alternating or symmetric image from the discriminant square class.

### Independence modulo the small logarithms

For the actual nearby-node data, let `S` be the rational span of the cofactor and exceptional-prime logarithms. [NearbyQuotientRank](Laguerre/NearbyQuotientRank.lean) proves, uniformly for sufficiently large degree in `n≤log s≤n⁷`, that the reference logarithm and the eight extracted-root logarithms are linearly independent in `ℝ/S`. The proof uses the complete Baker–Wüstholz theorem at rank 25. [ArithmeticRankObstructions](Laguerre/ArithmeticRankObstructions.lean) constructs this data from every surviving actual root-block system. This excludes mixed dependencies involving a large base; the independent case still requires the simultaneous estimate.

### Uniform Appell trace separation

[PolynomialScaleSeparation](Laguerre/PolynomialScaleSeparation.lean) proves a uniform Cauchy-root bound for integral bivariate polynomials, including specializations whose degree drops. [AppellUniformScales](Laguerre/AppellUniformScales.lean) applies it separately to the two obstruction determinants. One degree threshold works for every integer scale `2≤c≤n^(1/3472)` outside the already proved finite exceptional set, and for every rational trace and proper rational degree parameter. This extends the previous result for each fixed scale and proves the numerical growing-scale separation needed by the manuscript.

[AppellReciprocity](Laguerre/AppellReciprocity.lean) proves the missing proper-trace bounds through `c↦c⁻¹` and root scaling. The proper traces have reciprocal weights `14` and `62`; their coefficient degrees are therefore at most those weights. [AppellParameterDegrees](Laguerre/AppellParameterDegrees.lean) gives the Sylvester bound `14·62+62·14=1736`, and [AppellBivariateDegrees](Laguerre/AppellBivariateDegrees.lean) transfers it to the correct variable order. Cauchy's bound then permits the exact exponent `1/(2·1736)=1/3472`. The convolution root-strip theorem and the full Appell irreducibility argument are separate remaining tasks.

[Proofs and precise scope of these additions](verification/ARITHMETIC_REFINEMENTS_2026-11-29.md)

## Build and verification

The project pins **Lean 4.33.1** and Mathlib commit **`0df444a360eaa60ab8c11dca51a86af692955474`**.

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache present, omit `--fetch-cache`. The script builds every project and vendored proof module in dependency order, checks the public theorem contracts, runs the transitive axiom audit, and independently recomputes the Appendix B Appell certificate. [GitHub Actions](.github/workflows/verify.yml) runs the same command. The large Baker–Wüstholz modules use a sequential build and a 4800 MB Lean memory allowance.

The audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

The [2026-11-29 audit](verification/AUDIT_2026-11-29.md) passed the complete build, independent contracts, all-declaration axiom audit, and Appendix B recomputation. It checked **17,673 declarations** across **511 imported modules**, with all 515 Lean source files unchanged during the final gate. The report distinguishes these local verification results from the live GitHub Actions status.

Inspect mathematical types as well as logical axioms:

```lean
import Laguerre
#check Laguerre.uniform_from_prime_and_integral
#check Laguerre.exists_reducible_four_fiber_growing_rank
#check Laguerre.factor_degree_gcd_bound
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.fixedEightRationalLogarithmEstimate_proved
```

[Verification details](verification/README.md) · [Full proof map](verification/PROOF_MAP.md) · [Root-measure proof](verification/ROOT_MEASURE_PROOF.md) · [Hermite-jet proof](verification/HERMITE_JET_PROOF.md) · [High-node factor constraints](verification/HIGH_NODE_FACTOR_PROOF.md) · [Baker–Wüstholz provenance](BakerWustholz/README.md) · [PNT provenance](PrimeNumberTheoremAnd/PROVENANCE.md) · [Jordan provenance](PrimeCycleJordan/PROVENANCE.md) · [Finite-group provenance](third_party/SocleProduct_PROVENANCE.md)
