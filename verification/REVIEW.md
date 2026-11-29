# Reading the manuscript alongside the Lean proofs

Khai-Hoan Nguyen-Dang, *Uniform irreducibility and Galois groups of generalized Laguerre polynomials*, Hexagon 2611.00087. Numbering follows the [author's revised manuscript](../paper/Generalized_Laguerre_Revised.tex). The manuscript source is preserved; the status descriptions below distinguish its mathematical claims from the results currently checked in Lean.

## Theorem 1.1: exact current boundary

The strongest unrestricted endpoint is
[`uniform_from_prime_and_integral`](../Laguerre/IntegralLogarithmConsequences.lean):

```lean
(hPrime : MatveevPrimeEstimate) {K : ℝ}
(hSL : IntegralNonsquareEightLogarithmEstimate K) :
  ∃ N : ℕ, UniformFrom N
```

`UniformFrom N` quantifies over **every** `n≥N` and **every** positive integral `s`. It asserts irreducibility of the actual rational polynomial `H n s` and containment of the alternating group in the image of its actual Galois action on the complex roots. No classification or Hermite interpolation assertion is a hypothesis of this endpoint.

The varying-rank prime estimate and the nonsquare eight-form estimate have not been proved in this repository. The fixed-eight rational single-form estimate is now proved from the complete checked Baker–Wüstholz development. They are known mathematical inputs whose formalization remains necessary; an axiom audit of this implication does not supply them. A complete effective, executable absolute cutoff is also not supplied. Consequently this is not yet a full unconditional formalization of Theorem 1.1 as stated in the paper.

The improvements are substantive:

- [ArithmeticRankObstructions](../Laguerre/ArithmeticRankObstructions.lean) now strengthens both possible exception classes in one unconditional theorem. A reducible member must have growing small-prime support. An irreducible member without alternating containment has an actual imaginary two-block system whose reference and eight extracted-root logarithms are independent modulo its small-logarithm span. The latter follows from the proved scalar Baker–Wüstholz theorem at rank 25; it excludes mixed dependencies but does not prove the remaining simultaneous estimate.

- The [2026-11-29 refinements](ARITHMETIC_REFINEMENTS_2026-11-29.md) prove an unconditional lower bound on the growing number of small prime divisors in a reducible four-fiber obstruction, exact reduced-denominator and gcd bounds for actual factor degrees, and the bounded common determinant that reduces the simultaneous input to integer coefficient matrices. They preserve the two remaining analytic premises explicitly.
- [PositiveDiscriminant](../Laguerre/PositiveDiscriminant.lean) proves negative discriminant for positive rational parameters in degrees `2` or `3 (mod 4)`. Every alternating-containment conclusion then gives the full symmetric action in these degrees; in the other degrees the actual image is determined by the discriminant square class once containment is known.

- [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) discharges the fixed-eight input with coefficient `2^128`. Primitive irreducible members and all odd-degree irreducible members eventually contain the alternating group without a logarithmic premise. The near-quadratic and unbounded upper arithmetic ranges are unconditional. `exists_arithmetic_counterexample_windows` places every possible remaining failure into the two precise windows described in the [repository overview](../README.md).
- [SquareSimultaneousLogarithms](../Laguerre/SquareSimultaneousLogarithms.lean) proves the square case by a determinant argument; only ranks 9–33 remain in the simultaneous input. [Proof note](FIXED_RANK_LOGARITHM_PROOF.md).
- The new [local factor constraints](HIGH_NODE_FACTOR_PROOF.md) include the full factorial valuation correction and an arbitrary-digit residue-gap criterion. They do not yet control the global exceptional-prime contribution.

- [RootModulusMain](../Laguerre/RootModulusMain.lean) proves the full root-modulus measure theorem, independently of the arithmetic inputs.
- [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) proves the concrete odd-jet rank and supplies bounded integral analytic jets. The actual imaginary two-block height bound is `log s<1000n⁶ log n`; no interpolation hypothesis remains. This coarser sixth-power bound fits the proved seventh-power nearby-node window. The manuscript's sharper fourth-power bound is not claimed by this construction.
- [PrimitiveTwoOrbitSmallSupport](../Laguerre/PrimitiveTwoOrbitSmallSupport.lean) proves the particular two-orbit group implication needed for the actual inertia packets. Its application and trimmed prime selection give a primitive height cap from the now-proved fixed-eight estimate, without a classification theorem.
- [QuarterRootParameterArithmetic](../Laguerre/QuarterRootParameterArithmetic.lean) enlarges the unconditional arithmetic region to **`log s≤n^(1/4)*log n/16`**, with the sharper exact cutoff `log(s+n)/log n≤(n/4800)^(1/4)` also proved. The existing Farey and tangent bounds supply irreducibility; a new coprime-width surplus supplies alternating containment. No logarithmic estimate or classification premise remains in this restricted theorem.
- [SubexponentialParameterArithmetic](../Laguerre/SubexponentialParameterArithmetic.lean) proves both arithmetic conclusions **unconditionally throughout `log s<n^(1/8)`**, with a single degree threshold independent of the parameter. Its counting theorem has a genuine surplus over the exact maximal-valuation deletion budget.
- [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) proves the unrestricted odd-degree result from the prime estimate alone. The simultaneous estimate is not needed in odd degree.

The older classifications and their family-specific exclusions remain as compatible alternative interfaces. The proposition `InnerSoclePrimitiveClassification` is still unformalized, but it is not a remaining premise of the strongest theorem. The [group and counting proof note](DOUBLE_TRANSITIVITY_ROUTE.md) explains the new route.

## Corollary 1.2: finite and effective exceptions

The fixed-degree reducibility estimate is proved exactly:

$$
 n\ge2,\quad s>0,\quad H_{n,s}\text{ reducible}
 \quad\Longrightarrow\quad
 s<\left\lfloor n^2/4\right\rfloor^n.
$$

[ExceptionalPairsSearch](../Laguerre/ExceptionalPairsSearch.lean) gives a terminating Boolean search for proper integral factors and an exact finite set of reducible positive parameters in each fixed degree. [ReducibleExceptions](../Laguerre/ReducibleExceptions.lean) assembles those rows below a supplied uniform cutoff. Conditional on Matveev's prime-logarithm estimate, it proves finiteness of all reducible positive integral pairs and existence of an exact finite list. It does not compute the cutoff or execute the enormous global search.

The full corollary also includes irreducible specializations whose Galois group does not contain the alternating group. [Effective](../Laguerre/Effective.lean) proves the relevant finite-group orbit and decomposition criteria and the finite-list assembly. The passage from places at infinity to effectively bounded integral points requires arithmetic Runge theory, which is not formalized here. Neither the complete Galois exception rows nor the final exceptional set have been enumerated.

## Theorem 1.3: complete root-modulus statement

[`root_modulus_theorem`](../Laguerre/RootModulusMain.lean) applies to any `n≥2` and any continuous map `α:(0,∞)→ℂ` satisfying the actual root equation. It proves existence and uniqueness of a finite positive measure `μ` on `[0,n−1]`, absolutely continuous with respect to interval Lebesgue measure, such that

$$
 |\alpha(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t).
$$

The same statement exposes a purely imaginary Hermite root `w` and the actual matching limit

$$
 \frac{\alpha(s)+s}{\sqrt{s}}\longrightarrow w,
 \qquad
 \mu([0,n-1])=\frac{n-1}{3}+\frac{(\operatorname{Im}w)^2}{6}.
$$

The internal Hermite polynomial has generating series `exp(Tz+z²/2)`. The theorem explicitly proves that `|Im w|` is a zero of Mathlib's probabilists' Hermite polynomial and that `α(s)=-s+w√s+O(1)`. The branch matching, bounded remainder, and mass use the same root. The theorem also proves smoothness of the excess, strict increase, strict concavity, and

$$
 (-1)^r\frac{d^{r+1}}{ds^{r+1}}\bigl(|\alpha(s)|-s\bigr)>0
 \qquad(r\ge0,\ s>0).
$$

The measure is constructed, not assumed. The proof checks the filled Cayley compactification, disk Schwarz formula, positive weighted pushforward, boundary-support vanishing, Jacobian null-preimage property, and singular-weight integrability by Fatou and dominated convergence. Uniqueness follows from all moments and polynomial approximation. [Complete analytic proof note](ROOT_MEASURE_PROOF.md).

[RootModulusDensity](../Laguerre/RootModulusDensity.lean) identifies the constructed measure with the explicit boundary-density candidate from [RootBoundaryDensity](../Laguerre/RootBoundaryDensity.lean). The exported `actualRootModulus_candidate_spec` proves that candidate's transform and exact mass. Its density is `Im(q(-t+i0))/(π*t)` on the support interval, with the value at zero irrelevant to Lebesgue measure. [RootModulusExactSupport](../Laguerre/RootModulusExactSupport.lean) proves the exact support `[0,n−1−j]` for the smaller conjugate label. The density is positive on every intervening open unit interval and vanishes past that endpoint. [RootOriginLabels](../Laguerre/RootOriginLabels.lean) proves the manuscript's near-origin phase labeling. [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) combines these results with the actual Hermite mass and the strict inequalities `Θ*s/(s+L)<‖α(s)‖−s<Θ`, with no measure or asymptotic premise.

## Corollary 1.4: the exponential Padé table

[PadeTable](../Laguerre/PadeTable.lean) defines the actual normalized numerator and denominator, proves their values at zero, exact degrees, and Taylor contact. [GaloisTransport](../Laguerre/GaloisTransport.lean) transports the actual root permutation images through nonzero scalar multiplication and reflection `X↦−X`.

`padeTable_uniform_from_prime_and_integral` inherits exactly the two narrowed remaining inputs of the unrestricted arithmetic theorem. The unconditional lower-range endpoint `padeTable_quarter_parameter_arithmetic` applies when `log(b+1)≤a^(1/4)*log a/16` for the numerator and `log(a+1)≤b^(1/4)*log b/16` for the denominator. The new `padeTable_near_quadratic_parameter_arithmetic` and `padeTable_high_parameter_arithmetic` also supply the near-quadratic and unbounded upper regions, using the same exact shifts. The retained endpoint `padeTable_subexponential_parameter_arithmetic` applies when `log(b+1)<a^(1/8)` for the numerator and `log(a+1)<b^(1/8)` for the denominator, after a common degree threshold. The retained odd-degree Padé endpoint needs Matveev alone. No parameter or normalization shift is suppressed.

## Other proved results and remaining applications

The detailed declaration map is in [PROOF_MAP](PROOF_MAP.md). In particular:

| Part of the paper | Checked content |
| --- | --- |
| Root geometry and Appendix A | Polynomial identities, gamma integral, real-root counts, strict annulus, strict partial centered trace, actual root continuation, ramified crossings, boundary ordering and sign, ray separation, global Hermite asymptotics, and the root-modulus theorem. |
| Fixed-degree arithmetic | Exact parameter cap, four-fiber trace/radical restriction, generic Eisenstein argument, and unconditional irreducibility in degrees three and four. |
| Padé and energy estimates | Exact Wronskian, nonzero factor resultant, tangent bound, prime-square obstruction, local packet occupations, actual factor/block projectors, global energy estimate, and quantitative Farey obstruction. |
| Local and finite-group arguments | Actual inertia root packets, prime-cycle Jordan theorem, coprime packet transitivity, pair-block exclusion, subpower block obstruction, many-block witness, real/imaginary quadratic block traces, and elementary two-orbit and small-support arguments. |
| Generic Galois group | Full symmetric action over the rational function field for every characteristic-zero base field and `n≥2`, and primitivity of the actual generic root extension. |
| Appendix B | Lean finite-field/resultant certificates and independent recomputation of all 28 printed residues modulo 479 and the two auxiliary resultant checks. |
| Two-scale Appell family | Actual coefficient and negative-fiber identities, finite exceptional scales, nonzero obstruction determinants, reciprocity and exact coefficient-degree bounds, and uniform rational four-fiber separation for all `2≤c≤n^(1/3472)` outside that set. The convolution strip and full irreducibility application remain unfinished. |
| Composita and Jacobian applications | Subdirect-product and sign-vector reductions and the relation to discriminant square classes are proved. The full compositum theorem and the Hodge, Tate, and Jacobian applications are not claimed as complete formalizations. |

The energy constants use proved elementary prime estimates and can differ from the manuscript's sharper intermediate constants. They preserve the inequalities needed by the formal arithmetic deductions. The fixed-polynomial, lcm-budget, small-power, and full eighth-root parameter statements are separate exact theorems; none is described as unrestricted uniformity.

## Primary references and proof trust

- [Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Corollary 2.3](https://www.mathnet.ru/eng/im314): source of the unrestricted rational linear-form premise.
- [Stewart, *On heights of multiplicatively dependent algebraic numbers*, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf): the precise simultaneous lower bound used by the remaining nearby-node input.
- [Hajir, *Algebraic properties of a family of generalized Laguerre polynomials*](https://arxiv.org/abs/math/0406307): fixed-parameter and small-degree context, distinct from uniformity in arbitrary growing parameters.
- [Burness–Guralnick](https://doi.org/10.1016/j.aim.2022.108778): reference for the retained classification-based route; not a premise of the strongest new endpoint.
- [Schomburg's account of Bochert's argument](https://arxiv.org/abs/2209.12049): source context for the elementary doubly transitive support proof; see [provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

The [verification guide](README.md) gives the pinned toolchain, full build, exact theorem contracts, transitive axiom audit, and independent finite calculations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The mathematical premises of conditional theorems remain visible in their types.
