# Reading the manuscript alongside the Lean proofs

Khai-Hoan Nguyen-Dang, *Uniform irreducibility and Galois groups of generalized Laguerre polynomials*, Hexagon 2611.00087. Numbering follows the [author's revised manuscript](../paper/Generalized_Laguerre_Revised.tex). The manuscript source is preserved; the status descriptions below distinguish its mathematical claims from the results currently checked in Lean.

## Theorem 1.1: exact current boundary

The simultaneous-logarithm step is now proved. The unconditional theorem
[`exists_containsAlternating_of_irreducible`](../Laguerre/MultiformGaloisConsequences.lean) states

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ))
```

Its threshold is independent of the positive integral parameter. The conclusion concerns the actual Galois action on the complex roots. It applies in every sufficiently large degree, of either parity, and `exists_symmetric_of_irreducible` strengthens the conclusion to the full symmetric action in degrees `2` or `3 (mod 4)`.

The unrestricted arithmetic existence statement is now proved in
[TheoremOneOne](../Laguerre/TheoremOneOne.lean):

```lean
theorem theorem_one_one : ∃ N : ℕ, UniformFrom N
```

`theorem_one_one_explicit` writes the actual irreducibility and alternating-group inclusion directly. The proof invokes the unconditional varying-rank scalar theorem in [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean), whose absolute exponential-rank constant and fourth-power logarithmic budget suffice. The current proof supplies its [natural majorant](../Laguerre/ScalarNaturalCoefficient.lean) to [EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean), with a closed large-parameter cutoff, and combines it with the proved small-parameter result. No logarithmic, classification, interpolation, or proposed cycle is left as a theorem parameter. The older `uniform_from_prime`, `uniform_from_exponential_prime`, and two-input endpoints remain compatible assembly lemmas with their original hypotheses.

### The uniform existence statement and effective computability

The manuscript explicitly says that the degree cutoff is effectively computable. `UniformFrom N` asserts both arithmetic conclusions for **every** `n≥N` and **every** positive integral `s`. A theorem `∃ N, UniformFrom N` formalizes that uniform existence assertion. The current development proves the uniform arithmetic existence statement, but does not extract a numerical cutoff or give a formal computability theorem for it. The effective-computability clause still requires a separate account of all eventual thresholds. It should not be silently inferred from a classical existential theorem or an axiom audit. The [quantitative extraction review](EFFECTIVE_CUTOFF_STATUS.md) traces the actual dependencies and distinguishes elementary threshold calculations from the substantial numerical prime-distribution task.

### Completed ingredients and stronger unconditional ranges

The quantitative continuation gives the scalar coefficient `2^65 * 50000^4`, explicit prime-product and nearby-height constants, the natural multiform recursion at rank 33, and closed cutoffs for both elementary Galois windows. The actual main proof uses these constructions. The remaining top-level numerical witnesses are the small-parameter threshold and the three structural Galois thresholds identified in the [cutoff review](EFFECTIVE_CUTOFF_STATUS.md).

- [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean) proves the varying-rank scalar bound with absolute constant `C` and logarithmic power 4. The pure torus construction retains the exact binomial equation count, uses multiquadratic separation at half-integers, and halves torus degrees until a nonzero constant would vanish. [Detailed proof](SCALAR_LOGARITHM_PROOF.md).
- [MultiformRankReduction](../Laguerre/MultiformRankReduction.lean) proves the positive-rational multiform estimate with height factor `Ω^(1/t)` and logarithmic exponent `4r`, for every `1≤t≤r`. The finite rank range 9–33 gives `WeakIntegralEightLogarithmEstimate C 132` for one absolute `C>0`. Its proof constructs a Siegel auxiliary polynomial, propagates mixed vanishing analytically, applies the generic algebraic zero estimate, and descends through a bounded character system. Square systems and unbalanced heights are handled explicitly.
- [WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) applies that weaker logarithmic factor to the actual nearby-node data and excludes the entire surviving imaginary two-block window. The sharper literal Loxton/Stewart proposition remains an optional historical interface; its exact numerical form is not asserted by the new theorem.
- [SquareRootArithmetic](../Laguerre/SquareRootArithmetic.lean) proves both arithmetic conclusions for `log s≤sqrt n*log n/5000`, and at the sharper exact cutoff `4915200*(log(s+n)/log n)^2≤n`. The denominator-sensitive Farey argument improves the earlier fourth-root region.
- [MultiformGaloisConsequences](../Laguerre/MultiformGaloisConsequences.lean) combines the unconditional Galois implication with the elementary reducible-parameter cap. Both conclusions therefore hold when `2n log n≤log s`, in every sufficiently large degree of either parity. The retained counterexample-window theorem confines a hypothetical exception to reducibility in `sqrt n*log n/5000<log s<2n log n`; the completed scalar argument now excludes this last interval beyond one common threshold.
- [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) supplies the fixed-eight rational estimate with coefficient `2^128` from the complete checked Baker–Wüstholz proof. The prime-rank and quotient-independence results in [ArithmeticRankObstructions](../Laguerre/ArithmeticRankObstructions.lean) remain proved refinements; their former imaginary two-block alternative is now impossible above a common threshold.
- [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) proves the odd-jet rank and constructs bounded integral analytic jets. The actual imaginary block-height bound is `log s<1000n⁶ log n`. The manuscript's sharper fourth-power intermediate bound is not claimed, because the proved sixth-power bound already suffices.
- [PositiveDiscriminant](../Laguerre/PositiveDiscriminant.lean) proves negative discriminant in degrees `2` or `3 (mod 4)` for every positive rational parameter. Once alternating containment is known, the discriminant square class determines the exact alternating or symmetric image.
- [RootModulusMain](../Laguerre/RootModulusMain.lean) proves the full root-modulus measure theorem independently of the arithmetic inputs.

The retained classification interfaces and their family-specific exclusions are compatible alternatives. `InnerSoclePrimitiveClassification` and the sharper historical logarithmic propositions are not assumptions of the current all-parameter Galois result. The [group proof note](DOUBLE_TRANSITIVITY_ROUTE.md) and [logarithmic review](LOGARITHMIC_INPUT_REVIEW.md) explain the distinction.

## Corollary 1.2: finite and effective exceptions

The fixed-degree reducibility estimate is proved exactly:

$$
 n\ge2,\quad s>0,\quad H_{n,s}\text{ reducible}
 \quad\Longrightarrow\quad
 s<\left\lfloor n^2/4\right\rfloor^n.
$$

[ExceptionalPairsSearch](../Laguerre/ExceptionalPairsSearch.lean) gives a terminating Boolean search for proper integral factors and an exact finite set of reducible positive parameters in each fixed degree. [ReducibleExceptions](../Laguerre/ReducibleExceptions.lean) assembles those rows below a supplied uniform cutoff. [TheoremOneOne](../Laguerre/TheoremOneOne.lean) now supplies uniform irreducibility internally: `reducible_pairs_finite` proves finiteness of all reducible positive integral pairs without an analytic premise, and `exists_exact_reducible_pairs` gives an existential cutoff at which the bounded search is exactly the full reducible-pair set. It does not compute that cutoff or execute the enormous global search.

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

[`padeTable_uniform_proved`](../Laguerre/TheoremOneOne.lean) is unconditional for both actual normalized polynomials, with one degree threshold uniform in the other table index. The retained prime-only and two-input corollaries still have their original hypotheses, but those assembly interfaces no longer describe the proof boundary. The unconditional lower-range endpoint `padeTable_quarter_parameter_arithmetic` applies when `log(b+1)≤a^(1/4)*log a/16` for the numerator and `log(a+1)≤b^(1/4)*log b/16` for the denominator. The new `padeTable_near_quadratic_parameter_arithmetic` and `padeTable_high_parameter_arithmetic` also supply the near-quadratic and unbounded upper regions, using the same exact shifts. The retained endpoint `padeTable_subexponential_parameter_arithmetic` applies when `log(b+1)<a^(1/8)` for the numerator and `log(a+1)<b^(1/8)` for the denominator, after a common degree threshold. The current unconditional endpoint applies in every sufficiently large degree, of either parity. The earlier odd-degree specialization remains available. No parameter or normalization shift is suppressed.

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
- [Stewart, *On heights of multiplicatively dependent algebraic numbers*, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf): source for the sharper historical simultaneous interface. The current application uses the independently proved weaker logarithmic exponent in `MultiformRankReduction`.
- [Hajir, *Algebraic properties of a family of generalized Laguerre polynomials*](https://arxiv.org/abs/math/0406307): fixed-parameter and small-degree context, distinct from uniformity in arbitrary growing parameters.
- [Burness–Guralnick](https://doi.org/10.1016/j.aim.2022.108778): reference for the retained classification-based route; not a premise of the strongest new endpoint.
- [Schomburg's account of Bochert's argument](https://arxiv.org/abs/2209.12049): source context for the elementary doubly transitive support proof; see [provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

The [verification guide](README.md) gives the pinned toolchain, full build, exact theorem contracts, transitive axiom audit, and independent finite calculations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The mathematical premises of conditional theorems remain visible in their types.
