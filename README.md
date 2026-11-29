# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean proofs and verification programs for the paper by **Khai-Hoan Nguyen-Dang**. The family is

$$
H_{n,s}(X)=\sum_{k=0}^{n}\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) · [Public preprint](https://hexagonmath.org/pdf/2611.00087v1) · [Verification guide](verification/README.md) · [Detailed proof map](verification/PROOF_MAP.md)

**The uniform arithmetic conclusion of Theorem 1.1 is proved in Lean.** One absolute degree threshold works for every positive integral parameter, with no remaining logarithmic-form or classification hypothesis. The proof supplies `∃ N, UniformFrom N`; the paper's additional effective-computability clause for the cutoff and the complete exceptional-pair enumeration remain separate unfinished parts.

**Theorem 1.3 is proved for every degree `n≥2` and every continuous actual root branch.** Its representing measure, uniqueness, exact Hermite mass, explicit density, branch-dependent support, and strict derivative signs are constructed without an additional analytic premise.

## Main results

Names below are in namespace `Laguerre`, unless shown otherwise. Their exact Lean types specify the quantifiers and hypotheses.

| Manuscript result | Public Lean declaration | Current scope |
| --- | --- | --- |
| Theorem 1.1: uniform arithmetic | [`theorem_one_one`, `theorem_one_one_explicit`](Laguerre/TheoremOneOne.lean) | Unconditional uniform irreducibility and actual alternating containment; existential cutoff |
| Theorem 1.1: Galois implication | [`exists_containsAlternating_of_irreducible`](Laguerre/MultiformGaloisConsequences.lean) | Unconditional, one degree threshold for every positive integral parameter |
| Theorem 1.1: unconditional lower and upper regions | [`exists_square_root_parameter_arithmetic`](Laguerre/SquareRootArithmetic.lean), [`exists_arithmetic_of_log_ge_twice_degree`](Laguerre/MultiformGaloisConsequences.lean) | Both irreducibility and alternating containment on the regions below |
| Corollary 1.2: reducibility part | [`reducible_pairs_finite`, `exists_exact_reducible_pairs`](Laguerre/TheoremOneOne.lean) | Unconditional finiteness and existence of an exact finite reducibility list; extracted cutoff and full Galois-exception enumeration unfinished |
| Theorem 1.3: root modulus | [`root_modulus_theorem`](Laguerre/RootModulusMain.lean), [`OrderedRootLogFamily.sharp_root_modulus_theorem`](Laguerre/RootModulusSharpMain.lean) | Complete representation, uniqueness, density, exact support, Hermite mass, and derivative signs |
| Corollary 1.4: exponential Padé table | [`padeTable_uniform_proved`](Laguerre/TheoremOneOne.lean) | Unconditional for both actual normalized polynomials, uniformly in the other table index |
| Generic Galois group | [`generic_splittingField_galois_image_eq_top`](Laguerre/GenericGalois.lean) | Full symmetric action over every characteristic-zero rational function field, for `n≥2` |
| Two-scale Appell application | [`Appell.eventually_four_fibers_explicit_scale`](Laguerre/AppellUniformScales.lean) | Uniform rational trace separation for nonexceptional scales `2≤c≤n^(1/3472)`; full Appell irreducibility unfinished |

`ContainsAlternating` concerns the image of the **actual Galois action on the complex roots**. `UniformFrom N` quantifies over every `n≥N` and every positive integral `s`.

## Theorem 1.1: exact statement and effectivity

The public theorem has no mathematical premise:

```lean
theorem theorem_one_one : ∃ N : ℕ, UniformFrom N
```

The independently exposed `theorem_one_one_explicit` writes out the conclusion:

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The varying-rank [scalar logarithm theorem](Laguerre/SlabScalarEstimate.lean) is now supplied internally. For an absolute constant `C`, distinct primes, `B≥1`, integral coefficients `|b_i|≤B`, and a nonzero form, it proves

$$
\log\left|\sum_i b_i\log p_i\right|
>-C^r\left(\prod_i\log p_i\right)
\left(1+\log B+\sum_i\log p_i\right)^4.
$$

The [scalar proof note](verification/SCALAR_LOGARITHM_PROOF.md) explains the thin-slab count, pure torus auxiliary polynomial, actual integer and half-integer extrapolation, multiquadratic norm bound, Kummer parity descent, and terminal constant contradiction. The [natural coefficient](Laguerre/ScalarNaturalCoefficient.lean) `2^65 * 50000^4` supplies the estimate on the current main proof path. [Explicit prime-product and nearby-height bounds](Laguerre/EffectivePrimeHeights.lean) give the [large-parameter cutoff](Laguerre/EffectiveLargeParameter.lean) `max 2 ((11 + D)^16)`, where `D` is a specified natural expression. Only the proved small-parameter threshold remains existential in the irreducibility assembly. The sharper historical `MatveevPrimeEstimate` constant is not asserted or needed.

The paper explicitly asserts an **effectively computable** degree cutoff. The theorem above formalizes the uniform arithmetic existence statement. It does not by itself provide an extracted numerical cutoff or a formal computability result for that cutoff. The [cutoff review](verification/EFFECTIVE_CUTOFF_STATUS.md) identifies the precise extraction work, especially the prime-distribution constants currently hidden behind eventual estimates. The separate Runge and enumeration tasks for the full Corollary 1.2 are recorded in the [manuscript review](verification/REVIEW.md).

## Completed simultaneous bound and unconditional regions

[MultiformRankReduction](Laguerre/MultiformRankReduction.lean) proves, for every `1≤t≤r`, a bound of the form

$$
\max_i|\Lambda_i|>
\exp\!\left(-C_{r,t}\,\Omega^{1/t}\bigl(\log(B\Omega)\bigr)^{4r}\right)
$$

for independent integer form rows in independent logarithms of positive rational numbers, with the explicit height hypotheses in `RationalLogSystem`. The [natural recursion](Laguerre/ExplicitMultiformCoefficient.lean) `multiformCoefficientNat` supplies the concrete coefficient `multiformCoefficientNat 33` for the eight-form application at ranks 9–33, with logarithmic exponent **132**. This logarithmic factor suffices for the actual nearby-node window and removes the imaginary two-block obstruction. [EffectiveNearbyWindow](Laguerre/EffectiveNearbyWindow.lean) replaces both elementary window eventualities by closed natural thresholds; the primitive-action, block-obstruction, and node-witness starting degrees remain the structural extraction tasks. The sharper historical Loxton/Stewart signatures remain available as optional interfaces; the new proof does not assert their exact constants or logarithmic exponents.

For sufficiently large degree, both arithmetic conclusions hold unconditionally when

| Region | Parameter condition |
| --- | --- |
| Lower | `log s ≤ sqrt n * log n / 5000`; the exact stronger cutoff is `4915200*(log(s+n)/log n)^2 ≤ n` |
| Upper | `2n log n ≤ log s` |

These quantitative restricted theorems remain available independently of the unrestricted existence theorem. The earlier counterexample-window theorem confines a hypothetical failure to a reducible member between the two bounds; the completed scalar argument now excludes that possibility beyond a common threshold. In degrees `2` or `3 (mod 4)`, [`uniform_symmetric_mod_four`](Laguerre/TheoremOneOne.lean) gives the full symmetric action for every positive integral parameter above one threshold, using the proved [negative discriminant](Laguerre/PositiveDiscriminant.lean). The earlier fourth-root, fixed-polynomial, near-quadratic, and high-parameter endpoints remain compatible theorems.

## Further proved results

The [detailed proof map](verification/PROOF_MAP.md) records the exact declarations and their dependencies. These include growing small-prime support in a reducible four-fiber obstruction, reduced-denominator and gcd bounds for actual factor degrees, exact integral logarithmic coordinates, and the earlier quotient-independence refinements. The imaginary two-block alternative in those retained obstruction theorems is now excluded by the completed simultaneous argument.

The Appell trace-separation proof includes the reciprocal weights `14,62`, the resultant degree bound `1736`, and the exact growing-scale exponent `1/3472`. Its convolution root-strip and full irreducibility applications remain separate tasks. See the [arithmetic refinement note](verification/ARITHMETIC_REFINEMENTS_2026-11-29.md) for that earlier stage of the development.

## Build and verification

The project pins **Lean 4.33.1** and Mathlib commit **`0df444a360eaa60ab8c11dca51a86af692955474`**.

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache present, omit `--fetch-cache`. The script builds all project and vendored proof modules, checks independent public theorem contracts, audits transitive axiom dependencies, and recomputes the Appendix B Appell certificate. [GitHub Actions](.github/workflows/verify.yml) runs the same command. The large Baker–Wüstholz modules build sequentially with a 4800 MB Lean memory allowance.

The audit permits only `propext`, `Classical.choice`, and `Quot.sound`. Explicit hypotheses must also be inspected: an axiom audit does not prove a theorem parameter. The [quantitative continuation audit](verification/AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md) records the latest complete successful gate: **19,148 declarations** across **595 imported project and vendored modules**, all public contracts, and the independent finite certificate. All **599 Lean files** remained unchanged; their [source fingerprints](verification/EFFECTIVE_COMPONENTS_SOURCES.sha256) identify the checked snapshot. The preceding [Theorem 1.1 audit](verification/AUDIT_2026-11-29_THEOREM_ONE_ONE.md) remains available as a historical record.

```lean
import Laguerre
#check Laguerre.Multiform.exists_weak_integral_eight_logarithm_estimate
#check Laguerre.exists_containsAlternating_of_irreducible
#check Laguerre.theorem_one_one
#print axioms Laguerre.theorem_one_one
#check Laguerre.padeTable_uniform_proved
#check Laguerre.exists_square_root_parameter_arithmetic
#print axioms Laguerre.root_modulus_theorem
```

[Verification guide](verification/README.md) · [Proof map](verification/PROOF_MAP.md) · [Root-measure proof](verification/ROOT_MEASURE_PROOF.md) · [Logarithmic inputs and provenance](verification/LOGARITHMIC_INPUT_REVIEW.md) · [Baker–Wüstholz provenance](BakerWustholz/README.md) · [PNT provenance](PrimeNumberTheoremAnd/PROVENANCE.md) · [Jordan provenance](PrimeCycleJordan/PROVENANCE.md)
