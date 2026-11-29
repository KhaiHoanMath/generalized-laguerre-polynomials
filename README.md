# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean proofs and verification programs for the paper by **Khai-Hoan Nguyen-Dang**. The family is

$$
H_{n,s}(X)=\sum_{k=0}^{n}\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) · [Public preprint](https://hexagonmath.org/pdf/2611.00087v1) · [Verification guide](verification/README.md) · [Detailed proof map](verification/PROOF_MAP.md)

**Theorem 1.1 is proved in Lean, including its effective absolute cutoff.** The computable natural-number definition `theoremOneOneCutoff` works for every positive integral parameter. The theorem supplies rational irreducibility and containment of the alternating group in the actual Galois permutation action, with no additional analytic, logarithmic-form, or classification hypothesis.

**Theorem 1.3 is proved for every degree `n ≥ 2` and every continuous actual root branch.** Its representing measure, uniqueness, exact Hermite mass, explicit density, branch-dependent support, and strict derivative signs are constructed without an additional analytic premise.

## Main results

Names below are in namespace `Laguerre`, unless shown otherwise. Their exact Lean types specify the quantifiers and hypotheses.

| Manuscript result | Public Lean declaration | Current scope |
| --- | --- | --- |
| Theorem 1.1: effective uniform arithmetic | [`theorem_one_one_effective`, `theorem_one_one_effective_explicit`](Laguerre/TheoremOneOne.lean) | Complete, at the computable absolute cutoff `theoremOneOneCutoff` |
| Theorem 1.1: existential form | [`theorem_one_one`, `theorem_one_one_explicit`](Laguerre/TheoremOneOne.lean) | The same cutoff supplies the existential witness; existing interfaces are preserved |
| Galois implication from irreducibility | [`exists_containsAlternating_of_irreducible`](Laguerre/MultiformGaloisConsequences.lean) | Unconditional, with one degree threshold for every positive integral parameter |
| Corollary 1.2: reducibility part | [`effectiveReduciblePairs`, `mem_effectiveReduciblePairs`, `reducible_pairs_finite`](Laguerre/TheoremOneOne.lean) | A computable finite set contains exactly all reducible positive integral pairs; the enormous search has not been executed |
| Corollary 1.2: full Galois-exception set | [Unconditional finite-group reduction](Laguerre/EffectiveRungeGroups.lean) | The finite-group orbit criterion is proved for every degree at least five; arithmetic specialization, Runge bounds, and exact computable Galois-exception rows remain unfinished |
| Theorem 1.3: root modulus | [`root_modulus_theorem`](Laguerre/RootModulusMain.lean), [`OrderedRootLogFamily.sharp_root_modulus_theorem`](Laguerre/RootModulusSharpMain.lean) | Complete representation, uniqueness, density, exact support, Hermite mass, and derivative signs |
| Corollary 1.4: exponential Padé table | [`padeTable_uniform_effective`](Laguerre/TheoremOneOne.lean) | Both actual normalized polynomials, with the same computable degree cutoff, uniformly in the other table index |
| Degrees `2` or `3 (mod 4)` | [`uniform_symmetric_mod_four_effective`](Laguerre/TheoremOneOne.lean) | The actual Galois image is the full symmetric group at the same cutoff |
| Degrees one through four | [`arithmetic_degree_le_four`, `symmetric_image_degree_two_or_three`](Laguerre/LowDegreeArithmetic.lean) | Both arithmetic conclusions for every positive integral parameter; full symmetric image in degrees two and three |
| Exact quartic Galois group | [`quartic_galois_image_eq_alternating_iff_pell`](Laguerre/LowDegreeArithmetic.lean) | The image is alternating exactly when `(s+1)^2 = 3*u^2+1` for a natural number `u`; otherwise it is symmetric |
| Generic Galois group | [`generic_splittingField_galois_image_eq_top`](Laguerre/GenericGalois.lean) | Full symmetric action over every characteristic-zero rational function field, for `n ≥ 2` |
| Two-scale Appell application | [`Appell.eventually_four_fibers_explicit_scale`](Laguerre/AppellUniformScales.lean) | Uniform rational trace separation for nonexceptional scales `2 ≤ c ≤ n^(1/3472)`; full Appell irreducibility remains unfinished |
| Trimmed-exponential local arithmetic | [`node_discriminant_valuation`](Laguerre/TrimmedDiscriminant.lean), [`exists_inertia_prime_cycle`](Laguerre/TrimmedInertia.lean) | Separability, exact discriminant valuation, prime-width inertia cycles, and alternating/symmetric criteria with explicit node hypotheses; the full uniform parameter-window application remains unfinished |

## Theorem 1.1: exact statement and cutoff

The public cutoff and theorem are:

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

The independently checked expanded statement is:

```lean
∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

In particular, the same bound works when `s` grows arbitrarily with `n`. The cutoff is a closed natural expression, using arithmetic, powers, factorials, maxima, and finite recursions. Its definition contains no chosen eventual threshold or real ceiling. The proofs use the standard classical axioms listed below.

Write `T = 2000000`. The final expression is

$$
N=\max\{N_i(T),N_p(T),N_a(T)\},
$$

where `uniformIrreducibilityCutoff`, `primitiveCutoff`, and `primitiveAlternatingCutoff` define the three terms. The [cutoff proof note](verification/EFFECTIVE_CUTOFF_STATUS.md) gives their constituent formulas and exact declaration names. The expression is extremely coarse; the decimal value and the associated global reducibility search have not been evaluated.

## What the arithmetic proof uses

| Stage | Proved input and role |
| --- | --- |
| Explicit prime distribution | [`ExplicitPNT.theta_error`](Laguerre/ExplicitChebyshev.lean) proves `\|θ(x) - x\| ≤ 5*x/(log x)^2` for every real `x ≥ exp 2000000`, for Mathlib's actual Chebyshev function. The proof combines a smoothed explicit formula, a proved zero-free region, complete zero-tail bounds, rational exponential budgets, and desmoothing. |
| Uniform irreducibility | The [scalar estimate](Laguerre/SlabScalarEstimate.lean), [natural coefficient](Laguerre/ScalarNaturalCoefficient.lean), [height bounds](Laguerre/EffectivePrimeHeights.lean), and [large-parameter argument](Laguerre/EffectiveLargeParameter.lean) combine with [explicit small-parameter irreducibility](Laguerre/EffectiveSmallParameter.lean). Its small-parameter cutoff is exactly `3^50000002`. [EffectiveIrreducibilityFromTheta](Laguerre/EffectiveIrreducibilityFromTheta.lean) joins the ranges using the factor-degree and Farey arguments. |
| Primitivity | [Explicit prime counts](Laguerre/EffectivePrimeCounting.lean) and [block reductions](Laguerre/EffectiveBlockReduction.lean) reduce a hypothetical block to an [imaginary quadratic block](Laguerre/EffectiveImaginaryWindow.lean) with `n*sqrt n < log s < 1000*n^6*log n`. The [proved simultaneous bound](Laguerre/ExplicitMultiformCoefficient.lean) excludes the actual nearby-node witness throughout this window. [EffectivePrimitivity](Laguerre/EffectivePrimitivity.lean) supplies the specified cutoff. |
| Alternating containment | [EffectivePrimitiveGalois](Laguerre/EffectivePrimitiveGalois.lean) bounds a primitive exceptional action by `log s ≤ (log n)^10`. Explicit [polynomial](Laguerre/EffectivePolynomialOddNodes.lean), [semiprime-width](Laguerre/EffectiveSemiprimeWidths.lean), and [polylogarithmic](Laguerre/EffectivePrimitivePolylog.lean) arguments give double transitivity, followed by [small-support](Laguerre/EffectiveSmallSupport.lean) alternating containment. |
| Assembly | [EffectiveTheoremOneOne](Laguerre/EffectiveTheoremOneOne.lean) combines the three natural cutoffs. [TheoremOneOne](Laguerre/TheoremOneOne.lean) supplies the actual numerical prime certificate and exports the complete theorem and its corollaries. |

The scalar coefficient is `2^65 * 50000^4`, with logarithmic exponent `4`. The [scalar proof note](verification/SCALAR_LOGARITHM_PROOF.md) explains the thin-slab count, torus auxiliary polynomial, integer and half-integer extrapolation, multiquadratic norm estimate, and Kummer parity descent.

The [multiform theorem](Laguerre/MultiformRankReduction.lean) proves, for every `1 ≤ t ≤ r`, a lower bound of the form

$$
\max_i|\Lambda_i|>
\exp\!\left(-C_{r,t}\,\Omega^{1/t}
  \bigl(\log(B\Omega)\bigr)^{4r}\right).
$$

The [natural recurrence](Laguerre/ExplicitMultiformCoefficient.lean) supplies `multiformCoefficientNat 33` for the eight-form application, with logarithmic exponent `132`. The fixed-eight rational coefficient `2^128` comes from the checked [Baker–Wüstholz development](BakerWustholz/README.md). The sharper historical Matveev and Loxton/Stewart signatures and classification-based routes remain optional interfaces with their original hypotheses.

The explicit prime proof uses **635 selected source modules** from David Sanftenberg's [RiemannGaussian](https://github.com/dbsanfte/RiemannGaussian/tree/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6), pinned and adapted to this project's toolchain. Nine separately named [coarse analytic modules](Laguerre/CoarsePNT/ZeroMass.lean) prove the sufficient bound `∑ mρ/|ρ|² < 1/16` and apply the classical three-frequency zero-free estimate. The selected dependency graph therefore needs no finite low-zero certificate or high-frequency division certificate. The [upstream provenance](third_party/ExplicitPNT/PROVENANCE.md), [coarse-adapter record](third_party/ExplicitPNT/coarse-adapters/README.md), and [Chebyshev-adapter record](third_party/ExplicitPNT/CHEBYSHEV_ADAPTER.md) give source hashes, exact changes, licenses, and the selected import graph. All imported mathematical proofs are checked locally; the main theorem has no RH or unproved numerical-certificate hypothesis.

## Exact arithmetic in the small degrees

[`LowDegreeArithmetic`](Laguerre/LowDegreeArithmetic.lean) proves both arithmetic conclusions for every `1 ≤ n ≤ 4` and every positive integral `s`, with no cutoff. Degrees two and three have the full symmetric Galois image. In degree four,

$$
G_{4,s}=A_4
\quad\Longleftrightarrow\quad
\exists u\in\mathbb N,\ (s+1)^2-3u^2=1;
$$

all other positive integral parameters give `S₄`. The proof uses the exact discriminant factorization

$$
\Delta_{4,s}=(96s(s+1))^2\,3s(s+2)
$$

and the already proved quartic irreducibility and alternating containment. Consequently, every positive integral exception to irreducibility or alternating containment has degree at least five.

## Further proved results

The [detailed proof map](verification/PROOF_MAP.md) records the exact declarations for root geometry, local inertia, prime-cycle Jordan, fixed-degree arithmetic, discriminants, normalized Padé identities, energy estimates, and the complete root-modulus theorem. Earlier square-root, fourth-root, fixed-polynomial, near-quadratic, and high-parameter arithmetic theorems remain available.

The Appell trace-separation proof includes reciprocal weights `14,62`, the resultant degree bound `1736`, and the exact growing-scale exponent `1/3472`. Its convolution root-strip and full irreducibility applications remain separate tasks. The [manuscript review](verification/REVIEW.md) distinguishes those tasks and the fixed-degree Runge work from the completed Theorem 1.1.

The [trimmed-exponential node theorem](Laguerre/TrimmedNodes.lean) proves the exact reduction `E(n,u) = X^N E(n-N,0)` for `N ≤ n`, modulo any divisor of `u+N`. For primes `p > n`, the residual factor is separable, has degree `n-N` and nonzero factorial constant, and is coprime to `X^N`. Every actual integer coefficient below degree `N` has valuation `e = v_p(u+N)`; the coefficients from `N` through `n` have valuation zero. For `1 ≤ N ≤ n`, [TrimmedNewton](Laguerre/TrimmedNewton.lean) proves the weighted Gauss endpoints and the resulting monic integral factor-degree restrictions. In particular, if `gcd(N,e)=1`, every such factor degree `d` satisfies `d ≤ n-N` or `N ≤ d`.

[TrimmedSeparable](Laguerre/TrimmedSeparable.lean) proves separability from these node conditions, and [TrimmedDiscriminant](Laguerre/TrimmedDiscriminant.lean) proves the exact formula `v_p(Disc E(n,u)) = e*(N-1)`. [TrimmedInertia](Laguerre/TrimmedInertia.lean) constructs an actual inertia `N`-cycle when `N` is prime and `N` does not divide `e`, with support equal to the root packet. An irreducible polynomial with such a prime width satisfying `n < 2*N` and `N+3 ≤ n` has alternating containment. A separate even-width node of odd height gives a nonsquare discriminant and hence the full symmetric image. The [review](verification/REVIEW.md#trimmed-exponentials-exact-local-scope) states the hypotheses and the remaining composite-width tame-inertia and uniform parameter-window tasks.

## Build and verification

The project pins **Lean 4.33.1** and Mathlib commit **`0df444a360eaa60ab8c11dca51a86af692955474`**.

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache present, omit `--fetch-cache`. The script checks source and audit coverage, validates every project and vendored module and both entry points through ordinary Lake source/dependency traces, rebuilds stale modules sequentially, checks the public theorem contracts, audits transitive axiom dependencies, and recomputes the Appendix B Appell certificate. [GitHub Actions](.github/workflows/verify.yml) runs the same command. Large proof libraries use sequential checking with the documented memory allowances. The [build helper](verification/build_modules.py) requires every target to be current before any public contract or axiom audit is run; it creates no substitute build traces.

The audit permits only **`propext`, `Classical.choice`, and `Quot.sound`**. The [effective Theorem 1.1 audit](verification/AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md) records the completed verification of the final snapshot: **33918 declarations** across **1266 local proof modules**, with all **1268 Lean proof and verification files** unchanged during the final check. The report distinguishes the full sequential verification of the effective theorem from the final incremental verification after adding the small-degree and finite-group corollaries. The [source fingerprints](verification/EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256) identify the checked snapshot. The preceding [uniform-existence](verification/AUDIT_2026-11-29_THEOREM_ONE_ONE.md) and [component-cutoff](verification/AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md) reports retain their historical snapshots.

```lean
import Laguerre
#check Laguerre.theoremOneOneCutoff
#check Laguerre.theorem_one_one_effective_explicit
#print axioms Laguerre.theorem_one_one_effective
#check Laguerre.padeTable_uniform_effective
#check Laguerre.mem_effectiveReduciblePairs
#check Laguerre.arithmetic_degree_le_four
#check Laguerre.quartic_galois_image_eq_alternating_iff_pell
#print axioms Laguerre.root_modulus_theorem
```

[Verification guide](verification/README.md) · [Proof map](verification/PROOF_MAP.md) · [Explicit cutoff](verification/EFFECTIVE_CUTOFF_STATUS.md) · [Root-measure proof](verification/ROOT_MEASURE_PROOF.md) · [Logarithmic proofs and provenance](verification/LOGARITHMIC_INPUT_REVIEW.md) · [Baker–Wüstholz provenance](BakerWustholz/README.md) · [Explicit PNT provenance](third_party/ExplicitPNT/PROVENANCE.md) · [Earlier PNT provenance](PrimeNumberTheoremAnd/PROVENANCE.md) · [Jordan provenance](PrimeCycleJordan/PROVENANCE.md)
