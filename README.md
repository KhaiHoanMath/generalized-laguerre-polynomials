# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

A Lean formalization accompanying the paper by **Khai-Hoan Nguyen-Dang**.
The monic polynomial family is

$$
H_{n,s}(X)=\sum_{k=0}^{n}\binom nk(s)_kX^{n-k},
\qquad (s)_0=1,\quad (s)_k=s(s+1)\cdots(s+k-1)\quad(k\ge1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) ·
[Public preprint](https://hexagonmath.org/pdf/2611.00087v1) ·
[Verification guide](verification/README.md) ·
[Proof map](verification/PROOF_MAP.md)

**Theorem 1.1 has a complete Lean proof with a computable absolute cutoff.**
The same cutoff gives irreducibility over `ℚ` and alternating containment in
its actual Galois action for every positive integral parameter. Theorem 1.3,
including the root-modulus measure and its sharp properties, is also proved.
The remaining parts of the manuscript are identified in the scope table below.

## Theorem 1.1

The public declarations in [TheoremOneOne.lean](Laguerre/TheoremOneOne.lean) are

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

The expanded statement, checked independently in
[Statements.lean](verification/Statements.lean), is

```lean
∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The project declarations above are in namespace `Laguerre`. In particular, `s` can grow
arbitrarily with `n`; no logarithmic estimate, prime-distribution assertion,
or finite-group classification is an additional premise of this theorem.

The cutoff is a closed natural-number expression built from arithmetic,
powers, factorials, maxima, and finite recursions. The
[cutoff note](verification/EFFECTIVE_CUTOFF_STATUS.md) gives its formulas.
It is extremely large: its decimal value and the associated global search
for reducible specializations have **not** been evaluated. Computability here
provides a proved finite algorithm, without a claim of practical feasibility.

## Formalization scope

Each linked declaration gives the exact hypotheses and quantifiers.

| Result | Lean endpoint | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_one_one_effective`](Laguerre/TheoremOneOne.lean) | Complete effective uniform irreducibility and alternating containment. |
| Corollary 1.2: reducibility | [`effectiveReduciblePairs`, `mem_effectiveReduciblePairs`](Laguerre/TheoremOneOne.lean) | A computable finite set contains exactly the reducible positive integral pairs. The search has not been executed. |
| Corollary 1.2: full Galois-exception set | [EffectiveRungeGroups](Laguerre/EffectiveRungeGroups.lean), [RungeArithmeticFixedField](Laguerre/RungeArithmeticFixedField.lean) | The finite-group criterion, actual fixed-field prime/decomposition-orbit correspondence, and unramified degree-one criterion are proved. The application to the concrete cover, effective Runge bounds, and exact executable Galois-exception rows remain unfinished. |
| Theorem 1.3 | [`root_modulus_theorem`](Laguerre/RootModulusMain.lean), [`sharp_root_modulus_theorem`](Laguerre/RootModulusSharpMain.lean) | Complete measure construction, uniqueness, absolute continuity, density, exact support, Hermite mass, and strict derivative signs for actual continuous root branches. |
| Corollary 1.4 | [`padeTable_uniform_effective`](Laguerre/TheoremOneOne.lean) | Both normalized exponential Padé polynomials, with the same cutoff for their own degree and no restriction on the other table index. |
| Symmetric Galois image | [`uniform_symmetric_mod_four_effective`](Laguerre/TheoremOneOne.lean) | Full symmetric image in degrees congruent to 2 or 3 modulo 4, at the same cutoff. |
| Degrees one through four | [LowDegreeArithmetic](Laguerre/LowDegreeArithmetic.lean) | Both arithmetic conclusions for every positive integral parameter; exact symmetric images in degrees two and three and a Pell criterion in degree four. |
| Generic Galois group | [`generic_splittingField_galois_image_eq_top`](Laguerre/GenericGalois.lean) | Full symmetric action over every characteristic-zero rational function field, for `n ≥ 2`. |
| Two-scale Appell application | [AppellConvolutionStrip](Laguerre/AppellConvolutionStrip.lean), [AppellIrreducibilityRational](Laguerre/AppellIrreducibilityRational.lean) | Convolution root strip and rational-parameter irreducibility for polynomially bounded denominators and nonexceptional scales `2 ≤ c ≤ n^(1/3472)`. The degree thresholds are existential; a computable cutoff remains unfinished. |
| Trimmed exponentials | [TrimmedDiscriminant](Laguerre/TrimmedDiscriminant.lean), [TrimmedCompositeInertia](Laguerre/TrimmedCompositeInertia.lean) | Exact local valuations, separability, cyclic inertia of order `N/gcd(N,e)`, and the complete composite-width cycle type. The full uniform parameter-window application remains unfinished. |
| Splitting-field composita | [CompositumNormalization](Laguerre/CompositumNormalization.lean), [CompositumLaguerre](Laguerre/CompositumLaguerre.lean) | Complete actual-field Galois group and degree, with every discriminant square-class relation retained; applies to arbitrary separable polynomials of distinct degrees at least five with alternating containment, and unconditionally to sufficiently large Laguerre degrees. |
| Jacobians, Hodge and Tate classes | [Manuscript review](verification/REVIEW.md) | The geometric applications remain unfinished. |

For example, the exact quartic classification is

$$
G_{4,s}=A_4\quad\Longleftrightarrow\quad
\exists u\in\mathbb N,\ (s+1)^2-3u^2=1;
$$

the other positive integral parameters give `S₄`. Every positive integral
exception to irreducibility or alternating containment therefore has degree
at least five.

## Reading the proofs

The [proof map](verification/PROOF_MAP.md) organizes the declarations by
mathematical role. The [manuscript review](verification/REVIEW.md) records
coverage and differences in intermediate bounds or proof routes.

For the Appell application, fix `B ≥ 0` and `ε > 0`. For all sufficiently
large `n`, the actual polynomial at `s = a/b` is irreducible whenever
`a,b > 0`, `gcd(a,b)=1`, `b ≤ n^B`, and `n^ε ≤ log a`, uniformly over
the indicated nonexceptional integer scales. The scale `2` is proved
nonexceptional. The proof supplies the convolution, trace, finite-fiber,
prime-support, and logarithmic estimates internally.

For a finite family of separable polynomials with distinct degrees `nᵢ ≥ 5`
and alternating containment, the compositum degree is
`2^a * ∏ᵢ (nᵢ! / 2)`, where `a` is the dimension of the span of their
discriminant square classes. No independence of those classes is assumed.

The arithmetic proof combines the [scalar logarithm estimate](verification/SCALAR_LOGARITHM_PROOF.md),
[simultaneous logarithm estimate](verification/MULTIFORM_LOGARITHM_PROOF.md),
[explicit Chebyshev bound](Laguerre/ExplicitChebyshev.lean), and quantitative
factor and group arguments. [EffectiveTheoremOneOne](Laguerre/EffectiveTheoremOneOne.lean)
assembles their cutoffs. The [root-measure note](verification/ROOT_MEASURE_PROOF.md)
explains the analytic construction for Theorem 1.3.

Earlier parameter-range results and conditional assembly lemmas remain
available in the source. Their hypotheses belong to those declarations;
they are not premises of `theorem_one_one_effective`.

## Build and verify

The project pins **Lean 4.33.1** and Mathlib commit
**`0df444a360eaa60ab8c11dca51a86af692955474`**. With elan, Bash, and Python 3.9
or later installed, run from the repository root:

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache present, omit `--fetch-cache`. The command checks
source coverage, verifies every local module through ordinary Lake dependency
traces, rebuilds stale modules sequentially, checks public theorem contracts,
audits transitive axiom dependencies, and recomputes the Appendix B certificate.
[GitHub Actions](.github/workflows/verify.yml) runs the same command.

The axiom audit permits only **`propext`, `Classical.choice`, and `Quot.sound`**.
The [verification guide](verification/README.md) explains the checks, resource
requirements, and their scope; the [recorded audit](verification/AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md)
and [source fingerprints](verification/EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256)
identify the verified source snapshot.

## Sources and attribution

Vendored proofs retain their licenses, source revisions, and adaptation records:
[Baker–Wüstholz](BakerWustholz/README.md),
[explicit prime number theorem](third_party/ExplicitPNT/PROVENANCE.md),
[earlier prime number theorem](PrimeNumberTheoremAnd/PROVENANCE.md), and
[prime-cycle Jordan theorem](PrimeCycleJordan/PROVENANCE.md).
The [elementary group-proof record](third_party/DoubleTransitiveSupport_PROVENANCE.md)
and [logarithmic-form review](verification/LOGARITHMIC_INPUT_REVIEW.md)
describe the relationship to the cited literature.
