# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

A Lean formalization of the main results of the paper by **Khai-Hoan Nguyen-Dang**.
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
It gives irreducibility over `ℚ` and alternating containment in the actual
Galois action for every positive integral parameter. Theorem 1.3, including
its root-modulus measure, explicit density, and exact support, is also proved.
The finiteness of the Galois exceptions in Corollary 1.2 is proved, and
membership has a terminating executable test. A computable global Runge
parameter cutoff, needed to enumerate the complete exception set, remains
unfinished.

## Main results and precise scope

Each linked source gives the exact hypotheses and quantifiers.
[Statements.lean](verification/Statements.lean) independently checks the
public endpoints against literal mathematical statements.

| Result | Lean endpoint | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_one_one_effective`](Laguerre/TheoremOneOne.lean) | Effective uniform irreducibility and alternating containment, with every analytic, arithmetic, and group-theoretic input proved. |
| Corollary 1.2: reducibility | [`effectiveReduciblePairs`, `mem_effectiveReduciblePairs`](Laguerre/TheoremOneOne.lean) | A computable finite set contains exactly the reducible positive integral pairs. Its enumeration has not been executed. |
| Corollary 1.2: Galois-exception finiteness | [`galois_exception_pairs_finite`, `arithmetic_exception_pairs_finite`](Laguerre/CorollaryOneTwo.lean) | Finiteness for the actual Galois exceptions and the combined arithmetic exceptions, with the concrete specialization, infinity places, local Runge construction, and complete analytic branch coverage proved. |
| Exact Galois tests and bounded rows | [`galoisExceptionTest`, `galoisExceptionRowUpTo`, `arithmeticExceptionRowUpTo`](Laguerre/GaloisExceptionSearch.lean) | Total executable membership and exact enumeration on a supplied finite parameter interval. An executable global Runge cutoff remains unfinished. |
| Theorem 1.3 | [`root_modulus_theorem`](Laguerre/RootModulusMain.lean), [`sharp_root_modulus_theorem`](Laguerre/RootModulusSharpMain.lean) | Measure construction, uniqueness, absolute continuity, explicit density, exact support, Hermite mass, and strict derivative signs for actual continuous root branches. |
| Corollary 1.4 | [`padeTable_uniform_effective`](Laguerre/TheoremOneOne.lean) | Both normalized exponential Padé polynomials, with the same cutoff for their own degree and no restriction on the other table index. |
| Symmetric Galois image | [`uniform_symmetric_mod_four_effective`](Laguerre/TheoremOneOne.lean) | Full symmetric image in degrees congruent to 2 or 3 modulo 4, at the same cutoff. |
| Degrees one through four | [LowDegreeArithmetic](Laguerre/LowDegreeArithmetic.lean) | Irreducibility and alternating containment for every positive integral parameter; exact symmetric images in degrees two and three and an exact Pell criterion in degree four. |
| Generic Galois group | [`generic_splittingField_galois_image_eq_top`](Laguerre/GenericGalois.lean) | Full symmetric action in the canonical splitting field over every characteristic-zero rational function field, for `n ≥ 2`. |

The entry point [Laguerre.lean](Laguerre.lean) imports these results. Every
project proof module belongs to their transitive dependency closure.
The separate application developments and unused auxiliary routes have
been removed from the current source tree.

## The effective uniform theorem

The public declarations in [TheoremOneOne.lean](Laguerre/TheoremOneOne.lean) are

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

The expanded conclusion is

```lean
∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The project declarations are in namespace `Laguerre`. The parameter `s`
may grow arbitrarily with `n`. There is no additional logarithmic estimate,
prime-distribution assertion, or finite-group classification premise.

The cutoff is a closed natural-number expression built from arithmetic,
powers, factorials, maxima, and finite recursions. The
[cutoff note](verification/EFFECTIVE_CUTOFF_STATUS.md) gives its formulas.
Its decimal value and the associated global reducibility search have
**not** been evaluated. The proof supplies a finite algorithm; the bound
does not make this a practical enumeration.

The exact search specification is

```lean
(n, s) ∈ effectiveReduciblePairs ↔
  0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ))
```

This proves finiteness of the reducible positive integral pairs. It does
not assert that the finite set is empty or enumerate the irreducible
specializations whose Galois image fails to contain the alternating group.

## Galois exceptions in Corollary 1.2

[CorollaryOneTwo.lean](Laguerre/CorollaryOneTwo.lean) proves

```lean
Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
  ¬ContainsAlternating (H p.1 (p.2 : ℚ))}
```

It also proves finiteness when reducibility is included in the exception
condition. These statements have no Runge, specialization, branch-coverage,
or fixed-degree finiteness premise. `ContainsAlternating` refers to the
actual complex-root permutation action, as expanded in the literal contracts.

The proof constructs the arithmetic specialization homomorphism, the actual
fixed-field infinity primes, and an integral primitive cover equation.
More than one infinity prime gives the strict local inequality `ef<d`.
Finite-dimensional local jet cancellation produces an integer auxiliary
of smaller degree. Its positive infinity valuation becomes actual analytic
decay on each of the complete conjugate branches. At integral points the
auxiliary eventually vanishes, and its nonzero resultant bounds the
remaining parameters. The [Galois-exception proof note](verification/GALOIS_EXCEPTION_PROOF.md)
gives the constructions and their interfaces.

The separately proved executable specification is

```lean
galoisExceptionTest n s = true ↔
  0 < n ∧ 0 < s ∧ ¬ContainsAlternating (H n (s : ℚ))
```

The test searches finite certificates for the exact splitting field and
uses the criterion `n! ≤ 2 * splittingFieldDegree` for alternating
containment. Certificate existence proves termination. This exhaustive
algorithm establishes computability; it is not intended as a practical
Galois-group implementation.

**The effective global enumeration is still incomplete.**
`galoisExceptionRowUpTo n B` and `arithmeticExceptionRowUpTo n B` are exact
for `s ≤ B`. The current Runge proof establishes existence of a parameter
bound but does not yet construct its complete data through executable
representations. Finiteness plus decidable membership does not supply
that stopping rule. No complete Galois-exception enumeration has been run.

## The root-modulus theorem

Let `n ≥ 2` and let `f` be any continuous choice of a root of `H n s` for
`s > 0`. There is a unique finite nonnegative measure `μ` on `[0,n−1]`
such that

$$
|f(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t).
$$

The measure is absolutely continuous. Its mass is

$$
M=\frac{n-1}{3}+\frac{\xi^2}{6},
$$

where `ξ` is the absolute value of the probabilists' Hermite zero identified
by the same branch's scaling limit at infinity. The proof constructs the
measure and this asymptotic identification from the actual root equations.
For every integer `r ≥ 0` and every `s > 0`,

$$
(-1)^r\frac{d^{r+1}}{ds^{r+1}}\bigl(|f(s)|-s\bigr)>0.
$$

For an ordered branch with label `i`, conjugation pairs `i` and `n−1−i`.
Put `j = min(i,n−1−i)` and `L = n−1−j`. These are the proved near-origin
angular labels. The real-line support of the measure is exactly `[0,L]`,
its density is positive almost everywhere on `(0,L)`, and

$$
\frac{Ms}{s+L}<|f(s)|-s<M\qquad(s>0).
$$

The [root-measure proof note](verification/ROOT_MEASURE_PROOF.md) describes
its boundary density, normalization, uniqueness, and branch identification.

## Low degrees

Every positive integral specialization in degrees one through four is
irreducible and has alternating containment. In degrees two and three
the image is the full symmetric group. In degree four,

$$
G_{4,s}=A_4\quad\Longleftrightarrow\quad
\exists u\in\mathbb N,\ (s+1)^2=3u^2+1;
$$

the other positive integral parameters give `S₄`. Thus any positive integral
exception to irreducibility or alternating containment has degree at least
five. An `A₄` specialization already satisfies alternating containment.

## Build and verify

The project pins **Lean 4.33.1** and Mathlib commit
**`0df444a360eaa60ab8c11dca51a86af692955474`**. With elan, Bash, and Python 3.9
or later installed, run from the repository root:

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache present, omit `--fetch-cache`. This checks the
source inventory and import closure, verifies every local module through
ordinary Lake dependency traces, checks the public theorem contracts, and
audits every declaration's transitive axiom dependencies.
[GitHub Actions](.github/workflows/verify.yml) runs the same command.

The axiom audit permits only **`propext`, `Classical.choice`, and `Quot.sound`**.
The [verification guide](verification/README.md) explains the checks,
resource requirements, and mathematical scope.

## Proof inputs and attribution

The [proof map](verification/PROOF_MAP.md) follows the arithmetic, analytic,
and finite-group arguments. The [scalar logarithm](verification/SCALAR_LOGARITHM_PROOF.md),
[simultaneous logarithm](verification/MULTIFORM_LOGARITHM_PROOF.md), and
[elementary group](verification/DOUBLE_TRANSITIVITY_ROUTE.md) notes explain
the principal quantitative inputs.

Vendored proofs retain their licenses, source revisions, and adaptation records:
[Baker–Wüstholz](BakerWustholz/README.md),
[explicit prime number theorem](third_party/ExplicitPNT/PROVENANCE.md),
[earlier prime number theorem](PrimeNumberTheoremAnd/PROVENANCE.md), and
[prime-cycle Jordan theorem](PrimeCycleJordan/PROVENANCE.md).
The [logarithmic-form review](verification/LOGARITHMIC_INPUT_REVIEW.md)
specifies the estimates used by the formal proof and their literature sources.
