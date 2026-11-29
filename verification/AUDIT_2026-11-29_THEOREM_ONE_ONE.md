# Theorem 1.1: completed arithmetic proof and verification — 2026-11-29

> Historical source snapshot at [commit 08d4bcb](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/08d4bcb5846dd0d96d5a0aa968f90ce574bb695e). Its 592-file manifest applies to that revision. See the [later quantitative audit](AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md) for the expanded source snapshot.

The unconditional uniform arithmetic conclusion of Theorem 1.1 is now
proved in Lean. The varying-rank scalar estimate and the simultaneous
estimate are proved inside the import graph; no logarithmic-form,
classification, interpolation, or proposed-descent hypothesis remains in
the public endpoint.

The complete local verification gate passed on **Lean 4.33.1** and Mathlib
commit **0df444a360eaa60ab8c11dca51a86af692955474**. It checked
**19,018 declarations** in **588 imported project and vendored modules**,
allowing only the three standard axioms listed below. All **592 Lean
source files** remained unchanged throughout the final gate.

The manuscript's additional assertion that the absolute degree cutoff is
effectively computable is not claimed as formally extracted. The checked
result supplies a uniform existential cutoff. The
[quantitative extraction review](EFFECTIVE_CUTOFF_STATUS.md) records the
precise remaining work. The complete Galois-exception part of Corollary 1.2
and its Runge/enumeration step are also separate unfinished results.

## Exact public theorem

[`Laguerre.TheoremOneOne`](../Laguerre/TheoremOneOne.lean) proves:

```lean
theorem theorem_one_one : ∃ N : ℕ, UniformFrom N
```

Its explicit version has the following type, with no mathematical premise:

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The order of the quantifiers is essential: a single absolute `N` precedes
both the degree and the unrestricted positive integral parameter. The
polynomial is exactly the manuscript's

$$
H_{n,s}(X)=\sum_{k=0}^{n}\binom nk(s)_kX^{n-k}.
$$

The descending coefficient identity, monicity, and exact degree are proved
in [`Basic.lean`](../Laguerre/Basic.lean). In characteristic zero,
irreducibility gives separability. Splitting over the complex numbers and
the exact degree identify the root set's cardinality with `n`. Thus the
displayed inclusion is the alternating group in the actual natural Galois
action on the `n` distinct roots.

The same file derives unconditional uniform irreducibility. Above a
common absolute degree threshold, it gives the normalized Padé numerator
and denominator statements and full symmetric image in degrees two or
three modulo four. It also proves finiteness of all reducible positive
integral pairs and existence of a cutoff at which the executable bounded-row
search lists exactly those reducible pairs. The last assertion does not
extract or evaluate that cutoff.

## What closes the two analytic gaps

The [scalar proof](SCALAR_LOGARITHM_PROOF.md) constructs a pure torus
auxiliary polynomial on a thin logarithmic slab. It proves the actual
integer and half-integer extrapolation cycle, uses a multiquadratic norm
bound at half-integers, and performs exact Kummer parity descent. The
terminal nonzero constant would still vanish, giving the contradiction.
The resulting theorem is
`Slab.exponential_prime_logarithm_estimate_proved`. For distinct primes
`p_i`, integral coefficients with `|b_i| ≤ B`, `B ≥ 1`, and a nonzero
logarithmic form, it proves

$$
\log\left|\sum_i b_i\log p_i\right|
>-C^r\left(\prod_i\log p_i\right)
\left(1+\log B+\sum_i\log p_i\right)^4,
\qquad
C=2^{65}[1000(1+49\log 2)]^4.
$$

The constant is independent of the finite prime set, its rank, the integral
coefficients, and their bound. The finite-set assembly includes the empty
and one-prime cases. The
[logarithmic adapter](../Laguerre/ExponentialPrimeLogarithms.lean) absorbs
the fourth-power logarithmic factor, and
[ExponentialPrimeConsequences](../Laguerre/ExponentialPrimeConsequences.lean)
supplies uniform irreducibility.

The [simultaneous proof](MULTIFORM_LOGARITHM_PROOF.md) constructs the
auxiliary polynomial, proves mixed-jet propagation and the algebraic
proper-rank reduction, controls the quotient bases and coefficient heights,
and completes induction on rank. Its height factor is `Ω^(1/t)` and its
logarithmic exponent is `4r`. For eight forms and ranks 9–33 this gives one
absolute coefficient and exponent **132**. That bound suffices to exclude
the remaining imaginary two-block window and yields alternating
containment for every irreducible specialization in sufficiently large
degree, uniformly in the positive parameter.

These are weaker logarithmic factors than the sharp historical Matveev
and Loxton/Stewart interfaces. Their exact sharp constants are not asserted.
The application uses the proved weaker estimates directly.

## Final integrated gate

The final gate began at **2026-11-29 04:32:56 UTC**. Its successful result
was recorded at **2026-11-29 04:55:04 UTC**, with exit status **0**:

```sh
bash verification/check.sh
```

The pinned dependency cache was already present. The gate checked source
dependencies and built every individual project/vendor module target in
dependency order before building both library roots. It then ran every
public statement contract, the integrated transitive axiom audit, and the
independent finite certificate.

| Check | Result |
| --- | --- |
| All 536 Laguerre source modules and umbrella import coverage | Passed |
| All 36 Baker–Wüstholz, 14 quantitative PNT, and 2 Jordan source modules | Passed |
| Both library entry points | Passed |
| `verification/Statements.lean`, including literal new endpoint contracts | Passed |
| `verification/Audit.lean`, including every transitive axiom dependency | Passed |
| All 28 Appendix B residues and both auxiliary resultants | Passed |
| Frozen source fingerprints before and after the complete gate | All 592 identical |

To reproduce with an empty dependency cache, run:

```sh
bash verification/check.sh --fetch-cache
```

The verification script suppresses replay of cached warning logs during
the sequential builds. It retains the same targets, error exit behavior,
statement checks, axiom traversal, and finite certificate. No proof-trust
setting or audit allowlist was weakened.

## Transitive axiom audit

The integrated audit reported:

| Library | Declarations checked | Imported modules |
| --- | ---: | ---: |
| Laguerre | 9,068 | 537 |
| Baker–Wüstholz | 8,815 | 35 |
| Quantitative PNT | 1,096 | 14 |
| Prime-cycle Jordan | 39 | 2 |
| **Total** | **19,018** | **588** |

Every permitted dependency is one of:

```lean
propext
Classical.choice
Quot.sound
```

The audit rejects `sorryAx` and every additional mathematical axiom. The
new proofs introduce no admission, native-decision trust shortcut, unsafe
proof escape, or kernel-checking override. The scalar cycle, complete
scalar estimate, both forms of Theorem 1.1, and each corollary in
`TheoremOneOne.lean` separately report exactly the three axioms above.

An axiom audit alone cannot discharge a theorem parameter. The public
contracts are checked separately and write the actual quantified claims.
In particular, the final Theorem 1.1 contract has no analytic or
group-theoretic premise.

## Independent contract inspection

In addition to the integrated contracts, two separate Lean probes passed:
one expands the scalar estimate's finite-set quantifiers, and the other
expands the actual Laguerre polynomial and actual Galois permutation action.
The latter includes this checked example:

```lean
import Laguerre.TheoremOneOne

open Finset Polynomial
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    let f : ℚ[X] := ∑ j ∈ range (n+1),
      monomial j ((n.choose j : ℚ) * Laguerre.rising (s : ℚ) (n-j))
    Irreducible f ∧ alternatingGroup (f.rootSet ℂ) ≤
      (Gal.galActionHom f ℂ).range := by
  exact Laguerre.theorem_one_one_explicit
```

A separate read-only review compared this normalization and quantifier
order with the revised manuscript. It found no mismatch. The review also
checked the distinction between the existential degree cutoff and the
effective-computability clause.

## Source snapshot and publication

[`THEOREM_ONE_ONE_SOURCES.sha256`](THEOREM_ONE_ONE_SOURCES.sha256) records
all 592 checked Lean files: 537 Laguerre files including the entry point,
37 Baker–Wüstholz files including its entry point, 14 PNT files, 2 Jordan
files, and the 2 verification files. From the repository root:

```sh
sha256sum -c verification/THEOREM_ONE_ONE_SOURCES.sha256
```

The SHA-256 digest of that manifest is:

```text
3fb422cc770b56d7a1d8c4e59df5ffed0188fdbb8678b09c12c38c29b0c66ac8
```

The digest of the executed `verification/check.sh` is:

```text
362e8cea6fc41111cf78ba59a4608e061db07d6caf3da7d883a4d84df136332c
```

This is a historical source manifest for this verification snapshot. A
later intentional proof edit requires a new snapshot; the manifest is not
an additional mutable-source CI gate.

Compared with the preceding published commit
[`98ae5a1`](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/98ae5a1c89adcc529eccd34065972913262cdc5f),
this continuation adds 77 Lean proof modules. All 53 vendored Lean source
files are unchanged. The manuscript source is also preserved. The
[earlier audit](AUDIT_2026-11-29.md) describes the previous 515-source
snapshot and its then-remaining analytic inputs.

This report records successful local verification. The
[GitHub Actions workflow](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/workflows/verify.yml)
runs the same complete gate on publication; the outcome for a published
commit is a separate observable result.
