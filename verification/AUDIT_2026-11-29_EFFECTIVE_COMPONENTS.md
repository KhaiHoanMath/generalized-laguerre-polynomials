# Explicit constants and component cutoffs — 2026-11-29

> Historical source snapshot at [commit ad04f91](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/ad04f911a5c91c08526ebbb43c8e852bdc42edb6). Its 599-file manifest and remaining-work statements apply to that revision. Its [GitHub Actions run](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/runs/46232076135) succeeded. See the [complete effective Theorem 1.1 audit](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md) for the later proof and source snapshot.

This verification snapshot strengthens the quantitative content of the
unconditional arithmetic proof of Theorem 1.1. The public theorem still has
no mathematical premise. Its actual proof now uses a natural scalar
coefficient, a closed scalar large-parameter cutoff, a computable natural
multiform recurrence, and closed elementary Galois-window cutoffs.

The full local verification gate passed on **Lean 4.33.1** with Mathlib
**0df444a360eaa60ab8c11dca51a86af692955474**. It checked **19,148 declarations**
across **595 imported project and vendored modules**. All **599 Lean
source files** remained unchanged during that gate. The source manifest
below identifies this precise snapshot.

The full absolute numerical cutoff is still not extracted. Four top-level
threshold packages remain: the small-parameter irreducibility bound and
three structural Galois bounds. They are already proved to exist and are
not assumptions of `theorem_one_one`. Their quantitative extraction is
tracked in [EFFECTIVE_CUTOFF_STATUS.md](EFFECTIVE_CUTOFF_STATUS.md).

## Relation to the preceding verified proof

The preceding [arithmetic proof and audit](AUDIT_2026-11-29_THEOREM_ONE_ONE.md)
was published as
[`08d4bcb5846dd0d96d5a0aa968f90ce574bb695e`](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/08d4bcb5846dd0d96d5a0aa968f90ce574bb695e).
Its [GitHub Actions run](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/runs/46227134057)
completed successfully. That historical snapshot checked 19,018 declarations
and 592 Lean files. Its source manifest applies to that revision; the
present manifest includes the seven quantitative modules added afterwards.

No manuscript or vendored proof source is changed by this continuation.
The existing pinned Lean, Mathlib, and Baker–Wüstholz settings are retained.
The CI cache key separates the dependency pins from the library configuration,
so a later library addition may reuse the same pinned dependencies. Lake
still validates each project artifact's source, dependency, and build-option
fingerprints; every verification step remains enabled.

## Exact arithmetic endpoint

[TheoremOneOne.lean](../Laguerre/TheoremOneOne.lean) proves

```lean
theorem theorem_one_one : ∃ N : ℕ, UniformFrom N
```

Its independent explicit contract is

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Irreducible (H n (s : ℚ)) ∧
    alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The polynomial is the actual monic generalized Laguerre normalization.
One degree threshold precedes every degree and positive integral parameter.
The group is the image of the actual splitting-field Galois action on the
complex roots. No logarithm estimate, classification, interpolation, or
cycle proposition remains as a parameter.

## Quantitative proof changes

| Module | Checked contribution |
| --- | --- |
| [ScalarNaturalCoefficient](../Laguerre/ScalarNaturalCoefficient.lean) | Proves the original scalar constant is at most the natural coefficient `2^65 * 50000^4` and supplies the varying-rank scalar theorem with that coefficient. |
| [EffectivePrimeHeights](../Laguerre/EffectivePrimeHeights.lean) | Gives closed natural prime-product, logarithmic-budget, and nearby-height coefficients for every reciprocal natural exponent. |
| [EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean) | Gives the rational large-parameter cutoff and its integral specialization. The uniform irreducibility wrapper leaves only the small-parameter starting degree existential. |
| [ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean) | Replaces finite choices of real coefficients by natural majorants and a cumulative rank recursion. Its value at rank 33 supplies every eight-form rank used by the Galois argument. |
| [EffectiveLogThresholds](../Laguerre/EffectiveLogThresholds.lean) | Proves a closed logarithmic-power threshold using a single Taylor lower bound for the exponential. |
| [EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean) | Makes both elementary Galois-window thresholds explicit and uses them in the actual all-parameter Galois assembly. |
| [ExplicitPNTDecay](../Laguerre/ExplicitPNTDecay.lean) | Proves a numerical exponential-decay inequality from real `r ≥ 1000`, using only Mathlib. This is a separate numerical lemma, not a Chebyshev or prime-number estimate. |

### Scalar height constants

For natural $C\ge1$, $k\ge0$, and $d>0$, define

$$
M(C,d)=(2dC)^{2d},\qquad A(C,d)=(CM(C,d))^{M(C,d)},
$$

$$
B(C,k,d)=A(C,2d)(1+2kd)^k,\qquad
D(C,k,d)=8[B(C,k,d)(1+2k)^k]^2.
$$

The prime-product estimate is pointwise. With the stated scalar logarithm
estimate supplied, the nearby-height theorem proves

$$
\log x\le2\log h+2+D(C,k,d)\operatorname{rad}(x(x+h))^{2/d}
\quad(x,h\ge1).
$$

For natural $A\ge0$ and $e>0$, the actual rational family is irreducible
when $a,b>0$ are coprime, $b\le n^A$, $\log a\ge n^{1/e}$, and

$$
n\ge\max\{2,(11+4Ae+D(C,k,4e(3A+6)))^{2e}\}.
$$

The integral application supplies the proved scalar instance at
$C=2^{65}50000^4$, $k=4$, $A=0$, and $e=8$. With
$D_*=D(C,4,192)$, its large-parameter cutoff is
$N_L=\max\{2,(11+D_*)^{16}\}$. The main irreducibility proof uses
$\max\{N_L,N_s,3^{10000}\}$, where only $N_s$ is still extracted from a
qualitative existence theorem.

### Multiform coefficient and window thresholds

The explicit short-basis factor is $2(\rho!)^2r^\rho$. Let $K_r$ denote
one plus the sum of the natural rank-reduction bounds for all form counts
at ambient rank $r$, and put $Q_r=r\,r!+r+2$. The proved recurrence is

$$
C_0=1,\qquad
C_{r+1}=C_r+Q_{r+1}+C_rK_{r+1}^{4(r+1)+1}+K_{r+1}+1.
$$

Its coefficient $C_{33}$ covers eight forms at every required rank 9–33
with logarithmic exponent 132. The recurrence and its helper definitions
use natural arithmetic and finite sums.

The generic elementary threshold is

$$
\mathcal T(K,m,d)=3^{K(m+1)!d^{m+1}+1}.
$$

For positive natural $d$, the checked theorem proves
$n\ge\mathcal T(K,m,d)\Rightarrow K(\log n)^m<n^{1/d}$.
The explicit nearby-node and Baker–Wüstholz window formulas are recorded
in the [quantitative review](EFFECTIVE_CUTOFF_STATUS.md). The current
Galois proof supplies these two formulas and $C_{33}$ internally, leaving
only the three structural threshold packages existential.

## Complete verification gate

The gate began at **2026-11-29 05:42:05 UTC** and its successful exit status **0** was
recorded at **2026-11-29 06:05:23 UTC**:

```sh
bash verification/check.sh
```

The pinned dependency cache was present. The script built every individual
project and vendored source module in dependency order, checked complete
umbrella import coverage, built both library roots, checked the literal
public contracts, traversed transitive axiom dependencies, and recomputed
the independent Appendix B certificate.

| Library | Declarations checked | Imported modules |
| --- | ---: | ---: |
| Laguerre | 9,198 | 544 |
| Baker–Wüstholz | 8,815 | 35 |
| Quantitative PNT | 1,096 | 14 |
| Prime-cycle Jordan | 39 | 2 |
| **Total** | **19,148** | **595** |

[Statements.lean](Statements.lean) independently checks the original
unconditional endpoint, the literal new natural constants and cutoff
formulas, generic scalar-estimate hypotheses where intended, and the
actual rational and integral polynomial conclusions. It does not replace
the public theorem by a conditional numerical-theta theorem.

[Audit.lean](Audit.lean) allows exactly

```text
propext
Classical.choice
Quot.sound
```

A comment- and string-aware scan of all 599 Lean sources found no
`axiom`, admitted-proof, native-oracle, unsafe implementation, external
implementation, or kernel-trust override token. The scan complements the
transitive kernel axiom audit; it does not replace it. An axiom audit alone does not discharge a
theorem hypothesis; the independent contract checks and the explicit
main assembly establish that the unrestricted endpoint has none.

The Appendix B recomputation passed every one of its 28 residue checks
and both auxiliary resultants. The preceding complete Theorem 1.3,
Padé-table, symmetric-image, and reducible-pair results remain checked by
the same gate.

## Exact source snapshot and reproduction

[EFFECTIVE_COMPONENTS_SOURCES.sha256](EFFECTIVE_COMPONENTS_SOURCES.sha256)
lists all 599 Lean sources: every project/vendor module, both library
roots, and both independent verification files. The SHA-256 of that
manifest is

```text
010ffffdb1ee1dc63a49afd6593c8279198d8ea2e90c19bf6ce3fa8f16f7ab14
```

The SHA-256 of the executed verification script is

```text
362e8cea6fc41111cf78ba59a4608e061db07d6caf3da7d883a4d84df136332c
```

Every source fingerprint was identical before and after the gate. The
publication tree was also compared byte-for-byte through Git blob hashes
against the checked source snapshot before updating the branch.

With the published revision checked out, reproduce using

```sh
bash verification/check.sh --fetch-cache
sha256sum -c verification/EFFECTIVE_COMPONENTS_SOURCES.sha256
```

The [GitHub Actions workflow](../.github/workflows/verify.yml) runs the same
gate. Its status is evidence for its exact head commit; success of the
preceding commit is not substituted for the new run.

## Remaining scope

The complete numerical absolute cutoff, the fixed-degree Galois-exception
part of Corollary 1.2 and arithmetic Runge effectivity, the full exceptional
set enumeration, and the full Appell irreducibility application are not
claimed by this continuation. The external explicit PNT investigation is
separate from this snapshot; no source from the prospective RiemannGaussian analytic port has been
added to their import graph. The previously audited vendored PNT remains
the prime-distribution input to the existential structural results.

The elementary decay adaptation retains its original Apache-2.0 copyright
and license. [Its provenance note](../third_party/ExplicitPNTDecay_PROVENANCE.md)
records the exact upstream source pin, blob identity, and changes.
