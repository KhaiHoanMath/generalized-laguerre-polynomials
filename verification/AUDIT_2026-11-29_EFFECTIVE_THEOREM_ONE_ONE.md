# Theorem 1.1: complete effective proof — 2026-11-29

This report records the source snapshot published as
[`bba3992`](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/bba399201df3ea2ff00b8b31fb326f735cd6362c).
Its manifests and compiler measurements describe that revision. Later
comment cleanup is recorded separately in the
[normalization certificate](../BakerWustholz/comment_cleanup_2026-11-29.json);
[GitHub Actions](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/workflows/verify.yml)
records verification of subsequent revisions.

The full effective statement of Theorem 1.1 is proved at a specified
computable absolute degree cutoff. The same natural number works for
every positive integral parameter, with no additional analytic,
logarithmic-form, or group-classification hypothesis.

The effective theorem passed the full sequential repository gate. After
adding the small-degree, finite-group, and local application results, the
complete final snapshot passed the public verification command on
**Lean 4.33.1** with Mathlib
**0df444a360eaa60ab8c11dca51a86af692955474**. The final audit checked
**33918 declarations** in **1266 local proof modules**.
All **1268 Lean proof and verification files** were unchanged during
the gate. The source manifest and verification-control hashes below
identify the checked snapshot.

## Exact public theorem

[`TheoremOneOne.lean`](../Laguerre/TheoremOneOne.lean) defines its natural
cutoff before the noncomputable proof section:

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

The independent literal contract expands the final maximum and the
actual Galois permutation image:

```lean
∀ n s : ℕ,
  max (EffectiveCutoff.uniformIrreducibilityCutoff 2000000)
    (max (EffectiveCutoff.primitiveCutoff 2000000)
      (EffectiveCutoff.primitiveAlternatingCutoff 2000000)) ≤ n →
  0 < s →
    Irreducible (H n (s : ℚ)) ∧
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range
```

The polynomial is the paper's actual monic generalized Laguerre family.
The root action is the splitting-field Galois action on its complex roots.
The parameter has no upper bound and may grow arbitrarily with the degree.
The existing existential interfaces use this explicit cutoff as their
witness. Their mathematical statements are preserved.

## The last analytic input is proved

[`ExplicitChebyshev.lean`](../Laguerre/ExplicitChebyshev.lean) proves

$$
x\ge e^{2000000}\quad\Longrightarrow\quad
|\vartheta(x)-x|\le\frac{5x}{(\log x)^2},
$$

for Mathlib's actual Chebyshev function. Its only premise is the displayed
numerical lower bound. The proof does not assume an asymptotic theorem
with an unspecified threshold.

The selected analytic dependency contains **635 pinned
RiemannGaussian modules**. Nine project adapters retain actual zeta zeros,
their analytic multiplicities, both ordinate signs, the literal finite
von Mangoldt sum, and the complete high-zero tail. The separate coarse
mass estimate is

$$
\sum_\rho\frac{m_\rho}{|\rho|^2}
\le\frac43\left(2+\gamma-2\log2-\log\pi\right)<\frac1{16}.
$$

The low-height input is the proved inequality
$(\operatorname{Im}\rho)^2>3$. The half-logarithm zero-free strip is
proved from the classical three-frequency square, with width
$1/(24\log(|\operatorname{Im}\rho|+22))$. No Riemann hypothesis, simple-zero
assumption, finite low-zero certificate, or unproved prime-identification
statement occurs in the public analytic theorem.

With $r=\sqrt t$ and $H=e^{3r/8}$, the width is at least $1/(10r)$ for
$r\ge1000$. The checked elementary estimate is

$$
\frac1{16}e^{-r/10}
+\left(8+\frac34r\right)e^{-3r/8}
+e^{-r^2}\le r^{-12}.
$$

It gives a smoothed-prime error at most $e^t/t^6$ for $t\ge1000000$.
Monotone desmoothing at both moving endpoints $t\pm t^{-2}$ gives
$4e^t/t^2$ for $\psi$. The bound for proper prime powers supplies the
remaining $e^t/t^2$, giving the stated $\vartheta$ estimate for
$t\ge2000000$.

The [PNT provenance record](../third_party/ExplicitPNT/PROVENANCE.md)
contains the immutable upstream pin, original/adapted/packaged source
hashes, exact compatibility patches, licenses, import graph, and completed
isolated replay evidence. The elementary numerical adaptation has its
[own source note](../third_party/ExplicitPNTDecay_PROVENANCE.md).
The preliminary replay is distinct from the repository verification reported here.

## Every degree threshold is specified

Sixteen quantitative arithmetic modules propagate the numerical prime
certificate through shrinking prime intervals, prime counting, finite
node allocations, semiprime widths, block exclusions, primitivity, and
alternating containment. The
[cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) records their full formulas.

| Part | Specified input and result |
| --- | --- |
| Scalar estimate | Natural coefficient `2^65 * 50000^4`, logarithmic exponent 4, explicit prime-product and nearby-height constants. |
| Small parameters | `smallParameterCutoff 2000000 = 3^50000002`; the actual root-gap and factor-degree arguments are supplied. |
| All-parameter irreducibility | The finite Farey/tangent argument joins the specified small-parameter range with the explicit reducible-height bound. |
| Simultaneous estimate | The natural recurrence `multiformCoefficientNat 33`, with exponent 132, supplies every eight-form rank used by the Galois proof. |
| Primitivity | A hypothetical root block is reduced to an imaginary quadratic block with `n*sqrt n < log s < 1000*n^6*log n`; the actual simultaneous estimate excludes its nearby-node witness. |
| Alternating containment | A primitive exceptional action has `log s ≤ (log n)^10`; explicit polynomial, primorial, and semiprime node arguments give double transitivity and then alternating containment. |
| Assembly | The final natural maximum combines irreducibility, primitivity, and primitive alternating-containment cutoffs at `T = 2000000`. |

The data expression uses natural arithmetic, powers, factorials, maxima,
and finite sums and recursions. It contains no `Classical.choose` selecting
an eventual threshold and no real ceiling. This concerns the numerical
data: the mathematical proofs may use the standard classical axioms.
The cutoff is extremely coarse. Neither its decimal expansion nor the
resulting enormous global reducibility search has been evaluated.

## Additional proved results

[`LowDegreeArithmetic`](../Laguerre/LowDegreeArithmetic.lean) proves actual
irreducibility and alternating containment for every positive integral
parameter in degrees one through four. Degrees two and three have full
symmetric image. In degree four the image is alternating exactly when
`(s+1)^2 = 3*u^2+1` for a natural number `u`, and symmetric otherwise.
Every positive integral arithmetic exception therefore has degree at least
five.

[`EffectiveRungeGroups`](../Laguerre/EffectiveRungeGroups.lean) supplies the
proved prime-cycle theorem to the Hermite-inertia orbit argument. The
finite-group criterion is unconditional in every degree at least five,
under its displayed normalizer and cycle-type hypotheses. It does not
assert the missing arithmetic inertia/specialization correspondence or an
effective integral-point bound.

[`TrimmedNodes`](../Laguerre/TrimmedNodes.lean) proves the exact node
reduction, separability and coprimality of the residual, and exact valuations
of the integer coefficients. For a prime `p > n`, `1 ≤ N ≤ n`,
and `p ∣ u+N`, put `e = v_p(u+N)`. The coefficient valuations are `e`
below degree `N` and zero from `N` through `n`.
[`TrimmedNewton`](../Laguerre/TrimmedNewton.lean) proves the corresponding
weighted Gauss endpoints. Every monic integral factor of degree `d` has
an occupied degree `k` with `d-(n-N) ≤ k ≤ d` and `N ∣ e*k`.
If `gcd(N,e)=1`, this excludes `n-N < d < N`.
[`TrimmedSeparable`](../Laguerre/TrimmedSeparable.lean) proves separability
from the node conditions, with no extra premise. The exact derivative
valuation and Vieta give

$$
v_p(\operatorname{Disc}E_{n,u})=e(N-1),
$$

proved in [`TrimmedDiscriminant`](../Laguerre/TrimmedDiscriminant.lean).
[`TrimmedInertia`](../Laguerre/TrimmedInertia.lean) constructs an actual
inertia `N`-cycle when `N` is prime and `N` does not divide `e`, with support
equal to the packet. For an irreducible polynomial, `n < 2*N` and
`N+3 ≤ n` then give alternating containment. A separate even-width node
of odd height supplies a nonsquare discriminant and full symmetric image.
The general composite-width cyclic inertia generator and uniform
parameter-window application remain unfinished.

## Further consequences at the same cutoff

- `padeTable_uniform_effective` proves both conclusions for the actual
  normalized Padé numerator and denominator, uniformly in the other index.
- `uniform_symmetric_mod_four_effective` gives the full symmetric Galois
  image in degrees two or three modulo four.
- `effectiveReduciblePairs` is a computable finite set, and
  `mem_effectiveReduciblePairs` proves that it contains exactly every
  reducible positive integral pair. The search is specified, not executed.

These complete the effective clause of Theorem 1.1 and the reducibility
part of Corollary 1.2. The arithmetic infinity and specialization bridges,
effective Runge bound, and construction of exact computable
Galois-exception rows remain unfinished. The existing complete
root-modulus theorem is retained unchanged.

## Complete repository verification

Command, from the repository root with the pinned dependency cache present:

```sh
bash verification/check.sh
```

The first build may use `--fetch-cache`. The public script checks complete
source and axiom-audit coverage, asks ordinary Lake to validate every local
module and both entry points, rebuilds every stale dependency frontier
sequentially, and requires all source and dependency traces to be current.
It then checks
[`Statements.lean`](Statements.lean), runs
[`Audit.lean`](Audit.lean), and independently recomputes Appendix B.

| Library | Declarations checked | Imported modules |
| --- | ---: | ---: |
| Laguerre, including the separate coarse analytic adapters | 9771 | 578 |
| Baker–Wüstholz | 8815 | 37 |
| Quantitative PNT | 1096 | 14 |
| Prime-cycle Jordan | 39 | 2 |
| Selected RiemannGaussian sources | 14197 | 635 |
| **Total** | **33918** | **1266** |

Every declaration in the imported local proof modules had its transitive
axiom dependencies checked, including
private declarations in imported local modules. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. Both entry points and
the separate Baker–Wüstholz audit module are covered. The public contract
file additionally expands the actual zero mass, half-logarithm strip,
finite von Mangoldt explicit formula, numerical decay, Chebyshev estimate,
main Galois action, Padé actions, and exact reducibility search.

The independent Appendix B program reproduced all 28 printed residues
and both auxiliary resultants, including their nonvanishing modulo 479.

### Verification stages

The recovered effective-theorem snapshot first passed the original sequential
verification command, covering **1261 Lean source files** and
**1257 individual module targets plus both entry points**, followed by the full public contracts,
axiom audit, and independent finite certificate. The sources and verification
controls remained unchanged during that gate. Its complete log has SHA-256
`2c6f87b69db3b509e96c0479f82d542c3728247e48eba3f327c9838aae12b31c`.

The final snapshot adds the small-degree arithmetic module, unconditional
finite-group Runge criterion, local trimmed-exponential results,
and literal contracts. The public build helper now probes
all targets together using ordinary `lake --no-build build`, rebuilds stale
frontiers sequentially through Lake, and repeats until every target is current.
This preserves ordinary source, dependency, and option hash validation while
avoiding repeated startup on already checked targets. It neither copies proof
artifacts nor constructs build traces. Public contracts, every-declaration
axiom checks, and the independent certificate run after the final successful
probe.

The final result is complete incremental verification of the source snapshot;
it does not claim fresh recompilation of every unchanged cached module.
The named degree cutoff and mathematical proof terms do not depend on the
verification helper.

### Immutable final check record

- Gate start: **2026-11-29 12:16:12 UTC**.
- Gate finish: **2026-11-29 12:17:45 UTC**.
- Public verification command exit status: **0**.
- Local module targets: **1264**, together with both entry points; all traces current.
- Frozen Lean files: **1268**, unchanged before and after the gate.
- Manifest: [EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256](EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256).
- Manifest SHA-256: `3dd086c8235555f6ecd23634300353c8f5a908b72fae3f48fb9c9d66245e3bcc`.
- Executed `check.sh` SHA-256: `ef9a5540b186e88abcc8ec40957fee88a9a2ae1b52ed6f8f8f5ab4b14834fb67`.
- Source/audit coverage helper SHA-256: `fec602e9304b03bd3a1db3055e9936ced5cb1d45b5f955b9812a09047dabed7a`.
- Sequential frontier-build helper SHA-256: `2d6f8afef637ae2645d6733234605ddcd33451dfc82a537dbf51d8291796de0d`.
- Complete gate log SHA-256: `fa44d52c2fe929902f0a6429359b4d5c569e854bb18beb8995925329f5f3c439`.
- Machine-readable check record: [EFFECTIVE_THEOREM_ONE_ONE_VERIFICATION.json](EFFECTIVE_THEOREM_ONE_ONE_VERIFICATION.json).

The repository's GitHub Actions workflow runs the same public verification
command. Cached artifacts remain subject to Lean/Lake's normal source,
dependency, and build-option fingerprint checks.

## Relation to the previous published snapshots

The preceding explicit-component snapshot is
[commit ad04f91](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/ad04f911a5c91c08526ebbb43c8e852bdc42edb6),
whose [CI run](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/actions/runs/46232076135)
succeeded. Its [historical audit](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/blob/bba399201df3ea2ff00b8b31fb326f735cd6362c/verification/AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md)
checked 19,148 declarations and 599 Lean files; the four then-open
quantitative threshold packages are now supplied.

The earlier [unconditional-existence audit](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/blob/bba399201df3ea2ff00b8b31fb326f735cd6362c/verification/AUDIT_2026-11-29_THEOREM_ONE_ONE.md)
retains its separate 592-file snapshot. The older reports and manifests
describe their own revisions. This continuation preserves the manuscript
and every previously vendored Baker–Wüstholz, PNT, and Jordan proof source.
