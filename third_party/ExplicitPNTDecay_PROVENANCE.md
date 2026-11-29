# Elementary exponential-decay adaptation

`Laguerre/ExplicitPNTDecay.lean` adapts the elementary monotonicity argument
from David Sanftenberg's `RosserSchoenfeldSmoothingBudget.lean` in
[RiemannGaussian](https://github.com/dbsanfte/RiemannGaussian), under the
[Apache 2.0 license](RiemannGaussian_LICENSE).

- Pinned revision: `bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`.
- [Original source](https://github.com/dbsanfte/RiemannGaussian/blob/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6/RiemannGaussian/RosserSchoenfeldSmoothingBudget.lean).
- Original Git blob SHA: `5f0f35ccced471e8bf13e5a723164e59bcdffbed`.
- The original copyright and author attribution are preserved in the adapted file.

The adapted module changes the anchor from `70` to `1000`, uses degree-26
Taylor bounds for the three numerical anchors, and proves the bound by
`1/r^12`. It replaces the newer derivative API `.fun_pow` with `.pow` and
an explicit `Pi.pow_apply` simplification for the pinned Lean 4.33.1 toolchain.

The module imports **only the project's pinned Mathlib**. It does not import
the upstream zero-free, explicit-formula, or prime-distribution development,
and its theorem does not assert a bound for the Chebyshev functions. The
independent source and literal contract compile with only `propext`,
`Classical.choice`, and `Quot.sound`. The separate
[explicit PNT integration](ExplicitPNT/PROVENANCE.md) records the selected
analytic sources, compatibility changes, and complete verification used by
`Laguerre/ExplicitChebyshev.lean`. The original `ExplicitPNTDecay` result
remains available as a Mathlib-only numerical lemma.

## Coarse coefficient used by the final prime estimate

[`Laguerre/CoarsePNTDecay.lean`](../Laguerre/CoarsePNTDecay.lean) is a separately
named adaptation of the same pinned monotonicity proof. It replaces the
first coefficient `463/10000` by `1/16` and the first decay rate `4/15`
by `1/10`, preserving the threshold `1000` and the conclusion `1/r^12`.
The first anchor uses a degree-50 Taylor lower bound; the other two
anchors use degree 26. The complete
zero mass is bounded analytically by `1/16` in the separate coarse
explicit-formula chain. The stronger numerical coefficient of the original
upstream theorem is neither weakened in place nor assumed.

For `r ≥ 1000`, the new elementary result is

$$
\frac1{16}e^{-r/10}+
\left(8+\frac34r\right)e^{-3r/8}+e^{-r^2}\le r^{-12}.
$$

This file also imports only the pinned Mathlib. Its literal numerical
contract and transitive standard-axiom check are included in the full
[effective Theorem 1.1 audit](../verification/AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md).
The smoothed-prime, psi, and theta conclusions are proved separately in
[`ExplicitChebyshev`](../Laguerre/ExplicitChebyshev.lean), using the actual
von Mangoldt primitive and Mathlib's actual Chebyshev functions.
