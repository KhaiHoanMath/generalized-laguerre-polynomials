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
`Classical.choice`, and `Quot.sound`. Any future analytic PNT integration
requires its own compatibility review and complete proof audit.
