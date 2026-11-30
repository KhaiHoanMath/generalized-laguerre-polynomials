# Elementary exponential-decay adaptation

[`Laguerre/CoarsePNTDecay.lean`](../Laguerre/CoarsePNTDecay.lean) adapts the
elementary monotonicity argument from David Sanftenberg's
`RosserSchoenfeldSmoothingBudget.lean` in
[RiemannGaussian](https://github.com/dbsanfte/RiemannGaussian), under the
[Apache 2.0 license](RiemannGaussian_LICENSE).

- Pinned revision: `bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`.
- [Original source](https://github.com/dbsanfte/RiemannGaussian/blob/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6/RiemannGaussian/RosserSchoenfeldSmoothingBudget.lean).
- Original Git blob SHA: `5f0f35ccced471e8bf13e5a723164e59bcdffbed`.
- The original copyright and author attribution are preserved in the adapted file.

## Adaptation and exact conclusion

The adaptation changes the anchor to `1000`, the first coefficient to
`1/16`, and the first decay rate to `1/10`. It proves a bound by `1/r^12`.
The first anchor uses a degree-50 Taylor lower bound; the other two use
degree 26. The proof uses the derivative API available in the pinned
Lean 4.33.1 toolchain. The sharper upstream theorem remains unchanged.

For `r ≥ 1000`, the retained elementary result is

$$
\frac1{16}e^{-r/10}+
\left(8+\frac34r\right)e^{-3r/8}+e^{-r^2}\le r^{-12}.
$$

The module imports only the project's pinned Mathlib. Its theorem is an
exponential-decay estimate; the smoothed-prime, psi, and theta conclusions
are proved separately in
[`ExplicitChebyshev`](../Laguerre/ExplicitChebyshev.lean), using the actual
von Mangoldt primitive and Mathlib's Chebyshev functions. The coarse
explicit-formula proof bounds the full zero mass analytically by `1/16`.

The [explicit PNT provenance](ExplicitPNT/PROVENANCE.md) records the selected
analytic sources and compatibility changes. The
[complete verification command](../verification/README.md) builds the
integrated proof and checks every declaration's transitive axioms.
