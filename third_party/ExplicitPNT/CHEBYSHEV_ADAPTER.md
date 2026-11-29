# Explicit Chebyshev adapter and numerical constants

[`Laguerre/ExplicitChebyshev.lean`](../../Laguerre/ExplicitChebyshev.lean)
adapts the first prime-error arguments from David Sanftenberg's Apache-2.0
RiemannGaussian development at commit
`bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`. The original copyright and
author attribution are retained in the file.

| Pinned upstream source | Original Git blob SHA-1 |
| --- | --- |
| [`ZetaRieszJointPrimeError.lean`](https://github.com/dbsanfte/RiemannGaussian/blob/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6/RiemannGaussian/ZetaRieszJointPrimeError.lean) | `5e7e054fe5b530af795bed2f06657e95c314c23b` |
| [`RosserSchoenfeldChebyshevBudget.lean`](https://github.com/dbsanfte/RiemannGaussian/blob/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6/RiemannGaussian/RosserSchoenfeldChebyshevBudget.lean) | `dc1c75e376298c9f403be649bdd6d30a540cdb26` |
| [`RosserSchoenfeldSmoothingBudget.lean`](https://github.com/dbsanfte/RiemannGaussian/blob/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6/RiemannGaussian/RosserSchoenfeldSmoothingBudget.lean) | `5f0f35ccced471e8bf13e5a723164e59bcdffbed` |

The first source supplies the smoothed-error, moving-endpoint desmoothing,
and proper-prime-power argument. The four elementary exponential and
logarithmic inequalities from the second source are retained in the
separate namespace `Laguerre.ExplicitPNT.DesmoothingBudget`; importing
its original convenience wrapper would introduce an unnecessary stronger
zero-free dependency.

The separate [coarse analytic adapters](coarse-adapters/README.md) supply
the full-zero mass coefficient `1/16` and the half-logarithm strip.
The final numerical proof uses rate `1/10` at `r ≥ 1000`, with a degree-50
Taylor bound for its first anchor and degree-26 bounds for the other two.
Its [decay provenance](../ExplicitPNTDecay_PROVENANCE.md) records the
adaptation of the third source.

The argument retains the actual finite von Mangoldt primitive and both
moving endpoints. It proves smoothed error `exp t/t^6` from `t ≥ 1000000`,
then `4*exp t/t^2` for Mathlib's actual psi function and `5*exp t/t^2`
for its actual theta function from `t ≥ 2000000`. The real-cutoff theorem
substitutes `t = log x` and has no additional hypothesis beyond
`exp 2000000 ≤ x`.

All constants, the literal theta statement, and transitive axioms are
checked in the [full normal audit](../../verification/AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md).
The [source manifest](../../verification/EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256)
identifies the exact integrated proof, including these separate elementary
adapters. The upstream license is preserved at
[`RiemannGaussian/LICENSE`](../../RiemannGaussian/LICENSE).
