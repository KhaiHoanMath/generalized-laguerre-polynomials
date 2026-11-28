# Root-measure route through the pinned Mathlib Poisson formula

**Status update:** The general representing measure, absolute continuity, normalization, uniqueness, and all strict derivative signs are now proved in [RootModulusMain](../Laguerre/RootModulusMain.lean). [RootModulusDensity](../Laguerre/RootModulusDensity.lean) also identifies the constructed measure with the explicit boundary-density candidate and proves its transform and exact mass. See [ROOT_MEASURE_PROOF](ROOT_MEASURE_PROOF.md) for the completed construction. The dated investigation below records the earlier state; its then-unfinished representation steps are now superseded. The branch-specific exact support and strict mass bounds are also proved in [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean), with the near-origin phase labels identified in [RootOriginLabels](../Laguerre/RootOriginLabels.lean).

Date: 2026-11-28. This records the pinned Poisson dependency, a proved
quantitative boundary derivative estimate, and the sharp boundary-tail
lemma, together with a finite absolutely continuous boundary-density
candidate. It does not assert its representation identity or completion
of Theorem 1.3.

## An internal analytic dependency is already available

The pinned Mathlib revision
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
already contains both analytic and harmonic Poisson integral formulas:

- [`Analysis/Complex/Poisson.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Poisson.lean)
  proves `DiffContOnCl.circleAverage_poissonKernel_smul` and
  `DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul`.
- [`Analysis/Complex/Harmonic/Poisson.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Harmonic/Poisson.lean)
  proves `InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul`.

For example, the latter assumes that a real function is harmonic in an
open disk and continuous on its closure, and concludes

\[
f(w)=\operatorname{circleAverage}_{|\zeta-c|=R}
\frac{|\zeta-c|^2-|w-c|^2}{|\zeta-w|^2}\,f(\zeta),
\qquad |w-c|<R.
\]

These Mathlib results are now imported and used in the kernel-checked
local proofs in
[`HarmonicBoundaryDerivative.lean`](../Laguerre/HarmonicBoundaryDerivative.lean).
The additional pinned library dependencies were restored, with missing
prerequisites compiled from their source. The local Harnack and Hopf
endpoints have each passed `#print axioms`: their transitive dependencies
are only `propext`, `Classical.choice`, and `Quot.sound`. The previous
[external Herglotz review](ROOT_MEASURE_INPUT_REVIEW.md) remains a historical
source inspection; a general external Herglotz theorem is unnecessary
for this continuous-boundary Poisson route.

## A quantitative Hopf estimate is proved without a measure

For a harmonic function `u` continuous on the closed disk, nonnegative
on its boundary, `harmonic_lower_harnack` proves

\[
u(w)\ge\frac{R-|w-c|}{R+|w-c|}u(c),\qquad |w-c|<R.
\]

This follows by bounding the Poisson kernel pointwise and applying the
mean-value formula at the center. On the unit disk centered at `x+i`,
the point `x+iy`, `0<y<1`, has distance `1-y` from the center. Thus
`u(x+iy)≥y*u(x+i)/2`.

For a holomorphic function `f` on the upper half-plane, continuous on
its closure, with nonnegative imaginary part and real value at `x`, the
proved theorem `real_derivative_ge_half_im_of_upperHalfPlane` therefore
gives

\[
\operatorname{Re}f'(x)\ge\tfrac12\operatorname{Im}f(x+i).
\]

The derivative at `x` is an explicit hypothesis of this abstract lemma.
The open mapping theorem separately proves that a nonconstant such map
has strictly positive imaginary part in the interior. Consequently the
real derivative is strictly positive for nonconstant maps. No
Herglotz representation or measure-existence input occurs in these proofs.

## The sharp tail is now a separate local theorem

[`RootBoundarySupport.lean`](../Laguerre/RootBoundarySupport.lean) proves
`root_nonnegative_of_parameter_le_one_sub_degree`: every root is
nonnegative real when the real parameter satisfies `s≤1−n`, including
the endpoint. The proof is immediate from the already proved strict
annulus off the nonnegative axis, with degrees zero and one treated
explicitly.

`upper_modulus_im_eq_zero_on_sharp_tail` then proves
\[
\operatorname{Im}Q(t+i0)=0\qquad(t\le1-n)
\]
for every continuous square root of two actual upper-half-plane root
branches. It uses the proved continuous boundary extension and its square
identity. No ordering, regularity at the endpoint, or measure is assumed.
This sharpens the older exported tail `t≤−n` to the endpoint required for
support in `[0,n−1]`.

The same module also proves continuity of the reflected boundary datum
`t↦Im Q(−t+i0)` and `upper_modulus_boundary_im_support_subset`, placing
its function support inside `[0,n−1]` when positive-axis values are real.
This compact support assertion concerns a continuous function. In
particular continuity alone would not imply integrability after division
by `t` at zero. The next argument supplies that missing estimate.

## The candidate density and its endpoint integrability are proved

[`RootBoundaryDensity.lean`](../Laguerre/RootBoundaryDensity.lean) gives a
direct bound using the actual resolved polynomial, without a supplied
Puiseux expansion. For each `n>0`, the polynomial
`crossingScaling n 0 ρ` is monic of degree `n` for every complex `ρ`, and
all its coefficients are continuous in `ρ`. Its Cauchy root bound is
therefore bounded on `|ρ|≤1`. Choosing `ρ^n=−t` and using the proved
scaling identity gives a constant `C_n>0` such that

\[
|z|\le C_n t^{1/n}
\quad\text{for every root of }H_n(-t),\quad 0\le t\le1.
\]

The boundary square identity `Q²=F G` gives the same bound for `|Q(−t+i0)|`.
Consequently the function

\[
d(t)=\frac{\operatorname{Im}Q(-t+i0)}{\pi t}
\]

is dominated in absolute value near zero by
`(C_n/π)*t^(1/n−1)`. Since `1/n−1>−1`, this is integrable. Boundary
continuity proves integrability on the remaining compact interval.
The exact Lean endpoint is `integrableOn_rootModulusBoundaryDensity`.

`rootBoundaryCandidateMeasure` is Lebesgue measure on `[0,n−1]` weighted
by `ENNReal.ofReal d`. The module proves that this measure is finite,
absolutely continuous, and has no atoms, including at either endpoint.
For the normalized actual modulus, the already proved boundary sign
gives `d≥0` on this interval, so the positive-part convention does not
alter the intended density. The module does not identify the candidate's
total mass or prove that its transform equals the actual modulus excess.
The root bound, integrability, finite-measure, and no-atoms endpoints
have each passed a transitive axiom check allowing only `propext`,
`Classical.choice`, and `Quot.sound`.

## Earlier construction plan (superseded by the completed Cayley proof)

Write `E(w)=Q(w)−w`. The existing development supplies its holomorphy,
continuous finite upper boundary values, nonnegative imaginary part,
the positive-axis zero imaginary part, the real limit at infinity, and
the positive-axis limit `E(0)=0`.

A route using only the pinned library would still need the following
proved steps:

1. Compose with the Cayley map `w=i(1+z)/(1−z)`. Prove continuity on the
   entire closed unit disk after defining the value at `z=1` to be the
   infinity limit. This requires transferring the uniform interior
   infinity limit to the continuous real boundary extension.
2. Apply Poisson to the transformed imaginary part. Reconstruct the
   analytic function from that part, up to its real additive constant.
   Mathlib supplies analyticity of the Herglotz-kernel integral and the
   fact that an analytic function with constant real or imaginary part
   is constant on a connected open set.
3. Prove the boundary-circle to real-line change of variables and the
   kernel identity. The expected intermediate Stieltjes formula is
   `E(s)=E(∞)−(1/π)∫ Im Q(−t+i0)/(s+t) dt` for `s>0`, with the integral
   restricted to `[0,n−1]` by the sharp tail.
4. Identify the candidate's mass using the normalization `E(0)=0`.
   The weighted endpoint integrability is now proved independently,
   so dominated convergence can be applied to the preceding Stieltjes
   formula. This should give `∫d(t)dt=E(∞)` once that formula is established.
5. Rewrite the Stieltjes formula with that mass identity to obtain the
   required kernel `s/(s+t)` for the already constructed finite,
   absolutely continuous candidate. Then apply the existing uniqueness,
   mass, and higher-derivative theorems.

These transform-identity and mass-normalization steps have not been replaced
by a supplied representing-measure hypothesis or declared completed.

## Relation to the new Hermite jets and effectivity

The finite Hermite jet theorem proves the missing interpolation for the
imaginary quadratic block-height argument. Its finite coefficient data
do not themselves construct a positive representing measure. The
already available full-slit infinity limit and boundary continuity are
the relevant inputs to the Poisson route.

The jet denominator and coefficient bounds are explicit, but the current
uniform arithmetic endpoints still conclude `∃N, UniformFrom N`; they
do not export a numeral or an algorithm producing that threshold.
Likewise, the finite-group and generic-field results in
[`Effective.lean`](../Laguerre/Effective.lean) do not implement effective
Runge theory or enumerate exceptional integral specializations. Closing
finite jet rank does not by itself close those separate effectivity tasks.
