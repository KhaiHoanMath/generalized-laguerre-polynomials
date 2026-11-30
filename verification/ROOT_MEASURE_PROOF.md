# Proof of the root-modulus representation

The theorem `Laguerre.root_modulus_theorem` in
[`RootModulusMain.lean`](../Laguerre/RootModulusMain.lean) proves the
positive-measure and strict-derivative assertions of Theorem 1.3 for every
degree `n ≥ 2` and every continuous choice `f : ℝ → ℂ` of an actual root
of `H n s` on `s > 0`.

[`RootModulusSharpMain.lean`](../Laguerre/RootModulusSharpMain.lean)
also gives the explicit boundary density, exact support for each
near-origin phase label, and strict mass bounds. It imports the main
theorem and proves that every continuous actual branch belongs to the
ordered family used for these refinements.

The inputs of `root_modulus_theorem` are the degree bound, continuity on
the positive axis, and the actual polynomial root equations. No representing
measure, positivity assumption on boundary data, logarithmic estimate,
or asymptotic hypothesis is supplied by the caller.

## Exact conclusions

The theorem constructs a Hermite root `w` and a measure `μ` on the
subtype `Set.Icc (0 : ℝ) ((n : ℝ) - 1)`. It proves:

- `aeval w (Hermite.hermite n) = 0` and `w.re = 0`;
- `aeval |w.im| (Polynomial.hermite n) = 0` for Mathlib's actual
  probabilists' Hermite polynomial over `ℝ`;
- the actual root-scaling limit
  `(f(s) + s) / sqrt(s) → w` as `s → +∞`, identifying the corresponding
  Hermite zero;
- the actual root remainder `f(s)=-s+w*sqrt(s)+O(1)`;
- `IsFiniteMeasure μ` and absolute continuity with respect to Lebesgue
  measure on this interval;
- zero mass at the endpoint `0`;
- total mass
  `ENNReal.ofReal (((n : ℝ) - 1) / 3 + w.im ^ 2 / 6)`;
- for every `s > 0`,
  `‖f s‖ = s + bernsteinExcess μ s`, where
  `bernsteinExcess μ s = ∫ t, s / (s + (t : ℝ)) ∂μ`;
- uniqueness among all finite nonnegative Borel measures on the same
  interval with this transform, without requiring absolute continuity
  of a competing measure;
- smoothness of `s ↦ ‖f s‖ - s` on the positive axis;
- for every natural number `r` and every `s > 0`,
  `0 < (-1 : ℝ)^r * iteratedDeriv (r+1) (fun s => ‖f s‖ - s) s`;
- strict increase and strict concavity of the excess.

The internal Hermite normalization has generating series
`exp(T*u + u²/2)` and purely imaginary roots. Thus the paper's absolute
real Hermite zero has square `w.im²`. The constructed `w` is identified by
the actual root-scaling limit, obtained from continuity of the Hermite
germ under `v = 1/sqrt(s)` in `HermiteScalingLimit.lean`. The
coverage theorem in `HermiteCoverage.lean` carries this limit together
with the modulus expansion and its `O(1/s)` remainder.

`HermiteProbabilists.lean` proves the exact rotation to Mathlib's
probabilists' normalization. The absolute zero is `ξ = |w.im|`; the
signed value `w.im` distinguishes the upper and lower conjugate branches.
The asymptotic term is `+i*ξ*sqrt(s)` for the upper branch and its negative
for the lower branch. The real branch in odd degree has `ξ=0`.
`RootHermiteRemainder.lean` constructs an analytic Hermite germ through
the prescribed root and proves convergence of its
centered remainder to the derivative of that germ at zero. Uniqueness of
the scaling limit identifies the same `w`, yielding the main theorem's
explicit `O(1)` characterization.

The measure's pushforward from the interval subtype to `ℝ` has support
contained in `[0,n-1]`. `RootModulusDensity.lean` identifies the
constructed measure with the explicit boundary-density candidate.
`RootModulusExactSupport.lean` proves the branch-dependent exact support,
and `RootModulusSharpMain.lean` assembles this conclusion with the actual
Hermite mass, transform, and strict mass bounds. All strict inequalities
are stated for `s>0`. The restriction `n≥2` is essential: at degree one,
the modulus is `s` and its excess is identically zero.

## Identification of the explicit density

For the normalized analytic modulus `q`, the candidate on `[0,n-1]` is

$$
 d\mu(t)=\rho(t)\,dt,\qquad
 \rho(t)=\frac{\operatorname{Im}q(-t+i0)}{\pi t}\quad(t>0).
$$

Here `q(-t+i0)` is the continuous upper boundary value
`upperRootExtension q (-(t : ℂ))`. The value assigned to the density
at zero does not change the measure. `RootBoundaryDensity.lean` proves
integrability at zero from a uniform `O(t^(1/n))` root bound; boundary
continuity gives integrability on the rest of the compact interval.
Nonnegativity follows from the proved boundary-sign theorem for the
actual normalized modulus.

`RootModulusDensity.lean` proves that the angular Cayley coordinate maps
`(0,2π)` onto the real axis and has absolute Jacobian `(1+T²)/2`.
The full nonnegative-integral change of variables cancels this Jacobian
against the circle weight. It gives Stieltjes density `Im(F(-t))/π`
and Bernstein density `Im(F(-t))/(π*t)` for the generic boundary datum.
The clipping map changes only points where the datum vanishes, and the
interval-subtype transport preserves the exact measure identity.

For the actual modulus, `actualRootModulus_bernsteinMeasure_eq_candidate`
identifies the constructed measure with `rootBoundaryCandidateMeasure`.
`actualRootModulus_candidate_spec` then proves the candidate's finiteness,
exact Hermite mass, and Bernstein transform. `OrderedModulusCandidate.lean`
discharges these hypotheses for every member of the actual ordered
family: global root uniqueness and uniqueness of the normalized square
root identify the branch with its Hermite continuation.

## Exact support and strict mass bounds

The following additional steps prove the exact-support proposition.

1. `RootBoundaryExactCount.lean` uses the proved positive-root count on
   `(-k,1-k)`. A bijection with the labels whose carried angle is `2π`
   proves that exactly `k` labels have escaped and exactly `n-k` remain.
2. `RootBoundaryStrictAngles.lean` proves that the angle sum of an
   originally complementary pair lies strictly between `2π` and `4π`
   precisely when at least one label remains active. The normalized
   paired modulus therefore has strictly positive imaginary part in
   that case, and zero imaginary part once both labels have escaped.
3. `RootBoundarySharpDensity.lean` applies this to every interval
   `(m,m+1)` in the density coordinate. For label `i`, put
   `L=n-1-min(i,n-1-i)`. The density is strictly positive on each such
   interval with `m∈ℕ` and `m<L`, and vanishes for `t≥L`. Continuity
   includes the singular integer parameters in the vanishing statement.
   It also vanishes for `t≤0`.
4. Removing the countable integer set gives the exact almost-everywhere
   criterion `density(t)≠0 ↔ 0<t<L`. The candidate's pushforward from
   the interval subtype to the real line equals this full real density
   measure. `BoundaryDensitySupport.lean` identifies its null sets with
   those of Lebesgue measure restricted to `(0,L)`, proving that its
   topological support is the closure `[0,L]`. Thus positivity on the
   whole open support interval is an almost-everywhere assertion;
   the pointwise result applies to its noninteger points. The absence
   of endpoint atoms is consistent with both endpoints belonging to
   the topological support.
5. `RootOriginLabels.lean` proves that the carried argument of label `i`
   tends to `(2i+1)π/n` at zero. This is the exact near-origin phase
   labeling in the manuscript. For the smaller conjugate label
   `j=min(i,n-1-i)`, the support endpoint is therefore `n-1-j`, including the middle
   real branch in odd degree. The mass uses the Hermite zero identified
   by the same branch's scaling limit.
6. `BernsteinSharpMassBounds.lean` integrates the strict kernel
   inequalities on `0<t<L`. Positive total mass and finiteness give
   `mass*s/(s+L)<excess(s)<mass` for every `s>0`. Both hypotheses and
   full measure on the open interval are proved for the actual
   boundary-density candidate.

The combined theorem is
`OrderedRootLogFamily.sharp_root_modulus_theorem` in
`RootModulusSharpMain.lean`. Its inputs are an actual ordered root/log
family, a degree at least two, and a label. The existence theorem
`exists_orderedRootLogFamily` supplies such a family in every degree
at least two. `exists_ordered_root_branch_eq` also identifies every
continuous actual positive-axis branch with one of these indexed branches.
The theorem does not assume a measure, a representation,
a boundary-sign result, or Hermite asymptotics.

## Construction and analytic reconstruction

For an actual normalized modulus continuation `q`, put
`E(z) = upperSlitExtension q z - z`. The root-family results
give holomorphicity above the real axis, continuity on the closed upper
half-plane, nonnegative imaginary boundary values, vanishing imaginary
boundary values outside `[-(n-1),0]`, and a real finite Hermite limit at
infinity. They also prove `E(s) → 0` as `s ↓ 0`.

The proof reconstructs `E` directly from those boundary values.

1. **Compactification.** `HalfPlaneCompactification.lean` proves that a
   finite uniform limit at infinity in the open upper half-plane extends
   to its continuous closed-half-plane boundary values. The Cayley map
   `C(z) = i(1+z)/(1-z)` therefore pulls `E` back to a function
   holomorphic on the disk and continuous on the closed disk, with the
   prescribed value at the point `z=1`.

2. **Schwarz formula.** `DiskSchwarzRepresentation.lean` derives Schwarz
   reconstruction from Mathlib's Poisson formula. The Herglotz-kernel
   average has real part equal to the original imaginary part. The open
   mapping theorem makes the remaining real-valued holomorphic
   difference constant. `HalfPlaneSchwarz.lean` transports this identity
   through the Cayley map and proves the exact kernel identity

   ```text
   i K(C⁻¹(z), C⁻¹(-t)) = t - (1+t²)/(z+t).
   ```

3. **A finite positive Stieltjes measure.**
   `BoundaryCircleMeasure.lean` defines normalized angular measure
   explicitly as `(2π)⁻¹` times the pushforward of Lebesgue measure on
   `(0,2π]`. `HalfPlaneStieltjes.lean` weights it by
   `(1+t²) u`, where `u` is the continuous nonnegative imaginary boundary
   datum and `t` is the negative real Cayley coordinate, then pushes it
   to `[0,L]`. A globally defined clipped coordinate is used, and the
   proof establishes that clipping changes the coordinate only where
   `u=0`. This produces a finite positive measure `ν`, with no atom at
   zero, and the full complex identity

   ```text
   E(z) = A - ∫ t, 1/(z+t) ∂ν                 (Im z > 0).
   ```

4. **The positive axis and infinity.**
   `HalfPlaneStieltjesReal.lean` takes the boundary limit at every `s>0`
   by dominated convergence, using the bound `|1/(z+t)| ≤ 1/s` for
   vertical approaches to `s`. A second dominated-convergence argument
   makes the resolvent tend to zero at positive infinity, identifying
   `A` with the given Hermite constant `θ`.

5. **Normalization at zero.** `StieltjesNormalization.lean` starts with
   the finite limit of `∫ 1/(s+t) dν` at zero and the proved absence of a
   zero atom. Fatou's lemma first proves that `1/t` is integrable;
   dominated convergence then identifies its integral with `θ`.
   Consequently `μ = (1/t)ν` is finite, has mass `θ`, and satisfies

   ```text
   E(s) = ∫ t, s/(s+t) ∂μ                    (s > 0).
   ```

   Integrability of the singular weight is a conclusion of this step,
   rather than a representability assumption.

6. **Absolute continuity.** `BoundaryCayleyJacobian.lean` proves that the
   angular coordinate

   ```text
   T(θ) = -Re C(exp(iθ)) = sin θ/(1-cos θ)
   ```

   has derivative `-1/(1-cos θ)` and is strictly decreasing on
   `(0,2π)`. Mathlib's one-dimensional Jacobian theorem shows that
   preimages of Lebesgue null sets are null on that interval.
   `HalfPlaneBoundaryAbsoluteContinuity.lean` transfers this fact to
   the weighted circle measure. The single angular endpoint is null,
   and the datum vanishes wherever clipping would otherwise create
   endpoint atoms. Thus `ν`, and then its inverse-weighted measure
   `μ`, are absolutely continuous.

## Every continuous actual root branch

`RootModulusStieltjes.lean` supplies all the generic analytic and
boundary hypotheses from actual Laguerre root equations.
`RootModulusBernstein.lean` performs the normalization and establishes
existence and uniqueness through any prescribed root at a positive
parameter. `RootModulusMeasure.lean` adds absolute continuity and exposes the actual
root-scaling limit identifying the Hermite zero in the mass formula.

`RootModulusConsequences.lean` transfers the representation to any
continuous positive-axis root choice by uniqueness of continuation.
It also transfers the Bernstein derivative identities to that
actual modulus excess. The total mass is strictly positive for `n≥2`,
and the zero atom is absent, so the positive mass away from zero makes
every alternating derivative inequality strict.

The final assembly is `root_modulus_theorem` in
`RootModulusMain.lean`. General uniqueness is
`measure_eq_of_bernsteinExcess_eq`: equal transforms imply equal moments,
and polynomial approximation determines the finite measures.

## Verification

Verification uses Lean 4.33.1 and the repository's pinned Mathlib, with
the compiler and axiom checks described in the
[verification guide](README.md). The primary imported analytic
inputs are Mathlib's Poisson formula, the open mapping theorem,
one-dimensional change of variables, Fatou's lemma, and dominated
convergence. The mathematical proof above is implemented in the
repository; it is not supplied through an external representation
assumption.
