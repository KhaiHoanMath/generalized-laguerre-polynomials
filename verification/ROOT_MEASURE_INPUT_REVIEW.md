# Review of a possible Herglotz–Poisson dependency

**Current status:** The representation, absolute continuity, exact density, branch-specific support, and strict mass bounds have since been proved internally; see [ROOT_MEASURE_PROOF](ROOT_MEASURE_PROOF.md). The dated external-dependency investigation below is retained as a historical record. Its proposed external theorem is not used.

Date: 2026-11-27. Scope: bounded inspection of primary source code.

**No external theorem reviewed here is imported into this project. This review
does not complete general root-measure existence, absolute continuity, or
Theorem 1.3.** It records a concrete dependency and a possible construction for
future work. The external sources were read, not rebuilt or kernel-audited in
this project's environment.

## Reproducible source pin

- Repository: [seb488/LeanComplexAnalysis](https://github.com/seb488/LeanComplexAnalysis).
- Inspected commit: [`266c59724ff6c44f18f0fcb167151ae7b69e4ded`](https://github.com/seb488/LeanComplexAnalysis/commit/266c59724ff6c44f18f0fcb167151ae7b69e4ded).
- External Lean: `leanprover/lean4:v4.28.0-rc1`.
- External Mathlib: `5352afccd6866369be9de43f5b7ec47203555f44`.
- This project's Lean: `leanprover/lean4:v4.33.1`.
- This project's Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- [External license](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/LICENSE): Apache 2.0; the inspected source headers also name that license.

The external version information comes from its pinned
[toolchain](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/lean-toolchain)
and [manifest](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/lake-manifest.json).
A port, compilation, and transitive `#print axioms` audit are required before
any imported result can count as a verified dependency here.

## Actual theorem and project-local import closure

The principal analytic theorem has the following statement:

```lean
theorem HerglotzRiesz_representation_analytic
    (p : ℂ → ℂ)
    (hp_analytic : AnalyticOn ℂ p (ball (0 : ℂ) 1))
    (hp0 : p 0 = 1)
    (h_real_pos : MapsTo p (ball (0 : ℂ) 1)
      {w : ℂ | 0 < w.re}) :
    ∃! μ : ProbabilityMeasure (sphere (0 : ℂ) 1),
      ∀ z ∈ ball (0 : ℂ) 1,
        p z = ∫ x : sphere (0 : ℂ) 1, (x + z) / (x - z) ∂μ
```

Thus positivity is strict in the open disc. Boundary continuity and the
existence of a representing measure are **not** hypotheses. The harmonic
version assumes `HarmonicOnNhd u (ball 0 1)`, `u 0 = 1`, and strict positivity
there, and concludes a unique probability measure with the Poisson kernel.

The entire project-local import closure consists of these three pinned files:

| File | Source lines | Role |
| --- | ---: | --- |
| [HerglotzRieszRepresentations.lean](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/ComplexAnalysis/Harmonic/Positive/HerglotzRieszRepresentations.lean) | 1180 | Existence and final analytic/harmonic statements |
| [HerglotzRieszUnique.lean](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/ComplexAnalysis/Harmonic/Positive/HerglotzRieszUnique.lean) | 506 | Uniqueness through moments and Stone–Weierstrass |
| [PoissonIntegral.lean](https://github.com/seb488/LeanComplexAnalysis/blob/266c59724ff6c44f18f0fcb167151ae7b69e4ded/ComplexAnalysis/Harmonic/PoissonIntegral.lean) | 492 | Poisson integral formula |

The latter two files import only Mathlib. Across these three files, inspection
found no `sorry`, `admit`, custom `axiom`, `unsafe`, `native_decide`,
`implemented_by`, or extra section hypotheses. The principal declarations have
proof bodies. This is a source-level observation, not a compiled axiom report.

Existence uses weak-* compactness of positive functionals, a convergent
subsequence, Mathlib's `RealRMK.rieszMeasure`, and the Poisson formula. It proves
mass one and identifies the analytic function from its real part. The
representing measure is constructed, rather than supplied as an input.

The [Zulip discussion](https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Possible.20PR.3A.20Poisson.20integral.20and.20Herglotz.20representation.html)
also flags a `SigmaCoeffBound` axiom in an unfinished Bieberbach development.
That module is outside the three-file import closure above. Its presence
elsewhere in the repository does not itself establish an axiom dependency of
these Herglotz theorems.

## Possible application to an actual Laguerre modulus

Write `E(w) = Q(w) - w` for an actual normalized modulus branch. The present
project proves its analytic continuation, nonnegative upper-half-plane
imaginary part, continuous finite boundary values, and a real limit at infinity.
For the Cayley map `w = i(1+z)/(1-z)`, the normalized function

\[
p(z)=\frac{-i(E(w)-\operatorname{Re}E(i))}{\operatorname{Im}E(i)}
\]

would have `p(0)=1`. Applying the analytic Herglotz theorem would first require
a formal strict-positivity argument, using nonconstancy and a strong minimum
principle. The resulting circle measure would still need transformation and
support analysis; it is not already the manuscript's measure on `[0,n-1]`.

A potentially shorter route uses only `PoissonIntegral.lean`. Its analytic
Poisson formula assumes analyticity on the open disc and continuity on the
closed disc. The existing boundary extension and the real full-slit limit of
`E` suggest a continuous Cayley-transformed extension at the point representing
infinity. This could construct an absolutely continuous boundary measure
directly, without the general Herglotz existence argument.

## Remaining proof obligations

1. Formalize the Cayley map and the transformed closed-disc continuity,
   including transfer of the infinity limit to the closed boundary extension.
2. Prove the circle-to-real-line change of variables, kernel identities, and
   the analytic reconstruction from the boundary imaginary part.
3. Prove the sharp zero boundary tail for real parameters `x ≤ -(n-1)`.
   The exported `boundary_modulus_im_eq_zero_on_tail` currently gives `x ≤ -n`;
   exact root counts on the intervening interval are available for a sharper
   corollary, but that corollary is not supplied by this review.
4. Establish the proposed density
   `dμ(t) = Im Q(-t+i0)/(π*t) dt` on `0 < t < n-1`, with zero density outside.
   Prove integrability at zero, finiteness, positivity, and absolute continuity.
   The limit `E(0)=0` and monotone convergence suggest the normalization step;
   they do not replace its formal proof.
5. Derive `Q(s)=s+∫ s/(s+t) dμ(t)` and connect it to the project's
   representation interface, then apply the existing uniqueness, mass, and
   derivative results. Handle endpoint support explicitly; density on the open
   interval alone does not exclude additional endpoint atoms.

This is a viable dependency candidate and construction plan. All obligations
above remain outside the completed formalization unless discharged elsewhere
by separately compiled theorems.
