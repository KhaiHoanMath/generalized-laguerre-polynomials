import Laguerre.BernsteinAnalysis

/-!
# From the Hermite root asymptotic to the mass of the measure

The limiting-excess corollary uses a second-order norm calculation after the
first two terms of a root branch are known. This file proves that calculation
as a general statement about complex-valued functions. It does not assume
the desired modulus limit, and it does not assert that the Laguerre root
branches or their representing measures have already been constructed.
-/

namespace Laguerre

open Filter MeasureTheory Set
open scoped Topology

/-- A first-order asymptotic for the square of a nonnegative function gives
its excess over the parameter. Rationalization avoids subtracting two
divergent limits. -/
theorem excess_limit_of_square_asymptotic (q : ℝ → ℝ) (θ : ℝ)
    (hq : ∀ᶠ s in atTop, 0 ≤ q s)
    (hsq : Tendsto (fun s => (q s^2-s^2)/s) atTop (𝓝 (2*θ))) :
    Tendsto (fun s => q s-s) atTop (𝓝 θ) := by
  let A := fun s => (q s^2-s^2)/s
  have hA : Tendsto A atTop (𝓝 (2*θ)) := hsq
  have hzero : Tendsto (fun s => A s/s) atTop (𝓝 (0 : ℝ)) :=
    hA.div_atTop tendsto_id
  have hden : Tendsto (fun s => Real.sqrt (1+A s/s)+1) atTop (𝓝 (2 : ℝ)) := by
    simpa only [add_zero, Real.sqrt_one, show (1 : ℝ)+1=2 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).sqrt.add_const 1
  have hlim : Tendsto (fun s => A s/(Real.sqrt (1+A s/s)+1)) atTop (𝓝 θ) := by
    convert hA.div hden (by norm_num : (2 : ℝ) ≠ 0) using 1
    · rfl
    · congr 1
      ring
  apply hlim.congr'
  filter_upwards [hq, eventually_gt_atTop (0 : ℝ)] with s hqs hs
  have hs0 : s ≠ 0 := hs.ne'
  have hsquare : 1+A s/s = (q s/s)^2 := by
    dsimp [A]
    field_simp
    ring
  rw [hsquare, Real.sqrt_sq (div_nonneg hqs hs.le)]
  symm
  apply (eq_div_iff (show q s/s+1 ≠ 0 by positivity)).mpr
  dsimp [A]
  field_simp
  ring

/-- If the real correction converges to `b` and the imaginary part has
leading coefficient `ξ` at scale `sqrt s`, the modulus excess tends to
`ξ²/2-b`. These are the two components of the Hermite branch expansion. -/
theorem norm_excess_limit_of_components (α : ℝ → ℂ) (b ξ : ℝ)
    (hre : Tendsto (fun s => (α s).re+s) atTop (𝓝 b))
    (him : Tendsto (fun s => (α s).im/Real.sqrt s) atTop (𝓝 ξ)) :
    Tendsto (fun s => ‖α s‖-s) atTop (𝓝 (ξ^2/2-b)) := by
  apply excess_limit_of_square_asymptotic (fun s => ‖α s‖) (ξ^2/2-b)
    (Eventually.of_forall (fun _ => norm_nonneg _))
  have hlim : Tendsto
      (fun s => ((α s).re+s)^2/s - 2*((α s).re+s) +
        ((α s).im/Real.sqrt s)^2) atTop (𝓝 (2*(ξ^2/2-b))) := by
    convert ((hre.pow 2).div_atTop tendsto_id).sub (hre.const_mul 2) |>.add (him.pow 2)
      using 1
    · rfl
    · congr 1
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : s ≠ 0 := hs.ne'
  rw [div_pow, Real.sq_sqrt hs.le]
  have hnorm : ‖α s‖^2 = (α s).re^2 + (α s).im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  field_simp
  ring

/-- The two component limits in the manuscript give its exact measure-mass
formula once the representing measure is known. In particular, the mass
formula itself is not an additional hypothesis. -/
theorem bernstein_mass_from_hermite_asymptotic {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ] (α : ℝ → ℂ)
    (n : ℕ) (ξ : ℝ)
    (hrep : ∀ s > 0, ‖α s‖ = s + bernsteinExcess μ s)
    (hre : Tendsto (fun s => (α s).re+s) atTop (𝓝 ((ξ^2-(n:ℝ)+1)/3)))
    (him : Tendsto (fun s => (α s).im/Real.sqrt s) atTop (𝓝 ξ)) :
    (μ univ).toReal = ((n:ℝ)-1)/3 + ξ^2/6 := by
  apply bernstein_mass_of_modulus_asymptotic μ (fun s => ‖α s‖) hrep
  convert norm_excess_limit_of_components α ((ξ^2-(n:ℝ)+1)/3) ξ hre him using 1
  congr 1
  ring

end Laguerre
