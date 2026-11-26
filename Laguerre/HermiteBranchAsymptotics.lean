import Laguerre.RootRepContinuation
import Laguerre.Hermite
import Laguerre.BernsteinAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Laguerre.HermiteScalingDerivative

/-!
# The first two terms of the analytic root branches at infinity

Implicit differentiation of the scaled polynomial gives the real correction
to each Hermite root. Restricting the analytic germ to positive real scaling
parameters then produces the component limits needed for the exact mass
of a representing measure.
-/

namespace Laguerre

open Polynomial Filter Set
open scoped Topology

/-- An implicit polynomial root branch has the expected derivative with
respect to its parameter. Both partial derivatives are derived from the
joint analytic map and the chain rule. -/
theorem analytic_polynomial_root_branch_with_derivative {P : ℂ → ℂ[X]} {z a : ℂ}
    (hA : AnalyticAt ℂ (fun w : ℂ × ℂ => (P w.1).eval w.2) (0,z))
    (hz : (P 0).IsRoot z) (hd : (derivative (P 0)).eval z ≠ 0)
    (hp : HasDerivAt (fun v : ℂ => (P v).eval z) a 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      HasDerivAt f (-a/(derivative (P 0)).eval z) 0 ∧
      (∀ᶠ v in 𝓝 0, (P v).IsRoot (f v)) := by
  obtain ⟨f, hf, hf0, hroot, _⟩ := analytic_polynomial_root_branch hA hz hd
  let F := fun w : ℂ × ℂ => (P w.1).eval w.2
  let D := fderiv ℂ F (0,z)
  have hF : HasFDerivAt F D (0,z) := hA.hasStrictFDerivAt.hasFDerivAt
  have hparam : D (1,0) = a := by
    have hslice : HasFDerivAt (fun v : ℂ => (v,z))
        (ContinuousLinearMap.inl ℂ ℂ ℂ) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const z 0)
    have hc : HasFDerivAt (fun v : ℂ => (P v).eval z)
        (D.comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) 0 := by
      simpa only [Function.comp_def, F] using! hF.comp (0 : ℂ) hslice
    have he := hc.unique hp.hasFDerivAt
    simpa using congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) he
  have hrootvar (y : ℂ) : D (0,y) = y*(derivative (P 0)).eval z := by
    have hslice : HasFDerivAt (fun v : ℂ => ((0 : ℂ),v))
        (ContinuousLinearMap.inr ℂ ℂ ℂ) z :=
      (hasFDerivAt_const 0 z).prodMk (hasFDerivAt_id z)
    have hc : HasFDerivAt (fun v : ℂ => (P 0).eval v)
        (D.comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) z := hF.comp z hslice
    have he := hc.unique ((P 0).hasDerivAt z).hasFDerivAt
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => T y) he
  have hfd := hf.differentiableAt.hasDerivAt
  have houter : HasFDerivAt F D (0,f 0) := by simpa only [hf0] using hF
  have hcomp : HasFDerivAt (fun v : ℂ => F (v,f v))
      (D.comp ((ContinuousLinearMap.id ℂ ℂ).prod
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv f 0)))) 0 :=
    by simpa only [Function.comp_def] using!
      houter.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).prodMk hfd.hasFDerivAt)
  have hzero : HasFDerivAt (fun v : ℂ => F (v,f v)) (0 : ℂ →L[ℂ] ℂ) 0 := by
    apply (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hroot] with v hv
    exact hv.eq_zero
  have hsum : D (1,deriv f 0) = 0 := by
    simpa using congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) (hcomp.unique hzero)
  have hsplit : (1,deriv f 0) = ((1 : ℂ),0)+(0,deriv f 0) := by ext <;> simp
  rw [hsplit, map_add, hparam, hrootvar] at hsum
  have hderiv : deriv f 0 = -a/(derivative (P 0)).eval z := by
    apply (eq_div_iff hd).mpr
    linear_combination hsum
  exact ⟨f, hf, hf0, hfd.congr_deriv hderiv, hroot⟩

/-- The Hermite differential equation gives the third derivative at a
root without division by lower-index Hermite values. -/
theorem hermite_third_derivative_at_root {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    aeval z (derivative^[3] (Hermite.hermite n)) =
      ((n : ℂ)-1+z^2) * aeval z (derivative (Hermite.hermite n)) := by
  have h2 : aeval z (derivative^[2] (Hermite.hermite n)) =
      -z * aeval z (derivative (Hermite.hermite n)) := by
    rw [show 2=0+2 from rfl, Hermite.hermite_derivative_recurrence]
    simp [hz]
  rw [show 3=1+2 from rfl, Hermite.hermite_derivative_recurrence]
  simp only [map_add, map_mul, map_neg, map_sub, map_natCast, aeval_X,
    Function.iterate_one, h2]
  ring

/-- Every Hermite root determines an actual analytic scaled Laguerre root
with the first correction prescribed by the Hermite differential equation. -/
theorem analytic_hermiteScaling_root {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      HasDerivAt f (-((n : ℂ)-1+z^2)/3) 0 ∧
      (∀ᶠ v in 𝓝 0, (hermiteScaling n v).IsRoot (f v)) := by
  have hz' : (hermiteScaling n 0).IsRoot z := by
    simpa only [IsRoot.def, hermiteScaling_zero, ← algebraMap_int_eq, eval_map_algebraMap] using hz
  have hD : (derivative (hermiteScaling n 0)).eval z =
      aeval z (derivative (Hermite.hermite n)) := by
    simp only [hermiteScaling_zero, derivative_map, ← algebraMap_int_eq, eval_map_algebraMap]
  have hd := Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz
  obtain ⟨f, hf, hf0, hf', hroot⟩ := analytic_polynomial_root_branch_with_derivative
    (analyticAt_hermiteScaling_eval n (0,z)) hz' (hD ▸ hd)
      (hasDerivAt_hermiteScaling_parameter n z)
  refine ⟨f, hf, hf0, hf'.congr_deriv ?_, hroot⟩
  rw [hD, hermite_third_derivative_at_root hz]
  field_simp

/-- Undo the Hermite scaling along positive real parameters. -/
noncomputable def hermiteBranchAtInfinity (f : ℂ → ℂ) (s : ℝ) : ℂ :=
  (Real.sqrt s : ℂ) * f (((Real.sqrt s)⁻¹ : ℝ) : ℂ) - (s : ℂ)

/-- A differentiable germ at a purely imaginary root gives the two
component asymptotics after undoing the Hermite scaling. -/
theorem hermiteBranchAtInfinity_components {f : ℂ → ℂ} {z b : ℂ}
    (hf : HasDerivAt f b 0) (hf0 : f 0 = z) (hzre : z.re = 0) :
    Tendsto (fun s => (hermiteBranchAtInfinity f s).re+s) atTop (𝓝 b.re) ∧
    Tendsto (fun s => (hermiteBranchAtInfinity f s).im/Real.sqrt s)
      atTop (𝓝 z.im) := by
  have hu : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  have hr : HasDerivAt (fun t : ℝ => f (t : ℂ)) b 0 := by
    simpa only [Complex.ofReal_zero] using hf.comp_ofReal (z := (0 : ℝ))
  have hslope := hr.tendsto_slope_zero_right.comp hu
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hslope
  have huC : Tendsto (fun s : ℝ => (((Real.sqrt s)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hu.mono_right nhdsWithin_le_nhds)
  have hv := hf.continuousAt.tendsto.comp huC
  have him := Complex.continuous_im.continuousAt.tendsto.comp hv
  constructor
  · simpa [hermiteBranchAtInfinity, Function.comp_def, hf0, hzre] using hre
  · apply (show Tendsto (fun s : ℝ => (f (((Real.sqrt s)⁻¹ : ℝ) : ℂ)).im)
        atTop (𝓝 z.im) by simpa only [hf0, Function.comp_def] using him).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    simp [hermiteBranchAtInfinity, mul_div_cancel_left₀ _ hsq]

/-- The scaled branch solves the original Laguerre equation for every
sufficiently large positive real parameter. -/
theorem hermiteBranchAtInfinity_isRoot {n : ℕ} {f : ℂ → ℂ}
    (hroot : ∀ᶠ v in 𝓝 0, (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ s : ℝ in atTop, (H n (s : ℂ)).IsRoot (hermiteBranchAtInfinity f s) := by
  have hu : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have huC : Tendsto (fun s : ℝ => (((Real.sqrt s)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  filter_upwards [huC.eventually hroot, eventually_gt_atTop (0 : ℝ)] with s hr hs
  have hsqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hv : (((Real.sqrt s)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero hsqrt
  have hsC : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by
    exact_mod_cast Real.sq_sqrt hs.le
  have he := hr.eq_zero
  rw [hermiteScaling_eval n hv] at he
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero n hv)
  simpa only [IsRoot.def, hermiteBranchAtInfinity, Complex.ofReal_inv, inv_inv,
    hsC, div_inv_eq_mul, mul_comm] using he'

/-- Actual Laguerre root branches realize the Hermite component limits.
Only a neighborhood of infinity is needed; no global root selection is
assumed. -/
theorem exists_laguerre_root_hermite_asymptotics {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ α : ℝ → ℂ,
      (∀ᶠ s : ℝ in atTop, (H n (s : ℂ)).IsRoot (α s)) ∧
      Tendsto (fun s => (α s).re+s) atTop
        (𝓝 ((z.im^2-(n : ℝ)+1)/3)) ∧
      Tendsto (fun s => (α s).im/Real.sqrt s) atTop (𝓝 z.im) ∧
      Tendsto (fun s => ‖α s‖-s) atTop
        (𝓝 (((n : ℝ)-1)/3+z.im^2/6)) := by
  obtain ⟨f, _, hf0, hf', hroot⟩ := analytic_hermiteScaling_root hz
  have hzre : z.re = 0 := Hermite.re_eq_zero_of_hermite_root hz
  have hb : (-((n : ℂ)-1+z^2)/3).re = (z.im^2-(n : ℝ)+1)/3 := by
    simp [pow_two, hzre]
    ring
  obtain ⟨hre, him⟩ := hermiteBranchAtInfinity_components hf' hf0 hzre
  rw [hb] at hre
  refine ⟨hermiteBranchAtInfinity f, hermiteBranchAtInfinity_isRoot hroot,
    hre, him, ?_⟩
  convert norm_excess_limit_of_components (hermiteBranchAtInfinity f)
    ((z.im^2-(n : ℝ)+1)/3) z.im hre him using 1
  congr 1
  ring

end Laguerre
