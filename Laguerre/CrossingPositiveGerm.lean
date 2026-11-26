import Laguerre.RootRepSingular
import Laguerre.RootRepRealContinuation

/-!
# The positive germ at the final crossing phase

Conjugation and simple-root uniqueness identify the maximal rotated germ
as an actual positive real root on the negative side of a singularity.
-/

namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- A resolved singular germ whose leading value becomes positive real
on the negative parameter side remains positive real there. Reality follows
from conjugation and the actual simple-root implicit-function uniqueness. -/
theorem crossing_germ_positive_on_negative_side {n m : ℕ} (hm : m < n)
    {f : ℂ → ℂ} {w u : ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = w)
    (hw : (crossingScaling n m 0).IsRoot w)
    (hfr : ∀ᶠ ρ : ℂ in 𝓝 0, (crossingScaling n m ρ).IsRoot (f ρ))
    (hu : u^(n-m) = -1) (hreal : (u*w).im = 0) (hpos : 0 < (u*w).re) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (u*(r:ℂ)*f (u*(r:ℂ))).im = 0 ∧
        0 < (u*(r:ℂ)*f (u*(r:ℂ))).re := by
  have hN : n-m ≠ 0 := by omega
  have hu0 : u ≠ 0 := by
    intro hz
    simp [hz,hN] at hu
  obtain ⟨_,hwd⟩ := crossingScaling_zero_root_simple hm hw
  obtain ⟨g,_,_,_,hgu⟩ := analytic_polynomial_root_branch
    (analyticAt_crossingScaling_eval n m (0,w)) hw hwd
  let ρ : ℝ → ℂ := fun r => u*(r:ℂ)
  let v : ℝ → ℂ := fun r => (starRingEnd ℂ u / u) * starRingEnd ℂ (f (ρ r))
  have hρ : Tendsto ρ (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero,mul_zero] using
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto (0:ℝ)) :
        Tendsto (fun r : ℝ => u*(r:ℂ)) (𝓝 0) (𝓝 (u*(0:ℂ))))
  have hfv : Tendsto (fun r => f (ρ r)) (𝓝 (0:ℝ)) (𝓝 w) := by
    simpa only [hf0,Function.comp_def] using! hf.continuousAt.tendsto.comp hρ
  have hv0 : (starRingEnd ℂ u / u) * starRingEnd ℂ w = w := by
    have he := Complex.conj_eq_iff_im.mpr hreal
    simp only [map_mul] at he
    field_simp
    simpa only [mul_comm] using he
  have hv : Tendsto v (𝓝 (0:ℝ)) (𝓝 w) := by
    have hc := (tendsto_const_nhds.mul (Complex.continuous_conj.continuousAt.tendsto.comp hfv) :
      Tendsto v (𝓝 0) (𝓝 ((starRingEnd ℂ u/u)*starRingEnd ℂ w)))
    simpa only [hv0] using hc
  have hfnear : ∀ᶠ r : ℝ in 𝓝 0, f (ρ r) = g (ρ r) := by
    filter_upwards [hρ.eventually hfr,(hρ.prodMk_nhds hfv).eventually hgu] with r hr huq
    exact huq.mp hr
  have hvnear : ∀ᶠ r : ℝ in 𝓝 0,
      (crossingScaling n m (ρ r)).IsRoot (v r) ↔ v r = g (ρ r) :=
    (hρ.prodMk_nhds hv).eventually hgu
  have hpositive : ∀ᶠ r : ℝ in 𝓝 0, 0 < (u*f (ρ r)).re := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hfv : Tendsto (fun r => u*f (ρ r)) (𝓝 0) (𝓝 (u*w)))
    exact ht.eventually (Ioi_mem_nhds hpos)
  have hconj (r : ℝ) : starRingEnd ℂ (ρ r*f (ρ r)) = ρ r*v r := by
    dsimp [ρ,v]
    simp only [map_mul,Complex.conj_ofReal]
    field_simp
  filter_upwards [hfnear.filter_mono nhdsWithin_le_nhds,
    (hρ.eventually hfr).filter_mono nhdsWithin_le_nhds,
    hvnear.filter_mono nhdsWithin_le_nhds,hpositive.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hfg hrf hvg hrpos hr
  have hr0 : 0 < r := hr
  have hρ0 : ρ r ≠ 0 := mul_ne_zero hu0 (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hparam : (ρ r)^(n-m)-(m:ℂ) = ((-r^(n-m)-(m:ℝ):ℝ):ℂ) := by
    dsimp [ρ]
    rw [mul_pow,hu]
    push_cast
    ring
  have hα : (H n (((-r^(n-m)-(m:ℝ):ℝ):ℂ))).IsRoot (ρ r*f (ρ r)) := by
    rw [← hparam,Polynomial.IsRoot.def,← crossingScaling_eval]
    simp only [hrf.eq_zero,mul_zero]
  have hβ : (H n ((ρ r)^(n-m)-(m:ℂ))).IsRoot (ρ r*v r) := by
    rw [hparam,← hconj r]
    exact conjugate_root_of_real_parameter hα
  have hvr : (crossingScaling n m (ρ r)).IsRoot (v r) := by
    have hp : (ρ r)^(n-m) * (crossingScaling n m (ρ r)).eval (v r) = 0 := by
      rw [crossingScaling_eval]
      exact hβ.eq_zero
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero (n-m) hρ0)
  have hvf : v r = f (ρ r) := (hvg.mp hvr).trans hfg.symm
  have hαreal : (ρ r*f (ρ r)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [hconj r,hvf]
  refine ⟨hαreal,?_⟩
  have he : u*(r:ℂ)*f (u*(r:ℂ)) = (r:ℂ)*(u*f (ρ r)) := by dsimp [ρ]; ring
  rw [he,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos hr0 hrpos

end Laguerre
