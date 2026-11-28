import Laguerre.BernsteinAnalysis

/-!
# Strict Bernstein bounds from the mass and support endpoint

A nonzero finite positive measure carried by `(0,L)` gives the strict
bounds `mass*s/(s+L) < excess(s) < mass` for every `s>0`.
-/

noncomputable section
namespace Laguerre
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A finite positive Bernstein measure carried by the open interval
`(0,L)` gives the strict endpoint bound from its total mass. The ambient
subtype may be any larger compact nonnegative interval. -/
theorem bernsteinExcess_strict_mass_bounds {L₀ L s : ℝ}
    (μ : Measure (Icc (0 : ℝ) L₀)) [IsFiniteMeasure μ]
    (hs : 0<s) (hmass : 0<μ univ)
    (hinterior : ∀ᵐ (t : Icc (0 : ℝ) L₀) ∂μ, 0<(t:ℝ) ∧ (t:ℝ)<L) :
    (μ univ).toReal*s/(s+L)<bernsteinExcess μ s ∧
      bernsteinExcess μ s<(μ univ).toReal := by
  have hk : Integrable (fun t : Icc (0 : ℝ) L₀ => s/(s+(t:ℝ))) μ :=
    (continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.property.1).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun _ : Icc (0 : ℝ) L₀ => s/(s+L)) μ := integrable_const _
  have hstrict : ∀ᵐ (t : Icc (0 : ℝ) L₀) ∂μ, 0<s/(s+(t:ℝ))-s/(s+L) := by
    filter_upwards [hinterior] with t ht
    apply sub_pos.mpr
    exact div_lt_div_of_pos_left hs (add_pos hs ht.1) (by linarith [ht.2])
  have hsupport : Function.support (fun t : Icc (0 : ℝ) L₀ => s/(s+(t:ℝ))-s/(s+L)) =ᵐ[μ] univ := by
    filter_upwards [hstrict] with t ht
    apply propext
    change (s/(s+(t:ℝ))-s/(s+L)≠0) ↔ True
    exact iff_true_intro ht.ne'
  have hp : 0<∫ t : Icc (0 : ℝ) L₀, (s/(s+(t:ℝ))-s/(s+L)) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hstrict.mono (fun _ ht => ht.le)) (hk.sub hc)).mpr
    change 0<μ (Function.support (fun t : Icc (0 : ℝ) L₀ => s/(s+(t:ℝ))-s/(s+L)))
    rw [measure_congr hsupport]
    exact hmass
  have hposmass : 0<μ {t | 0<(t:ℝ)} := by
    have he : {t : Icc (0 : ℝ) L₀ | 0<(t:ℝ)} =ᵐ[μ] univ := by
      filter_upwards [hinterior] with t ht
      apply propext
      change 0<(t:ℝ) ↔ True
      exact iff_true_intro ht.1
    rw [measure_congr he]
    exact hmass
  constructor
  · rw [integral_sub hk hc,integral_const,smul_eq_mul] at hp
    change 0<bernsteinExcess μ s-(μ univ).toReal*(s/(s+L)) at hp
    simpa only [mul_div_assoc] using sub_pos.mp hp
  · exact bernsteinExcess_lt_mass μ hs hposmass

end Laguerre
