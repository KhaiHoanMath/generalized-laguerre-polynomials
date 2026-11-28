import Laguerre.BoundaryCircleMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Null sets under the angular Cayley coordinate

The real boundary coordinate is strictly decreasing on `(0,2π)` and has
nonzero derivative there. The one-dimensional change-of-variables theorem
therefore shows that inverse images of Lebesgue null sets are null.
This is the absolute-continuity input for the representing measure.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Real MeasureTheory
open scoped Topology ENNReal

/-- The real negative-boundary coordinate before clipping. -/
def angularCayleyCoordinate (θ : ℝ) : ℝ :=
  -(upperCayley (circleMap 0 1 θ)).re

/-- The elementary real expression for the angular Cayley coordinate. -/
theorem angularCayleyCoordinate_eq (θ : ℝ) :
    angularCayleyCoordinate θ = Real.sin θ / (1-Real.cos θ) := by
  have hn : Complex.normSq (1-circleMap 0 1 θ) = 2*(1-Real.cos θ) := by
    simp only [Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
      circleMap_zero_re, circleMap_zero_im, one_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hre : (upperCayley (circleMap 0 1 θ)).re =
      -(2*Real.sin θ)/Complex.normSq (1-circleMap 0 1 θ) := by
    simp only [upperCayley, div_re, mul_re, mul_im, I_re, I_im,
      add_re, add_im, sub_re, sub_im, one_re, one_im,
      circleMap_zero_re, circleMap_zero_im, zero_mul, one_mul,
      zero_add, zero_sub]
    ring
  rw [angularCayleyCoordinate, hre, hn]
  by_cases hd : 1-Real.cos θ=0
  · simp [hd]
  · field_simp

/-- Away from the pole, the denominator is strictly positive. -/
theorem angularCayley_den_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    0 < 1-Real.cos θ := by
  have hne : Real.cos θ ≠ 1 := by
    intro h
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos, hθ.1] : -(2*π)<θ) hθ.2).mp h
    linarith [hθ.1]
  exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one θ) hne)

/-- The Jacobian never vanishes on the open angular interval. -/
theorem hasDerivAt_angularCayleyCoordinate {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2*π)) :
    HasDerivAt angularCayleyCoordinate (-1/(1-Real.cos θ)) θ := by
  have hden := angularCayley_den_pos hθ
  have hd := (Real.hasDerivAt_sin θ).div
    ((Real.hasDerivAt_cos θ).const_sub 1) hden.ne'
  have he : (Real.cos θ*(1-Real.cos θ)-Real.sin θ*(-(-Real.sin θ)))/
      (1-Real.cos θ)^2 = -1/(1-Real.cos θ) := by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he] at hd
  have hefun : (Real.sin / fun x => 1-Real.cos x) = angularCayleyCoordinate := by
    funext x
    exact (angularCayleyCoordinate_eq x).symm
  rw [hefun] at hd
  exact hd

/-- The boundary coordinate is injective on one open turn of the circle. -/
theorem strictAntiOn_angularCayleyCoordinate :
    StrictAntiOn angularCayleyCoordinate (Ioo 0 (2*π)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (2*π))
  · intro θ hθ
    exact (hasDerivAt_angularCayleyCoordinate hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    have hθ' : θ ∈ Ioo 0 (2*π) := interior_subset hθ
    rw [(hasDerivAt_angularCayleyCoordinate hθ').deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (angularCayley_den_pos hθ')

/-- A measurable Lebesgue-null set has null inverse image under the
angular Cayley coordinate, restricted to the open angular interval. -/
theorem volume_preimage_angularCayleyCoordinate_of_measurable {A : Set ℝ}
    (hA : MeasurableSet A) (hzero : volume A=0) :
    volume (Ioo 0 (2*π) ∩ angularCayleyCoordinate ⁻¹' A)=0 := by
  have hm : Measurable angularCayleyCoordinate := by
    have he : angularCayleyCoordinate = (fun θ => Real.sin θ/(1-Real.cos θ)) :=
      funext angularCayleyCoordinate_eq
    rw [he]
    exact Real.measurable_sin.div (measurable_const.sub Real.measurable_cos)
  let S := Ioo 0 (2*π) ∩ angularCayleyCoordinate ⁻¹' A
  have hS : MeasurableSet S := measurableSet_Ioo.inter (hm hA)
  have hd : ∀ θ ∈ S, HasDerivWithinAt angularCayleyCoordinate
      (-1/(1-Real.cos θ)) S θ := fun θ hθ =>
    (hasDerivAt_angularCayleyCoordinate hθ.1).hasDerivWithinAt
  have hi : InjOn angularCayleyCoordinate S :=
    strictAntiOn_angularCayleyCoordinate.injOn.mono inter_subset_left
  have himage : volume (angularCayleyCoordinate '' S)=0 :=
    measure_mono_null (by rintro _ ⟨θ,hθ,rfl⟩; exact hθ.2) hzero
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul hS hd hi (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_one, Measure.restrict_apply_univ, himage] at hJ
  have hmderiv : Measurable (fun θ : ℝ => -1/(1-Real.cos θ)) :=
    measurable_const.div (measurable_const.sub Real.measurable_cos)
  have hmeas : Measurable (fun θ : ℝ => ENNReal.ofReal (|-1/(1-Real.cos θ)|)) :=
    (continuous_abs.measurable.comp hmderiv).ennreal_ofReal
  have hz := (lintegral_eq_zero_iff hmeas).mp hJ.symm
  have hfalse : ∀ᵐ θ ∂volume.restrict S, False := by
    filter_upwards [hz, ae_restrict_mem hS] with θ hθ hzθ
    have hp : 0 < ENNReal.ofReal (|-1/(1-Real.cos θ)|) := by
      apply ENNReal.ofReal_pos.mpr
      exact abs_pos.mpr (div_ne_zero (by norm_num) (angularCayley_den_pos hzθ.1).ne')
    exact hp.ne' hθ
  simpa only [ae_iff, Set.ofPred_false, not_false_eq_true, Set.ofPred_true,
    Measure.restrict_apply_univ] using hfalse

/-- Null-preimage property without any measurability premise on the
null target set. -/
theorem volume_preimage_angularCayleyCoordinate {A : Set ℝ}
    (hzero : volume A=0) :
    volume (Ioo 0 (2*π) ∩ angularCayleyCoordinate ⁻¹' A)=0 := by
  apply measure_mono_null (inter_subset_inter_right _
    (preimage_mono (subset_toMeasurable volume A)))
  apply volume_preimage_angularCayleyCoordinate_of_measurable (measurableSet_toMeasurable ..)
  simpa only [measure_toMeasurable] using hzero

end Laguerre
