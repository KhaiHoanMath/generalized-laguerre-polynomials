import Laguerre.RootGap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The root-modulus representation in degree two

Both roots have modulus `√(s(s+1))`. The representing density on `(0,1)` is
`√((1-t)/t)/π`. The substitution `t=x²/(1+x²)` reduces its transform to
two elementary arctangent integrals.
-/

namespace Laguerre

open Set MeasureTheory Polynomial Real
open scoped ENNReal Topology

attribute [local instance] Measure.Subtype.measureSpace

/-- The common modulus of the conjugate quadratic roots. -/
theorem norm_H_two_root {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : (H 2 (s : ℂ)).IsRoot z) : ‖z‖ = √(s*(s+1)) := by
  have h := hz.eq_zero
  rw [H_two] at h
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hne : z.im ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg (z.re + s)]
  have hr' : z.re = -s := by
    rcases mul_eq_zero.mp (show (z.re+s)*z.im = 0 by linarith) with hh | hh
    · linarith
    · contradiction
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).2
  have hn := z.sq_norm_sub_sq_re
  rw [hr'] at hr hn
  nlinarith

private noncomputable def quadraticDensity (t : ℝ) : ℝ :=
  √((1-t)/t) / π

/-- The absolutely continuous measure of the quadratic branch. -/
noncomputable def quadraticRootMeasure : Measure (Icc (0 : ℝ) 1) :=
  volume.withDensity (fun t : Icc (0:ℝ) 1 => ENNReal.ofReal (quadraticDensity (t : ℝ)))

theorem quadraticRootMeasure_ac : quadraticRootMeasure ≪ volume :=
  withDensity_absolutelyContinuous _ _

private noncomputable def phi (x : ℝ) : ℝ := x^2 / (1+x^2)

private theorem phi_pos {x : ℝ} (hx : 0 < x) : 0 < phi x := by unfold phi; positivity

private theorem phi_lt_one (x : ℝ) : phi x < 1 := by
  unfold phi
  exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem phi_image : phi '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨phi_pos hx, phi_lt_one x⟩
  · rintro ⟨ht,ht'⟩
    have hd : 0 < 1-t := by linarith
    have hsq := Real.sq_sqrt (le_of_lt (div_pos ht hd))
    refine ⟨√(t/(1-t)), Real.sqrt_pos.2 (div_pos ht hd), ?_⟩
    rw [phi, hsq]
    field_simp
    ring

private theorem phi_inj : InjOn phi (Ioi 0) := by
  intro x hx y hy h
  change x^2 / (1+x^2) = y^2 / (1+y^2) at h
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have ha : 0 < x := hx
  have hb : 0 < y := hy
  nlinarith [sq_nonneg (x-y)]

private theorem phi_deriv (x : ℝ) :
    HasDerivAt phi (2*x/(1+x^2)^2) x := by
  have h1 := (hasDerivAt_id x).pow 2
  have h2 := h1.const_add 1
  apply ((h1.div h2 (by change (1:ℝ)+x^2 ≠ 0; positivity))).congr_deriv
  dsimp
  ring

private theorem quadraticDensity_phi {x : ℝ} (hx : 0 < x) :
    quadraticDensity (phi x) = (1/x)/π := by
  have hx' : (1+x^2) ≠ 0 := by positivity
  have hh : (1-phi x)/phi x = (1/x)^2 := by
    unfold phi
    field_simp
    ring
  rw [quadraticDensity, hh, Real.sqrt_sq (by positivity)]

private theorem cauchy_scale {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), (1+(b*x)^2)⁻¹) = b⁻¹ * (π/2) := by
  have hh := integral_comp_mul_left_Ioi (fun x : ℝ => (1+x^2)⁻¹) 0 hb
  rw [mul_zero] at hh
  rw [hh]
  change b⁻¹ * (∫ x : ℝ in Ioi 0, (1+x^2)⁻¹) = _
  rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

/-- The transform of the explicit density in (2.15) for `n=2`. -/
theorem bernsteinExcess_quadraticRootMeasure {s : ℝ} (hs : 0 < s) :
    bernsteinExcess quadraticRootMeasure s = √(s*(s+1))-s := by
  let b : ℝ := √((s+1)/s)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos (by linarith) hs)
  have hb2 : b^2 = (s+1)/s := Real.sq_sqrt (by positivity)
  have hbs : s * b^2 = s+1 := by rw [hb2]; field_simp
  have hbroot : s*b = √(s*(s+1)) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    nlinarith [congrArg (fun x : ℝ => s*x) hbs]
  let F := fun t : ℝ => quadraticDensity t * (s/(s+t))
  have hF : bernsteinExcess quadraticRootMeasure s = ∫ t in Ioo (0:ℝ) 1, F t := by
    unfold bernsteinExcess quadraticRootMeasure
    rw [integral_withDensity_eq_integral_toReal_smul]
    · have hd (t : Icc (0:ℝ) 1) : 0 ≤ quadraticDensity (t:ℝ) :=
        div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
      simp only [ENNReal.toReal_ofReal (hd _), smul_eq_mul]
      exact (integral_subtype measurableSet_Icc F).trans (setIntegral_congr_set Ioo_ae_eq_Icc.symm)
    · unfold quadraticDensity
      fun_prop
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hF, ← phi_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (phi_deriv x).hasDerivWithinAt) phi_inj]
  have hred : (∫ x in Ioi (0:ℝ), |2*x/(1+x^2)^2| • F (phi x)) =
      (2/π) * (∫ x in Ioi (0:ℝ),
        (s+1)*(1+(b*x)^2)⁻¹ - s*(1+x^2)⁻¹) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxp : 0 < x := hx
    have hden : 0 < 1+x^2 := by positivity
    have hden' : 0 < 1+(b*x)^2 := by positivity
    have hsp : 0 < s + phi x := add_pos hs (phi_pos hxp)
    simp only [F, smul_eq_mul, quadraticDensity_phi hxp,
      abs_of_nonneg (show 0 ≤ 2*x/(1+x^2)^2 by positivity)]
    unfold phi
    rw [mul_pow, hb2]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hred, integral_sub
      (((integrable_inv_one_add_sq.comp_mul_left' hb.ne').const_mul (s+1)).integrableOn)
      ((integrable_inv_one_add_sq.const_mul s).integrableOn),
      integral_const_mul, integral_const_mul, cauchy_scale hb, integral_Ioi_inv_one_add_sq,
      Real.arctan_zero, sub_zero, ← hbroot]
  field_simp [Real.pi_ne_zero]
  nlinarith

instance : IsFiniteMeasure quadraticRootMeasure := by
  have h := bernsteinExcess_quadraticRootMeasure (s := 1) (by norm_num)
  have hne : bernsteinExcess quadraticRootMeasure 1 ≠ 0 := by
    rw [h]
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 1*(1+1) by norm_num)
    intro he
    nlinarith
  have hi := Integrable.of_integral_ne_zero hne
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  apply (hi.const_mul 2).mono' aestronglyMeasurable_const
  apply ae_of_all
  intro t
  rw [norm_one]
  change 1 ≤ 2*(1/(1+(t:ℝ)))
  have ht := t.prop
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by linarith [ht.1] : 0 < 1+(t:ℝ))]
  linarith [ht.2]

/-- Theorem 2.5 in degree two: one finite, absolutely continuous measure gives
the representation for the modulus of either root, at every positive parameter. -/
theorem quadratic_root_modulus_representation {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : (H 2 (s : ℂ)).IsRoot z) :
    ‖z‖ = s + bernsteinExcess quadraticRootMeasure s := by
  rw [norm_H_two_root hs hz, bernsteinExcess_quadraticRootMeasure hs]
  ring

end Laguerre
