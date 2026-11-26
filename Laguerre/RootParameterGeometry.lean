import Laguerre.RootBoundaryLimits
import Laguerre.RootModulusContinuation

/-! Positivity of the Charlier continued fraction in the parameter half-plane. -/
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- The Laguerre degree recurrence, viewed as a Charlier recurrence in the
parameter while the polynomial argument is fixed. -/
theorem eval_H_charlier_recurrence (n : ℕ) (s x : ℂ) :
    (H (n+2) s).eval x = (s+(n+1:ℕ)+x) * (H (n+1) s).eval x -
      (n+1:ℕ)*x*(H n s).eval x := by
  have h := congrArg (fun P : ℂ[X] => P.eval x) (H_succ_add_X_mul_derivative (n+1) s)
  rw [derivative_H] at h
  simp only [eval_add, eval_mul, eval_X, eval_C] at h
  push_cast at h ⊢
  linear_combination h

/-- At a nonnegative real argument, every successive degree ratio is in
the upper half-plane when the parameter is in the upper half-plane.
In particular, all denominators are nonzero. -/
theorem eval_H_parameter_ratio_im_pos (n : ℕ) {s : ℂ} (hs : 0 < s.im)
    {x : ℝ} (hx : 0 ≤ x) :
    (H n s).eval (x:ℂ) ≠ 0 ∧
      0 < ((H (n+1) s).eval (x:ℂ) / (H n s).eval (x:ℂ)).im := by
  induction n with
  | zero =>
    simpa only [H_zero, eval_one, H_one, eval_add, eval_X, eval_C,
      div_one, Complex.add_im, Complex.ofReal_im, zero_add] using And.intro one_ne_zero hs
  | succ n ih =>
    obtain ⟨hprev,hR⟩ := ih
    let R : ℂ := (H (n+1) s).eval (x:ℂ) / (H n s).eval (x:ℂ)
    have hR0 : R ≠ 0 := by
      intro hzero
      have hz := congrArg Complex.im hzero
      change R.im > 0 at hR
      simp only [Complex.zero_im] at hz
      linarith
    have hnext : (H (n+1) s).eval (x:ℂ) ≠ 0 := by
      intro hz
      exact hR0 (by simp [R,hz])
    refine ⟨hnext,?_⟩
    have hrec : (H (n+2) s).eval (x:ℂ) / (H (n+1) s).eval (x:ℂ) =
        s+(n+1:ℕ)+(x:ℂ) - ((n+1:ℕ)*(x:ℂ))*R⁻¹ := by
      rw [eval_H_charlier_recurrence]
      dsimp [R]
      field_simp
    change 0 < ((H (n+2) s).eval (x:ℂ) / (H (n+1) s).eval (x:ℂ)).im
    rw [hrec]
    have hInv : R⁻¹.im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hR) (Complex.normSq_pos.mpr hR0)
    have hcoef : 0 ≤ ((n+1:ℕ):ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
    simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im,
      Complex.ofReal_im, add_zero, Complex.mul_im, Complex.mul_re,
      Complex.natCast_re, Complex.ofReal_re, mul_zero, zero_mul, sub_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos hcoef hInv.le]

/-- No nonnegative real argument can be a root at an upper-half-plane
parameter. This is uniform in the degree and requires no root labels. -/
theorem eval_H_nonneg_ne_zero_of_parameter_im_pos (n : ℕ) {s : ℂ}
    (hs : 0 < s.im) {x : ℝ} (hx : 0 ≤ x) :
    (H n s).eval (x:ℂ) ≠ 0 :=
  (eval_H_parameter_ratio_im_pos n hs hx).1

/-- Every actual root above the parameter axis avoids the whole
nonnegative real axis in the root plane. -/
theorem root_off_nonnegative_axis_of_parameter_im_pos (n : ℕ) {s z : ℂ}
    (hs : 0 < s.im) (hz : (H n s).IsRoot z) :
    ∀ x : ℝ, 0 ≤ x → z ≠ (x:ℂ) := by
  intro x hx he
  exact eval_H_nonneg_ne_zero_of_parameter_im_pos n hs hx (he ▸ hz.eq_zero)

/-- Negation sends a point off the nonnegative real axis into the
principal logarithm's slit plane. -/
theorem neg_mem_slitPlane_of_off_nonnegative_axis {z : ℂ}
    (hz : ∀ x : ℝ, 0 ≤ x → z ≠ (x:ℂ)) : -z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : z.im = 0
  · left
    have hre : z.re < 0 := by
      apply lt_of_not_ge
      intro hre
      apply hz z.re hre
      apply Complex.ext <;> simp [hi]
    simpa only [Complex.neg_re] using neg_pos.mpr hre
  · right
    simpa only [Complex.neg_im, neg_ne_zero] using hi

/-- The root logarithm with imaginary part strictly between zero and 2π. -/
noncomputable def upperStripRootLog (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.log (-F s) + (Real.pi:ℂ)*Complex.I

/-- The Charlier half-plane property provides a canonical holomorphic
root logarithm in a single open strip. -/
theorem upperStripRootLog_spec {n : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s)) :
    AnalyticOnNhd ℂ (upperStripRootLog F) upperParameterPlane ∧
      ∀ s ∈ upperParameterPlane, Complex.exp (upperStripRootLog F s) = F s ∧
        0 < (upperStripRootLog F s).im ∧ (upperStripRootLog F s).im < 2*Real.pi := by
  have hslit (s : ℂ) (hs : s ∈ upperParameterPlane) : -F s ∈ Complex.slitPlane :=
    neg_mem_slitPlane_of_off_nonnegative_axis
      (root_off_nonnegative_axis_of_parameter_im_pos n hs (hroot s hs))
  refine ⟨(hF.neg.clog hslit).add analyticOnNhd_const,?_⟩
  intro s hs
  constructor
  · dsimp [upperStripRootLog]
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hslit s hs)),
      Complex.exp_pi_mul_I]
    ring
  · have hlo := Complex.neg_pi_lt_log_im (-F s)
    have hhi : (Complex.log (-F s)).im < Real.pi := by
      rw [Complex.log_im,Complex.arg_lt_pi_iff]
      exact (Complex.mem_slitPlane_iff.mp (hslit s hs)).imp_left le_of_lt
    dsimp [upperStripRootLog]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    constructor <;> linarith

/-- Any continuous logarithm of an actual root branch differs from the
canonical strip logarithm by one fixed integral period on the whole upper
half-plane. -/
theorem continuous_root_log_eq_upperStrip_add_period {n : ℕ} {F L : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    (hL : ContinuousOn L upperParameterPlane)
    (hExp : ∀ s ∈ upperParameterPlane, Complex.exp (L s) = F s) :
    ∃ k : ℤ, ∀ s ∈ upperParameterPlane,
      L s = upperStripRootLog F s + (k:ℂ)*(2*Real.pi*Complex.I) := by
  obtain ⟨hK,hKe⟩ := upperStripRootLog_spec hF hroot
  have hI : Complex.I ∈ upperParameterPlane := by change 0 < Complex.I.im; simp
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((hExp Complex.I hI).trans (hKe Complex.I hI).1.symm)
  refine ⟨k,?_⟩
  have hconst : ContinuousOn (fun s => upperStripRootLog F s +
      (k:ℂ)*(2*Real.pi*Complex.I)) upperParameterPlane := hK.continuousOn.add continuousOn_const
  have heq := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn
    (convex_halfSpace_im_gt 0).isPreconnected hL hconst
    (show EqOn
      ((fun z : ℂ => (⟨Complex.exp z,Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ L)
      ((fun z : ℂ => (⟨Complex.exp z,Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘
        (fun s => upperStripRootLog F s + (k:ℂ)*(2*Real.pi*Complex.I)))
      upperParameterPlane from ?_) hI hk
  · exact heq
  · intro s hs
    apply Subtype.ext
    change Complex.exp (L s) = Complex.exp
      (upperStripRootLog F s + (k:ℂ)*(2*Real.pi*Complex.I))
    rw [hExp s hs]
    apply Eq.symm
    calc
      _ = Complex.exp (upperStripRootLog F s) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,rfl⟩
      _ = F s := (hKe s hs).1

/-- The imaginary part of every continuous actual root logarithm stays
in one fixed translate of the open strip of width 2π. -/
theorem continuous_root_log_im_strip {n : ℕ} {F L : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    (hL : ContinuousOn L upperParameterPlane)
    (hExp : ∀ s ∈ upperParameterPlane, Complex.exp (L s) = F s) :
    ∃ k : ℤ, ∀ s ∈ upperParameterPlane,
      2*Real.pi*(k:ℝ) < (L s).im ∧ (L s).im < 2*Real.pi*((k:ℝ)+1) := by
  obtain ⟨k,hk⟩ := continuous_root_log_eq_upperStrip_add_period hF hroot hL hExp
  refine ⟨k,?_⟩
  intro s hs
  obtain ⟨_,hlo,hhi⟩ := (upperStripRootLog_spec hF hroot).2 s hs
  rw [hk s hs]
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.intCast_im,
    Complex.intCast_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
    mul_zero,zero_mul,add_zero,zero_add,
    sub_zero,mul_one]
  norm_num at *
  constructor <;> nlinarith

/-- The Charlier nonvanishing conclusion also holds below the parameter
axis, by complex conjugation. -/
theorem eval_H_nonneg_ne_zero_of_parameter_im_ne_zero (n : ℕ) {s : ℂ}
    (hs : s.im ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (H n s).eval (x:ℂ) ≠ 0 := by
  rcases lt_or_gt_of_ne hs with hi | hi
  · have hci : 0 < (starRingEnd ℂ s).im := by simpa using neg_pos.mpr hi
    intro hz
    have hr : (H n s).IsRoot (x:ℂ) := hz
    have hc := hr.map (f := starRingEnd ℂ)
    have hcz : (H n (starRingEnd ℂ s)).eval (x:ℂ) = 0 := by
      simpa only [map_H,Complex.conj_ofReal,Polynomial.IsRoot.def] using hc
    exact eval_H_nonneg_ne_zero_of_parameter_im_pos n hci hx hcz
  · exact eval_H_nonneg_ne_zero_of_parameter_im_pos n hi hx

/-- Every root over the slit parameter plane avoids the nonnegative real
axis in the root plane. -/
theorem root_off_nonnegative_axis_of_parameter_mem_slitPlane (n : ℕ) {s z : ℂ}
    (hs : s ∈ Complex.slitPlane) (hz : (H n s).IsRoot z) :
    ∀ x : ℝ, 0 ≤ x → z ≠ (x:ℂ) := by
  intro x hx he
  by_cases hi : s.im = 0
  · have hsre : 0 < s.re := (Complex.mem_slitPlane_iff.mp hs).resolve_right (by simp [hi])
    have hsreal : s = (s.re:ℂ) := by apply Complex.ext <;> simp [hi]
    have hmap := Polynomial.eval_map_apply (p := H n s.re) Complex.ofRealHom x
    rw [map_H] at hmap
    change (H n (s.re:ℂ)).eval (x:ℂ) = Complex.ofReal ((H n s.re).eval x) at hmap
    have hz0 : (H n (s.re:ℂ)).eval (x:ℂ) = 0 := by simpa [← hsreal,← he] using hz.eq_zero
    exact (Complex.ofReal_ne_zero.mpr (eval_H_pos_of_nonneg n hsre hx).ne')
      (hmap.symm.trans hz0)
  · exact eval_H_nonneg_ne_zero_of_parameter_im_ne_zero n hi hx (he ▸ hz.eq_zero)

/-- The canonical root logarithm is holomorphic in the entire slit
parameter plane, and stays in the open strip of width 2π there. -/
theorem upperStripRootLog_slitPlane_spec {n : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hroot : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s)) :
    AnalyticOnNhd ℂ (upperStripRootLog F) Complex.slitPlane ∧
      ∀ s ∈ Complex.slitPlane, Complex.exp (upperStripRootLog F s) = F s ∧
        0 < (upperStripRootLog F s).im ∧ (upperStripRootLog F s).im < 2*Real.pi := by
  have hslit (s : ℂ) (hs : s ∈ Complex.slitPlane) : -F s ∈ Complex.slitPlane :=
    neg_mem_slitPlane_of_off_nonnegative_axis
      (root_off_nonnegative_axis_of_parameter_mem_slitPlane n hs (hroot s hs))
  refine ⟨(hF.neg.clog hslit).add analyticOnNhd_const,?_⟩
  intro s hs
  constructor
  · dsimp [upperStripRootLog]
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hslit s hs)),
      Complex.exp_pi_mul_I]
    ring
  · have hlo := Complex.neg_pi_lt_log_im (-F s)
    have hhi : (Complex.log (-F s)).im < Real.pi := by
      rw [Complex.log_im,Complex.arg_lt_pi_iff]
      exact (Complex.mem_slitPlane_iff.mp (hslit s hs)).imp_left le_of_lt
    dsimp [upperStripRootLog]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    constructor <;> linarith

/-- The positive normalization of the holomorphic root modulus fixes the
canonical-log formula globally; no extra matching or winding assumption
is needed. A single positive-axis normalization at parameter 1 suffices. -/
theorem root_modulus_eq_upperStripRootLogs {n : ℕ} {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : ContinuousOn Q Complex.slitPlane)
    (hFr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (G s))
    (hsq : ∀ s ∈ Complex.slitPlane, (Q s)^2 = F s*G s)
    (hQone : Q 1 = (‖F 1‖:ℂ)) :
    ∀ s ∈ Complex.slitPlane, Q s = Complex.exp
      ((upperStripRootLog F s+upperStripRootLog G s-2*Real.pi*Complex.I)/2) := by
  obtain ⟨hLF,hLFe⟩ := upperStripRootLog_slitPlane_spec hF hFr
  obtain ⟨hLG,hLGe⟩ := upperStripRootLog_slitPlane_spec hG hGr
  let M : ℂ → ℂ := fun s => Complex.exp
    ((upperStripRootLog F s+upperStripRootLog G s-2*Real.pi*Complex.I)/2)
  have hMa : AnalyticOnNhd ℂ M Complex.slitPlane :=
    (((hLF.add hLG).sub analyticOnNhd_const).div_const).cexp
  have hMsq (s : ℂ) (hs : s ∈ Complex.slitPlane) : (M s)^2 = F s*G s := by
    dsimp [M]
    rw [← Complex.exp_nat_mul]
    change Complex.exp ((2:ℂ)*((upperStripRootLog F s+upperStripRootLog G s-
      2*Real.pi*Complex.I)/2)) = F s*G s
    rw [show (2:ℂ)*((upperStripRootLog F s+upperStripRootLog G s-
      2*Real.pi*Complex.I)/2) = upperStripRootLog F s+upperStripRootLog G s-
      2*Real.pi*Complex.I by ring, Complex.exp_sub,Complex.exp_add,
      (hLFe s hs).1,(hLGe s hs).1,Complex.exp_two_pi_mul_I,div_one]
  have hF0 : F 1 ≠ 0 := by rw [← (hLFe 1 Complex.one_mem_slitPlane).1]; exact Complex.exp_ne_zero _
  have hGconj : G 1 = starRingEnd ℂ (F 1) := by
    apply mul_left_cancel₀ hF0
    calc
      F 1*G 1 = (Q 1)^2 := (hsq 1 Complex.one_mem_slitPlane).symm
      _ = (‖F 1‖:ℂ)^2 := by rw [hQone]
      _ = F 1*starRingEnd ℂ (F 1) := by
        simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have hFslit : -F 1 ∈ Complex.slitPlane := neg_mem_slitPlane_of_off_nonnegative_axis
    (root_off_nonnegative_axis_of_parameter_mem_slitPlane n Complex.one_mem_slitPlane
      (hFr 1 Complex.one_mem_slitPlane))
  have harg : Complex.arg (-F 1) ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hFslit).imp_left le_of_lt)).ne
  have hlogG : Complex.log (-G 1) = starRingEnd ℂ (Complex.log (-F 1)) := by
    rw [hGconj]
    simpa only [map_neg] using Complex.log_conj (-F 1) harg
  have hMone : M 1 = (‖F 1‖:ℂ) := by
    have hexponent : (upperStripRootLog F 1+upperStripRootLog G 1-
        2*Real.pi*Complex.I)/2 = (Real.log ‖F 1‖:ℂ) := by
      dsimp [upperStripRootLog]
      rw [hlogG]
      have he : (Complex.log (-F 1)+(Real.pi:ℂ)*Complex.I+
          (starRingEnd ℂ (Complex.log (-F 1))+(Real.pi:ℂ)*Complex.I)-
          2*Real.pi*Complex.I)/2 =
          (Complex.log (-F 1)+starRingEnd ℂ (Complex.log (-F 1)))/2 := by ring
      rw [he,Complex.add_conj]
      simp [Complex.log_re]
    dsimp [M]
    rw [hexponent,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr hF0)]
  have hconnected : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
  have heq := hconnected.eq_of_sq_eq hQ hMa.continuousOn
    (fun s hs => (hsq s hs).trans (hMsq s hs).symm)
    (fun {s} _ => Complex.exp_ne_zero _) Complex.one_mem_slitPlane
    (hQone.trans hMone.symm)
  exact fun s hs => heq hs

end Laguerre
