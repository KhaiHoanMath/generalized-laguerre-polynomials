import Laguerre.Traces
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The root gap at the Schur parameter

At `s=1` the Appell identity supplies an exact integral for the remainder in
the exponential series. Estimating that integral proves the root gap used in
Corollary 2.8 at the base point of the monotonicity argument.
-/

namespace Laguerre

open Complex Polynomial MeasureTheory Real Set Finset
open scoped Interval

private theorem derivative_H_one_add_pow (n : ℕ) :
    derivative (H n (1:ℂ)) + X^n = H n (1:ℂ) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := H_add_one_param n (0:ℂ)
    simpa [H_param_zero, derivative_H, add_comm] using h.symm

private theorem schur_integrand_derivative (n : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => -(Complex.exp (-(u*z)) * (H n (1:ℂ)).eval (u*z)))
      (Complex.exp (-(t*z))*z*(t*z)^n) t := by
  apply HasDerivAt.comp_ofReal (e := fun u : ℂ => -(Complex.exp (-(u*z)) * (H n (1:ℂ)).eval (u*z)))
  have hz : HasDerivAt (fun w : ℂ => w*z) z (t:ℂ) := by simpa using (hasDerivAt_id (t:ℂ)).mul_const z
  have he := (Complex.hasDerivAt_exp _).comp (t:ℂ) hz.neg
  have hp := ((H n (1:ℂ)).hasDerivAt ((t:ℂ)*z)).comp (t:ℂ) hz
  have hpoly := congrArg (fun P : ℂ[X] => P.eval (t*z)) (derivative_H_one_add_pow n)
  simp only [eval_add, eval_pow, eval_X] at hpoly
  apply (he.mul hp).neg.congr_deriv
  simp only [Function.comp_apply]
  first
  | linear_combination (Complex.exp (-(t*z))*z) * hpoly
  | linear_combination -(Complex.exp (-(t*z))*z) * hpoly

/-- The exact integral remainder at a Schur root. -/
theorem schur_root_integral (n : ℕ) {z : ℂ} (h : (H n 1).IsRoot z) :
    (∫ t : ℝ in 0..1, Complex.exp (-(t*z))*z*(t*z)^n) = n.factorial := by
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-(t*z))*z*(t*z)^n) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-(t*z))*z*(t*z)^n)).intervalIntegrable 0 1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (0:ℝ) 1) => schur_integrand_derivative n z t) hint
  simpa [h.eq_zero] using hi

/-- The factorial estimate at a root, with the sharp single factor `exp ‖z‖`. -/
theorem schur_factorial_le (n : ℕ) {z : ℂ} (h : (H n 1).IsRoot z) :
    ((n+1).factorial:ℝ) ≤ ‖z‖^(n+1)*Real.exp ‖z‖ := by
  let K (t : ℝ) := Complex.exp (-(t*z))*z*(t*z)^n
  let C := ‖z‖^(n+1)*Real.exp ‖z‖
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ‖K t‖ ≤ C*t^n := by
    have htr : -t*z.re ≤ ‖z‖ := calc
      -t*z.re ≤ t*‖z‖ := by
        have hr := (abs_le.mp (Complex.abs_re_le_norm z)).1
        nlinarith [mul_nonneg ht.1 (show 0 ≤ z.re+‖z‖ by linarith)]
      _ ≤ ‖z‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg z)]
    have hx := Real.exp_le_exp.mpr htr
    simp only [K,norm_mul,norm_pow,Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,
      zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    dsimp [C]
    rw [neg_mul] at hx
    calc
      _ ≤ Real.exp ‖z‖ * ‖z‖ * (t*‖z‖)^n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
          (pow_nonneg (mul_nonneg ht.1 (norm_nonneg _)) _)
      _ = _ := by rw [pow_succ, mul_pow]; ring
  have hbound := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hK.norm.intervalIntegrable 0 1) ((by fun_prop : Continuous (fun t : ℝ => C*t^n)).intervalIntegrable 0 1) hpoint
  have hfirst : (n.factorial:ℝ) ≤ ∫ t : ℝ in 0..1, ‖K t‖ := by
    have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := K) (by norm_num : (0:ℝ) ≤ 1)
    have hi : (∫ t : ℝ in 0..1, K t) = (n.factorial:ℂ) := schur_root_integral n h
    simpa [hi] using hb
  have hb := hfirst.trans hbound
  rw [intervalIntegral.integral_const_mul, integral_pow] at hb
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero] at hb
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  dsimp [C] at hb
  have hh : (n:ℝ)+1 > 0 := by positivity
  rw [mul_one_div] at hb
  simpa only [mul_comm] using (le_div_iff₀ hh).mp hb

private theorem factorial_log_lower (N : ℕ) (hN : 0<N) :
    (N:ℝ)*Real.log N-N < Real.log (N.factorial:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsum := Real.sum_le_exp_of_nonneg hp.le (N+2)
  rw [Finset.sum_range_succ] at hsum
  have hsingle : (N:ℝ)^N/N.factorial ≤ ∑ i ∈ range (N+1), (N:ℝ)^i/i.factorial :=
    single_le_sum (f := fun i : ℕ => (N:ℝ)^i/i.factorial) (fun _ _ => by positivity)
      (show N ∈ range (N+1) from mem_range.mpr (by omega))
  have htail : 0 < (N:ℝ)^(N+1)/(N+1).factorial := by positivity
  have he : (N:ℝ)^N/N.factorial < Real.exp N := by linarith
  have hh := Real.log_lt_log (by positivity) he
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hh
  linarith

/-- The dimensionless inequality `log(r/(n+1))+r/(n+1)>-1` at a Schur root. -/
theorem log_norm_Schur_gt (n : ℕ) {z : ℂ} (h : (H n (1:ℂ)).IsRoot z) :
    -1 < Real.log (‖z‖/(n+1))+‖z‖/(n+1) := by
  have hz : z ≠ 0 := by
    intro he
    rw [he] at h
    have hzero := h.eq_zero
    simp [eval_zero_H, Nat.factorial_ne_zero] at hzero
  have hr := norm_pos_iff.mpr hz
  have hfact := factorial_log_lower (n+1) (by omega)
  have hlog := Real.log_le_log (by positivity) (schur_factorial_le n h)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  rw [Real.log_div hr.ne' (by positivity)]
  have hn : (0:ℝ) < n+1 := by positivity
  have hmul := div_mul_cancel₀ ‖z‖ hn.ne'
  push_cast at hfact hlog
  apply (mul_lt_mul_iff_left₀ hn).mp
  nlinarith

private theorem log_quarter_lt : Real.log (1/4) + 1/4 < -1 := by
  rw [one_div, Real.log_inv,Real.log_four_eq]
  linarith [Real.log_two_gt_d9]

/-- Existence and uniqueness of the positive solution of `log r+r=-1`. -/
theorem existsUnique_schurConstant : ∃! r : ℝ, 0<r ∧ Real.log r+r = -1 := by
  let f (u : ℝ) := Real.log u+u
  have hf : ContinuousOn f (Set.Icc (1/4:ℝ) 1) := by
    apply ContinuousOn.add _ continuousOn_id
    exact Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)
  obtain ⟨r,hr,her⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ) ≤ 1) hf
    (show (-1:ℝ) ∈ Set.Icc _ _ from ⟨log_quarter_lt.le, by simp [f]⟩)
  have hrp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hm : StrictMonoOn f (Set.Ioi 0) := Real.strictMonoOn_log.add (strictMono_id.strictMonoOn _)
  exact ⟨r, ⟨hrp,her⟩, fun y hy => hm.injOn hy.1 hrp (hy.2.trans her.symm)⟩

/-- The positive root of `log r + r = -1`. -/
noncomputable def schurConstant : ℝ := existsUnique_schurConstant.choose

theorem schurConstant_spec : 0 < schurConstant ∧ Real.log schurConstant+schurConstant = -1 :=
  existsUnique_schurConstant.choose_spec.1

theorem quarter_lt_schurConstant : (1/4:ℝ) < schurConstant := by
  by_contra! h
  have hh := Real.log_le_log schurConstant_spec.1 h
  linarith [schurConstant_spec.2, log_quarter_lt]

/-- The sharp base-parameter assertion used in Corollary 2.8. -/
theorem schur_root_gap (n : ℕ) {z : ℂ} (h : (H n (1:ℂ)).IsRoot z) :
    schurConstant*(n+1) < ‖z‖ := by
  have hn : (0:ℝ) < n+1 := by positivity
  apply (lt_div_iff₀ hn).mp
  by_contra! hle
  have hz : 0 < ‖z‖ := by
    apply lt_of_le_of_ne (norm_nonneg z)
    intro he
    have hzero := h.eq_zero
    rw [norm_eq_zero.mp he.symm] at hzero
    simp [Nat.factorial_ne_zero] at hzero
  have hh := Real.log_le_log (div_pos hz hn) hle
  linarith [log_norm_Schur_gt n h, schurConstant_spec.2]

/-- The kernel appearing in the root-modulus representation (2.15). -/
noncomputable def bernsteinExcess {L : ℝ} (μ : Measure (Set.Icc (0:ℝ) L)) (s : ℝ) : ℝ :=
  ∫ t, s/(s+(t:ℝ)) ∂μ

private theorem integrable_bernstein_kernel {L : ℝ} (μ : Measure (Set.Icc (0:ℝ) L))
    [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : Set.Icc (0:ℝ) L => s/(s+(t:ℝ))) μ := by
  have hc : Continuous (fun t : Set.Icc (0:ℝ) L => s/(s+(t:ℝ))) :=
    continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.prop.1).ne')
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A finite positive representing measure makes the excess nondecreasing. -/
theorem monotone_bernsteinExcess {L : ℝ} (μ : Measure (Set.Icc (0:ℝ) L)) [IsFiniteMeasure μ] :
    MonotoneOn (bernsteinExcess μ) (Set.Ioi 0) := by
  intro s hs b hb hsb
  apply integral_mono (integrable_bernstein_kernel μ hs) (integrable_bernstein_kernel μ hb)
  intro t
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hs t.prop.1)
    (add_pos_of_pos_of_nonneg hb t.prop.1)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hsb) t.prop.1]

/-- The root-gap comparison once the representing measure of Theorem 2.5 is supplied. -/
theorem root_gap_from_bernstein_representation {L : ℝ} (μ : Measure (Set.Icc (0:ℝ) L))
    [IsFiniteMeasure μ] (q : ℝ → ℝ) (hq : ∀ s>0, q s = s+bernsteinExcess μ s)
    (n : ℕ) {z : ℂ} (hroot : (H n (1:ℂ)).IsRoot z) (hbase : q 1 = ‖z‖)
    {s : ℝ} (hs : 1≤s) : schurConstant*(n+1) < q s-s+1 := by
  have hm := monotone_bernsteinExcess μ (show 1 ∈ Set.Ioi (0:ℝ) by norm_num)
    (show s ∈ Set.Ioi (0:ℝ) by change 0<s; linarith) hs
  rw [hq s (by linarith)]
  rw [hq 1 (by norm_num)] at hbase
  linarith [schur_root_gap n hroot]

end Laguerre
