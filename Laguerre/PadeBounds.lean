import Laguerre.Pade
import Laguerre.RealRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Archimedean bounds for the Padé norm

The comparison with the positive real member of the family permits direct
application of Euler's gamma integral. A tangent to the logarithm gives the
one-parameter bound in the resultant calculation.
-/

namespace Laguerre
open Polynomial MeasureTheory Set Real Filter
open scoped BigOperators Topology

/-- Nonnegative coefficients bound the complex Laguerre polynomial by its real
value at the modulus. -/
theorem norm_eval_H_le_eval_norm (m : ℕ) (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖(H m (s : ℂ)).eval z‖ ≤ (H m s).eval ‖z‖ := by
  rw [eval_H, eval_H]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hcast : ((rising s (m-j) : ℝ) : ℂ) = rising (s : ℂ) (m-j) :=
    map_rising (algebraMap ℝ ℂ) s (m-j)
  rw [← hcast, norm_mul, norm_mul, norm_pow]
  simp only [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rising_pos hs (m-j))]
  rfl

private theorem scaled_gamma_moment (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, t^n * exp (-(a*t))) = (1/a)^(n+1) * n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) ha
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial] at h
  simpa only [rpow_natCast, ← Nat.cast_succ, Nat.succ_eq_add_one] using h

private theorem scaled_gamma_integrable (n : ℕ) (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^n * exp (-(a*t))) (Ioi 0) := by
  by_contra h
  have hval := scaled_gamma_moment n a ha
  rw [integral_undef h] at hval
  have : 0 < (1/a)^(n+1) * n.factorial := by positivity
  linarith

/-- At a general tangent point, `1+u` is bounded by a positive exponential
whose value and derivative agree at `u=v`. -/
private theorem tangent_one_add {v u : ℝ} (hv : 0 ≤ v) :
    1+u ≤ (1+v)*exp ((u-v)/(1+v)) := by
  have hp : 0 < 1+v := by linarith
  have h := Real.add_one_le_exp ((u-v)/(1+v))
  calc
    1+u = (1+v)*((u-v)/(1+v)+1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

private theorem gamma_tangent_pointwise (r n : ℕ) {R v t : ℝ}
    (hR : 0 < R) (hv : 0 ≤ v) (ht : 0 < t) :
    (R+t)^r * gammaWeight ((n:ℝ)+1) t ≤
      ((R*(1+v))^r * exp (-(r:ℝ)*v/(1+v))) *
       (t^n * exp (-((1-r/(R*(1+v)))*t))) := by
  have hp : 0 < 1+v := by linarith
  have he : R+t ≤ R*(1+v)*exp ((t/R-v)/(1+v)) := by
    calc
      _ = R*(1+t/R) := by field_simp
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (tangent_one_add (u := t/R) hv) hR.le
  have hpow := pow_le_pow_left₀ (by linarith) he r
  rw [gammaWeight, add_sub_cancel_right, rpow_natCast]
  calc
    _ ≤ (R*(1+v)*exp ((t/R-v)/(1+v)))^r * (exp (-t) * t^n) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul]
      calc
        _ = (R*(1+v))^r*t^n*exp ((r:ℝ)*((t/R-v)/(1+v))+(-t)) := by
          rw [exp_add]; ring
        _ = (R*(1+v))^r*t^n*exp (-(r:ℝ)*v/(1+v) + (-((1-r/(R*(1+v)))*t))) := by
          congr 2
          field_simp
          ring
        _ = _ := by rw [exp_add]; ring

/-- The parameterized archimedean Padé inequality. It holds at every complex
argument of modulus `R>0`, as soon as the exponential rate is positive. -/
theorem pade_archimedean_tangent (n r : ℕ) (z : ℂ) {v : ℝ} (hv : 0 ≤ v)
    (hR : 0 < ‖z‖) (hdecay : (r:ℝ) < ‖z‖*(1+v)) :
    ‖(H r ((n:ℂ)+1)).eval z‖ ≤
      ((‖z‖*(1+v))^r * exp (-(r:ℝ)*v/(1+v))) *
        (1/(1-r/(‖z‖*(1+v))))^(n+1) := by
  let R := ‖z‖
  let a := 1-(r:ℝ)/(R*(1+v))
  let K := (R*(1+v))^r * exp (-(r:ℝ)*v/(1+v))
  have hr : 0 < R := hR
  have hrv : 0 < R*(1+v) := by positivity
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hrv).mpr hdecay)
  have hpoint : ∀ t ∈ Ioi (0:ℝ), (R+t)^r*gammaWeight ((n:ℝ)+1) t ≤
      K*(t^n * exp (-(a*t))) := fun t ht => gamma_tangent_pointwise r n hr hv ht
  have hI : (∫ t in Ioi (0:ℝ), (R+t)^r*gammaWeight ((n:ℝ)+1) t) ≤
      ∫ t in Ioi (0:ℝ), K*(t^n*exp (-(a*t))) := by
    refine integral_mono_of_nonneg ?_ ((scaled_gamma_integrable n a ha).const_mul K) ?_
    · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      change 0 ≤ (R+t)^r * (exp (-t) * t^((n:ℝ)+1-1))
      exact mul_nonneg (pow_nonneg (add_nonneg hr.le (show 0 ≤ t from le_of_lt ht)) _) (mul_nonneg
        (exp_pos _).le (rpow_nonneg (show 0 ≤ t from le_of_lt ht) _))
    · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
        (fun t ht => hpoint t ht)
  rw [← gamma_integral_H _ _ _ (by positivity), Gamma_nat_eq_factorial, integral_const_mul,
    scaled_gamma_moment n a ha, ← mul_assoc] at hI
  have hnat : 0 < (n.factorial : ℝ) := by positivity
  have hnorm := norm_eval_H_le_eval_norm r ((n:ℝ)+1) (by positivity) z
  push_cast at hnorm
  exact hnorm.trans ((mul_le_mul_iff_left₀ hnat).mp hI)

/-- Taking the tangent point zero gives the first complex bound in the
resultant proof. -/
theorem pade_archimedean_budget (n r : ℕ) (z : ℂ) (hr : (r:ℝ) < ‖z‖) :
    ‖(H r ((n:ℂ)+1)).eval z‖ ≤ ‖z‖^(n+r+1)/(‖z‖-r)^(n+1) := by
  have h := pade_archimedean_tangent n r z (v := 0) (by norm_num)
    (lt_of_le_of_lt (by positivity) hr) (by simpa using hr)
  simp only [add_zero, mul_one, mul_zero, zero_div, exp_zero] at h
  apply h.trans_eq
  have hR : (‖z‖ : ℝ) ≠ 0 := (lt_of_le_of_lt (by positivity : 0 ≤ (r:ℝ)) hr).ne'
  have he : 1/(1-(r:ℝ)/‖z‖) = ‖z‖/(‖z‖-r) := by
    field_simp
  rw [he, div_pow, ← mul_div_assoc, ← pow_add]
  congr 2
  omega

/-- Intercept of the tangent line to `log (1+x)` at `v`. -/
noncomputable def tangentLoss (v : ℝ) : ℝ := log (1+v) - v/(1+v)

theorem tangentLoss_le {v : ℝ} (hv : 0 ≤ v) : tangentLoss v ≤ v^2/2 := by
  have hp : 0 < 1+v := by linarith
  have h := Real.self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ 1+v by linarith))
  rw [sinh_eq, exp_neg, exp_log hp] at h
  unfold tangentLoss
  calc
    _ ≤ ((1+v) - (1+v)⁻¹)/2 - v/(1+v) := sub_le_sub_right h _
    _ = v^2/(2*(1+v)) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (sq_nonneg v) (by norm_num)
      linarith

/-- The tangent estimate in the denominator form used in the manuscript. -/
theorem pade_tangent_denominator (n r : ℕ) (z : ℂ) {v : ℝ} (hv : 0 ≤ v)
    (hR : 0 < ‖z‖) (hdecay : (r:ℝ) < ‖z‖*(1+v)) :
    ‖(H r ((n:ℂ)+1)).eval z‖ ≤ ‖z‖^(n+r+1) /
      (exp (-(r:ℝ)*tangentLoss v/(n+1))*(‖z‖ - r/(1+v)))^(n+1) := by
  have h := pade_archimedean_tangent n r z hv hR hdecay
  let R := ‖z‖
  have hRp : 0 < R := hR
  have hp : 0 < 1+v := by linarith
  have hN : (n:ℝ)+1 ≠ 0 := by positivity
  have hrp : R-(r:ℝ)/(1+v) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ hp).mpr hdecay))
  have hconv : 1/(1-(r:ℝ)/(R*(1+v))) = R/(R-(r:ℝ)/(1+v)) := by field_simp
  have hK : (1+v)^r * exp (-(r:ℝ)*v/(1+v)) = exp ((r:ℝ)*tangentLoss v) := by
    rw [tangentLoss, mul_sub, exp_sub, exp_nat_mul, exp_log hp]
    rw [show -(r:ℝ)*v/(1+v) = -((r:ℝ)*(v/(1+v))) by ring, exp_neg]
    simp only [div_eq_mul_inv]
  have hE : (exp (-(r:ℝ)*tangentLoss v/(n+1)))^(n+1) = (exp ((r:ℝ)*tangentLoss v))⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    push_cast
    congr 1
    field_simp
  apply h.trans_eq
  change (R*(1+v))^r * _ * (1/(1-(r:ℝ)/(R*(1+v))))^(n+1) = _
  rw [hconv, mul_pow, mul_assoc (R^r), hK, div_pow, mul_pow (exp _), hE]
  change _ = R^(n+r+1) / _
  rw [show n+r+1 = r+(n+1) by omega, pow_add]
  field_simp
  simp only [R, pow_add, pow_succ, mul_comm, mul_assoc]

/-- Archimedean estimate behind the improved constant `log 2 + 1/2`.
The strict inequality uses the strict lower annulus `R > r+1`. -/
theorem pade_archimedean_sqrt (n r : ℕ) (z : ℂ) (hn : 0 < n) (hr : n+1 ≤ r)
    (hR : (r:ℝ)+1 < ‖z‖) :
    ‖(H r ((n:ℂ)+1)).eval z‖ < ‖z‖^(n+r+1) /
      (exp (-(1/2 : ℝ))*sqrt (((r:ℝ)+1)*n)/2)^(n+1) := by
  let R := ‖z‖
  let v := sqrt (((n:ℝ)+1)/r)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hR' : 0 < R := by dsimp [R]; linarith
  have hrN : (n:ℝ)+1 ≤ r := by exact_mod_cast hr
  have hv : 0 < v := sqrt_pos.mpr (div_pos hN hr')
  have hsq : v^2 = ((n:ℝ)+1)/r := sq_sqrt (by positivity)
  have hv1 : v ≤ 1 := by
    have h := (div_le_one hr').mpr hrN
    nlinarith
  have hrv : (r:ℝ)*v^2 = n+1 := by rw [hsq]; field_simp
  have hdecay : (r:ℝ) < R*(1+v) := by
    have h := mul_pos hR' hv
    change (r:ℝ)+1 < R at hR
    linarith
  have h := pade_tangent_denominator n r z hv.le hR' hdecay
  apply h.trans_lt
  have hφ := mul_le_mul_of_nonneg_left (tangentLoss_le hv.le) hr'.le
  have hquot : -(1/2 : ℝ) ≤ -(r:ℝ)*tangentLoss v/(n+1) := by
    apply (le_div_iff₀ hN).mpr
    nlinarith
  have hexp := exp_le_exp.mpr hquot
  have hroot : sqrt (((r:ℝ)+1)*n) ≤ r*v := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hr'.le hv.le, ?_⟩
    calc
      _ ≤ (r:ℝ)*(n+1) := by nlinarith
      _ = _ := by rw [← hrv]; ring
  have hl : sqrt (((r:ℝ)+1)*n)/2 < R-r/(1+v) := by
    have hp : 0 < 1+v := by positivity
    have hh : (r:ℝ)*v/2 ≤ r*v/(1+v) :=
      div_le_div_of_nonneg_left (mul_nonneg hr'.le hv.le) hp (by linarith)
    have hid : R-r/(1+v) = R-r+r*v/(1+v) := by field_simp; ring
    rw [hid]
    change (r:ℝ)+1 < R at hR
    linarith
  have hstrict : exp (-(1/2 : ℝ))*sqrt (((r:ℝ)+1)*n)/2 <
      exp (-(r:ℝ)*tangentLoss v/(n+1)) * (R-r/(1+v)) := by
    rw [mul_div_assoc]
    exact (mul_lt_mul_of_pos_left hl (exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_right hexp (by linarith [sqrt_nonneg (((r:ℝ)+1)*n)]))
  have hbase : 0 < exp (-(1/2 : ℝ))*sqrt (((r:ℝ)+1)*n)/2 := by positivity
  exact div_lt_div_of_pos_left (pow_pos hR' _) (pow_pos hbase _)
    (pow_lt_pow_left₀ hstrict hbase.le (by omega))

end Laguerre
