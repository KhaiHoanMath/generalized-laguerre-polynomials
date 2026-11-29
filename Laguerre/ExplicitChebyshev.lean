/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license; see third_party/RiemannGaussian_LICENSE.
Authors: David Sanftenberg

Explicit Chebyshev bounds adapted from the prime-error argument at
RiemannGaussian commit bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6.
The separate coarse zero-mass estimate and CoarsePNTDecay supply all
numerical constants. See third_party/ExplicitPNT for source provenance.
-/
import Laguerre.CoarsePNT.HalfLogError
import RiemannGaussian.RosserSchoenfeldDesmoothing
import Mathlib.Analysis.Complex.ExponentialBounds
import Laguerre.CoarsePNTDecay

namespace Laguerre.ExplicitPNT.DesmoothingBudget
noncomputable section
open Real
/-- A quadratic upper bound for the forward exponential at the actual step size. -/
theorem exp_forward {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/1000) :
    exp h ≤ 1+h+(101/100)*h^2 := by
  apply (exp_bound_div_one_sub_of_interval hh (by linarith)).trans
  apply (div_le_iff₀ (by linarith : 0 < 1-h)).mpr
  have hp := mul_nonneg (sq_nonneg h) (show 0 ≤ 1/100-(101/100)*h by linarith)
  nlinarith only [hp]

/-- The forward exponential pays at most a one-percent shift of an error allowance. -/
theorem exp_small {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/1000) : exp h ≤ 101/100 := by
  apply (exp_bound_div_one_sub_of_interval hh (by linarith)).trans
  exact (div_le_iff₀ (by linarith : 0 < 1-h)).mpr (by linarith)

/-- The backward exponential retains its one-sided quadratic saving. -/
theorem exp_backward {h : ℝ} (hh : 0 ≤ h) : exp (-h) ≤ 1-h+h^2 := by
  rw [exp_neg, ← one_div]
  apply (one_div_le_one_div_of_le (by linarith : 0 < h+1) (add_one_le_exp h)).trans
  apply (div_le_iff₀ (by linarith : 0 < h+1)).mpr
  nlinarith [pow_nonneg hh 3]

/-- The elementary linear constant has its actual nonnegative sign. -/
theorem log_constant_nonneg : 0 ≤ log (2*Real.pi) := log_nonneg (by linarith [pi_gt_three])


end
end Laguerre.ExplicitPNT.DesmoothingBudget

namespace Laguerre.ExplicitPNT
noncomputable section
open Real RiemannGaussian

/-- Explicit six-power error for the actual smoothed prime primitive. -/
theorem smoothed_error {t : ℝ} (ht : 1000000≤t) :
    |RosserSchoenfeldPrimePrimitive.value t-
      (exp t-1-log (2*Real.pi)*t)| ≤ exp t/t^6 := by
  have ht0 : 0 < t := by linarith
  let r := sqrt t
  have hr0 : 0 < r := sqrt_pos.mpr ht0
  have hr2 : r^2 = t := sq_sqrt ht0.le
  have hr1000 : 1000≤r := by
    have hsq : (1000 : ℝ)^2≤r^2 := by rw [hr2]; norm_num; exact ht
    exact (sq_le_sq₀ (by norm_num) hr0.le).mp hsq
  have hbudget := Laguerre.CoarsePNTDecay.exponential_budget hr1000
  let H := exp ((3/8)*r)
  have hH : 2 ≤ H := CoarsePNT.HalfLogError.cutoff_ge_two hr1000
  have hmargin := CoarsePNT.HalfLogError.cutoff_margin hr1000
  change (1/10)/r ≤ CoarsePNT.HalfLogStrip.zeroMargin H at hmargin
  have hproduct : (1/10)*r ≤ CoarsePNT.HalfLogStrip.zeroMargin H*t := by
    have hh := mul_le_mul_of_nonneg_right hmargin ht0.le
    have he : ((1/10 : ℝ)/r)*t = (1/10)*r := by rw [← hr2]; field_simp
    rwa [he] at hh
  have he : exp ((1-CoarsePNT.HalfLogStrip.zeroMargin H)*t) ≤ exp t*exp (-(1/10)*r) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have htail : (8+2*log H)/H = (8+(3/4)*r)*exp (-(3/8)*r) := by
    dsimp [H]
    rw [log_exp,neg_mul,exp_neg,div_eq_mul_inv]
    ring
  have hconst : (1/16 : ℝ)+Real.pi^2/24 ≤ 1 := by
    have hp0 := pi_pos
    have hp := pi_lt_four
    nlinarith
  have hexp : exp t*exp (-r^2) = 1 := by rw [hr2,← exp_add,add_neg_cancel,exp_zero]
  have hb := CoarsePNT.HalfLogError.norm_prime_sub_main_lt hH ht0.le
  have hb' : |RosserSchoenfeldPrimePrimitive.value t-(exp t-1-log (2*Real.pi)*t)| <
      (1/16 : ℝ)*(exp ((1-CoarsePNT.HalfLogStrip.zeroMargin H)*t)+1)+
        exp t*((8+2*log H)/H)+Real.pi^2/24 := by
    simpa only [CoarsePNT.ExplicitFormula.mainTerm_eq,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using hb
  apply hb'.le.trans
  calc
    _ ≤ exp t*((1/16 : ℝ)*exp (-(1/10)*r)+
        (8+(3/4)*r)*exp (-(3/8)*r)+exp (-r^2)) := by
      rw [htail]
      have hh : exp t*((1/16 : ℝ)*exp (-(1/10)*r)+
          (8+(3/4)*r)*exp (-(3/8)*r)+exp (-r^2)) =
          (1/16 : ℝ)*(exp t*exp (-(1/10)*r))+
            exp t*((8+(3/4)*r)*exp (-(3/8)*r))+1 := by
        rw [mul_add,hexp]
        ring
      rw [hh]
      linarith
    _ ≤ exp t*(1/r^12) := mul_le_mul_of_nonneg_left hbudget (exp_nonneg t)
    _ = _ := by rw [show r^12 = t^6 by rw [← hr2,← pow_mul]]; ring

private theorem shifted_error {T t : ℝ} (hT : 5000 ≤ T) (ht : 2*T ≤ t)
    (herror : ∀ x : ℝ, T ≤ x →
      |RosserSchoenfeldPrimePrimitive.value x-(exp x-1-log (2*Real.pi)*x)| ≤ exp x/x^6)
    {x : ℝ} (hx : t-1/t^2 ≤ x ∧ x ≤ t+1/t^2) :
    |RosserSchoenfeldPrimePrimitive.value x-(exp x-1-log (2*Real.pi)*x)| ≤
      exp t/t^4 := by
  have ht0 : 0 < t := by linarith
  have hh0 : 0 < 1/t^2 := by positivity
  have hh : 1/t^2 ≤ 1/1000 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have hxt : t/2 ≤ x := by linarith
  have hxT : T ≤ x := by
    by_cases h : T ≤ t-1/t^2
    · exact h.trans hx.1
    · have hTt : T ≤ t/2 := by linarith
      exact hTt.trans hxt
  have hex : exp x ≤ (101/100)*exp t := by
    calc
      _ ≤ exp (t+1/t^2) := exp_le_exp.mpr hx.2
      _ = exp t*exp (1/t^2) := exp_add _ _
      _ ≤ exp t*(101/100) := mul_le_mul_of_nonneg_left
        (DesmoothingBudget.exp_small hh0.le hh) (exp_nonneg t)
      _ = _ := by ring
  have hp : (t/2)^6 ≤ x^6 := pow_le_pow_left₀ (by positivity) hxt 6
  apply (herror x hxT).trans
  apply (div_le_div_of_nonneg_right hex (pow_nonneg (by linarith : 0 ≤ x) 6)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
  apply (div_le_div_iff₀ (by positivity : 0 < (t/2)^6) (by positivity)).mpr
  have ht2 : (101/100 : ℝ)*64 ≤ t^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ exp t*t^4 by positivity)
  nlinarith only [hm]

private theorem log_constant_le_square {t : ℝ} (ht : 5000 ≤ t) :
    log (2*Real.pi) ≤ exp t/t^2 := by
  have hc : log (2*Real.pi) ≤ 4 := by
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_ne_zero]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      log_le_sub_one_of_pos pi_pos,pi_lt_four]
  apply hc.trans
  apply (le_div_iff₀ (show 0 < t^2 by positivity)).mpr
  have he := pow_div_factorial_le_exp t (by linarith : 0 ≤ t) 3
  norm_num [Nat.factorial] at he
  have hp := mul_le_mul_of_nonneg_right (show (24 : ℝ) ≤ t by linarith) (sq_nonneg t)
  nlinarith

/-- Desmoothing the stronger actual prime primitive gives two inverse
logarithms for psi. All moving endpoint errors are paid. -/
theorem psi_error {t : ℝ} (ht : 2000000≤t) :
    |Chebyshev.psi (exp t)-exp t| ≤ 4*exp t/t^2 := by
  have hT : (5000 : ℝ)≤1000000 := by norm_num
  have herror : ∀ x : ℝ, 1000000≤x →
      |RosserSchoenfeldPrimePrimitive.value x-(exp x-1-log (2*Real.pi)*x)| ≤ exp x/x^6 :=
    fun _ hx=>smoothed_error hx
  have ht' : 2*(1000000 : ℝ)≤t := by linarith
  have ht5000 : 5000 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  let h := 1/t^2
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh : h ≤ 1/1000 := by
    dsimp [h]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have he0 := abs_le.mp (shifted_error hT ht' herror (x := t) ⟨by linarith,by linarith⟩)
  have hep := abs_le.mp (shifted_error hT ht' herror (x := t+h) ⟨by dsimp [h]; linarith,le_rfl⟩)
  have hem := abs_le.mp (shifted_error hT ht' herror (x := t-h) ⟨le_rfl,by dsimp [h]; linarith⟩)
  have hc0 := DesmoothingBudget.log_constant_nonneg
  have hc := log_constant_le_square ht5000
  have hup := RosserSchoenfeldDesmoothing.prime_increment_lower (a := t) (b := t+h) (by linarith)
  have hlo := RosserSchoenfeldDesmoothing.prime_increment_upper (a := t-h) (b := t) (by linarith)
  have heq : exp t/t^4 = exp t*h^2 := by dsimp [h]; field_simp
  have heq' : exp t/t^2 = exp t*h := by dsimp [h]; ring
  rw [heq] at he0 hep hem
  rw [heq'] at hc
  have ef := DesmoothingBudget.exp_forward hh0.le hh
  have eb := DesmoothingBudget.exp_backward hh0.le
  have ef' := mul_le_mul_of_nonneg_left ef (exp_nonneg t)
  have eb' := mul_le_mul_of_nonneg_left eb (exp_nonneg t)
  rw [exp_add] at hep
  rw [show exp (t-h) = exp t*exp (-h) by rw [exp_sub,exp_neg]; ring] at hem
  have hp : Chebyshev.psi (exp t)-exp t ≤ 4*exp t*h := by
    apply (mul_le_mul_iff_right₀ hh0).mp
    have hc0' := mul_nonneg hc0 hh0.le
    have hpos := mul_nonneg (exp_nonneg t) (sq_nonneg h)
    nlinarith only [hup,he0.1,hep.2,ef',hc0',hpos]
  have hm : -(4*exp t*h) ≤ Chebyshev.psi (exp t)-exp t := by
    apply (mul_le_mul_iff_right₀ hh0).mp
    have hc' := mul_le_mul_of_nonneg_right hc hh0.le
    nlinarith only [hlo,he0.1,hem.2,eb',hc']
  have hhabs := abs_le.mpr ⟨hm,hp⟩
  simpa only [h,one_div,div_eq_mul_inv,mul_assoc,one_mul] using hhabs

/-- The actual ordinary-prime Chebyshev error has a proved second inverse
logarithm from the stated numerical starting point, after every proper
prime power has been paid. -/
theorem theta_error_exp {t : ℝ} (ht : 2000000≤t) :
    |Chebyshev.theta (exp t)-exp t| ≤ 5*exp t/t^2 := by
  have ht5000 : 5000≤t := by linarith
  have ht0 : 0 < t := by linarith
  have hpower : 2*exp (t/2)*t ≤ exp t/t^2 := by
    have he := pow_div_factorial_le_exp (t/2) (by positivity : 0 ≤ t/2) 4
    norm_num [Nat.factorial] at he
    have hp := mul_le_mul_of_nonneg_right (show (768 : ℝ) ≤ t by linarith)
      (pow_nonneg ht0.le 3)
    have hh : 2*t^3 ≤ exp (t/2) := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh (exp_nonneg (t/2))
    have hprod : exp (t/2)*exp (t/2) = exp t := by rw [← exp_add]; congr 1; ring
    rw [hprod] at hm
    apply (le_div_iff₀ (show 0 < t^2 by positivity)).mpr
    nlinarith only [hm]
  have hsqrt : sqrt (exp t) = exp (t/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_nonneg _)).mp
    rw [sq_sqrt (exp_nonneg _),pow_two,← exp_add]
    congr 1
    ring
  have hp := Chebyshev.psi_sub_theta_le (x := exp t) (one_le_exp_iff.mpr ht0.le)
  rw [hsqrt,log_exp] at hp
  have hp' : |Chebyshev.theta (exp t)-Chebyshev.psi (exp t)| ≤ exp t/t^2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))]
    exact hp.trans hpower
  have hh := (abs_sub_le (Chebyshev.theta (exp t)) (Chebyshev.psi (exp t)) (exp t)).trans
    (add_le_add hp' (psi_error ht))
  exact hh.trans_eq (by ring)

/-- A completely numerical Chebyshev error bound for the actual prime sum. -/
theorem theta_error {x : ℝ} (hx : exp 2000000≤x) :
    |Chebyshev.theta x-x|≤5*x/(log x)^2 := by
  have hx0 : 0<x := (exp_pos 2000000).trans_le hx
  have ht : 2000000≤log x := (le_log_iff_exp_le hx0).mpr hx
  have h := theta_error_exp ht
  rwa [exp_log hx0] at h

end
end Laguerre.ExplicitPNT
