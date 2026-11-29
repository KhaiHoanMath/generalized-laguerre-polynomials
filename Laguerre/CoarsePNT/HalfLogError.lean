/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Sanftenberg

Separate coarse-mass adapter for the proved half-logarithm zero-free strip
at RiemannGaussian commit bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6.
The upstream zero-free theorem and all its assumptions are retained.
-/
import Laguerre.CoarsePNT.SmoothedError
import Laguerre.CoarsePNT.HalfLogStrip
import Laguerre.CoarsePNT.ZeroGap

namespace RiemannGaussian.CoarsePNT.HalfLogError
noncomputable section
open Real

/-- The proved half-logarithm strip applies to every genuine zero, since
the elementary low-height exclusion already gives absolute ordinate above one. -/
theorem re_le_cutoff_edge {T : ℝ} (hT : 0 ≤ T) (ρ : NontrivialZetaZero)
    (hρ : |ρ.1.im| ≤ T) : ρ.1.re ≤ 1-CoarsePNT.HalfLogStrip.zeroMargin T := by
  have hy : 1 ≤ |ρ.1.im| := by
    have hsq := CoarsePNT.ZeroGap.nontrivialZetaZero_im_sq_gt_three ρ
    have ha := abs_nonneg ρ.1.im
    nlinarith [sq_abs ρ.1.im]
  have hh : CoarsePNT.HalfLogStrip.zeroMargin T ≤ CoarsePNT.HalfLogStrip.zeroMargin ρ.1.im := by
    have hpos : 0 < 24 * localZetaLogHeight ρ.1.im := by
      have h := CoarsePNT.HalfLogStrip.three_lt_logHeight ρ.1.im
      positivity
    unfold CoarsePNT.HalfLogStrip.zeroMargin
    apply div_le_div_of_nonneg_left (by norm_num) hpos
    unfold localZetaLogHeight
    rw [abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by linarith)) (by norm_num)
  linarith [CoarsePNT.HalfLogStrip.margin_lt_one_sub_re ρ hy]

/-- An unconditional smoothed prime estimate using only the classical
three-frequency square and the separately proved coarse full-zero mass. -/
theorem norm_prime_sub_main_lt {T t : ℝ} (hT : 2 ≤ T) (ht : 0 ≤ t) :
    ‖(RosserSchoenfeldPrimePrimitive.value t : ℂ)-CoarsePNT.ExplicitFormula.mainTerm t‖ <
      (1/16 : ℝ)*(exp ((1-CoarsePNT.HalfLogStrip.zeroMargin T)*t)+1)+
        exp t*((8+2*log T)/T)+Real.pi^2/24 := by
  exact CoarsePNT.SmoothedError.norm_prime_sub_main_lt hT ht
    (re_le_cutoff_edge (by linarith))

/-- The explicit tail cutoff is above two on the required numerical range. -/
theorem cutoff_ge_two {r : ℝ} (hr : 1000 ≤ r) : 2 ≤ exp ((3/8)*r) := by
  have hh := add_one_le_exp ((3/8)*r)
  linarith

/-- The weaker proved strip still supplies enough decay at the same cutoff. -/
theorem cutoff_margin {r : ℝ} (hr : 1000 ≤ r) :
    (1/10)/r ≤ CoarsePNT.HalfLogStrip.zeroMargin (exp ((3/8)*r)) := by
  have hr0 : 0 < r := by linarith
  have hH : 22 ≤ exp ((3/8)*r) := by
    have hh := add_one_le_exp ((3/8)*r)
    linarith
  have hl : log (exp ((3/8)*r)+22) ≤ (3/8)*r+1 := by
    calc
      _ ≤ log (2*exp ((3/8)*r)) := log_le_log (by positivity) (by linarith)
      _ = log 2+(3/8)*r := by rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd : 0 < 24 * localZetaLogHeight (exp ((3/8)*r)) := by
    have h := CoarsePNT.HalfLogStrip.three_lt_logHeight (exp ((3/8)*r))
    positivity
  unfold CoarsePNT.HalfLogStrip.zeroMargin
  apply (div_le_div_iff₀ hr0 hd).mpr
  unfold localZetaLogHeight
  rw [abs_of_pos (exp_pos _)]
  nlinarith

end
end RiemannGaussian.CoarsePNT.HalfLogError
