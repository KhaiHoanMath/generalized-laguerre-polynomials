import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eventual numerical comparisons for subpower block counts

These estimates isolate the elementary real-analysis input in the
prime-width selection argument. The small losses in the logarithmic
exponent leave room for the strict inequalities used in that argument.
-/

namespace Laguerre

open Filter Real Asymptotics

/-- Above the cubic-over-logarithmic threshold, the logarithmic height is
at least `2.999 log n`, uniformly in the parameter. -/
theorem eventually_log_height_of_cubic_div_log :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      (n : ℝ)^3 / (10*Real.log n) < s →
      (2999/1000 : ℝ)*Real.log n ≤ Real.log s := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).bound
    (by norm_num : (0 : ℝ) < 1/10)).filter_mono hcast
  filter_upwards [hslow, hcast.eventually_gt_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hslow' : 10*Real.log n ≤ (n : ℝ)^(1/1000 : ℝ) := by
    change ‖Real.log (n : ℝ)‖ ≤ (1/10 : ℝ)*‖(n : ℝ)^(1/1000 : ℝ)‖ at hn
    rw [Real.norm_of_nonneg hlog.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
    linarith
  have hpow : (n : ℝ)^(2999/1000 : ℝ) ≤ (n : ℝ)^3/(10*Real.log n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (n : ℝ)^(2999/1000 : ℝ)*(10*Real.log n) ≤
          (n : ℝ)^(2999/1000 : ℝ)*(n : ℝ)^(1/1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hslow' (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ)^3 := by rw [← Real.rpow_add hn0]; norm_num
  intro s hs
  have hh := Real.log_lt_log (Real.rpow_pos_of_pos hn0 (2999/1000 : ℝ))
    (hpow.trans_lt hs)
  rw [Real.log_rpow hn0] at hh
  exact hh.le

/-- The square of the `n^0.505` subpower threshold eventually exceeds
`2000 n`. -/
theorem eventually_subpower_square_gt_linear :
    ∀ᶠ n : ℕ in atTop, 2000*(n : ℝ) < ((n : ℝ)^(101/200 : ℝ))^2 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hgrowth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp
    hcast).eventually_gt_atTop 2000
  filter_upwards [hgrowth, hcast.eventually_gt_atTop 0] with n hn hn0
  have heq : (n : ℝ)*(n : ℝ)^(1/100 : ℝ) = ((n : ℝ)^(101/200 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hn0.le]
    calc
      (n : ℝ)*(n : ℝ)^(1/100 : ℝ) =
          (n : ℝ)^(1 : ℝ)*(n : ℝ)^(1/100 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ)^((101/200 : ℝ)*(2 : ℕ)) := by
        rw [← Real.rpow_add hn0]
        norm_num
  rw [← heq]
  simpa only [mul_comm, Function.comp_def] using mul_lt_mul_of_pos_right hn hn0

end Laguerre
