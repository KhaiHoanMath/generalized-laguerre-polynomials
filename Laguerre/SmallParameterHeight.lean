import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary height comparisons in the small-parameter range

These estimates supply the scale comparisons used to combine the Padé
factor-degree bound with primes in a short interval.
-/

namespace Laguerre

/-- The whole range `s < n^(5/2)` has logarithmic height at most `4 log n`. -/
theorem small_parameter_log_height {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hsmall : (s : ℝ) < (n : ℝ)^(5/2 : ℝ)) :
    Real.log ((s : ℝ)+n) ≤ 4*Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hpow : (n : ℝ)^(5/2 : ℝ) ≤ (n : ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn3 : (n : ℝ) ≤ (n : ℝ)^3 := le_self_pow₀ hn1 (by decide : 3 ≠ 0)
  have hsum : (s : ℝ)+n ≤ (n : ℝ)^4 := by
    calc
      (s : ℝ)+n ≤ (n : ℝ)^3+(n : ℝ)^3 := add_le_add (hsmall.le.trans hpow) hn3
      _ = 2*(n : ℝ)^3 := by ring
      _ ≤ (n : ℝ)*(n : ℝ)^3 := mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = (n : ℝ)^4 := by ring
  have h := Real.log_le_log (add_pos_of_pos_of_nonneg hs0 (Nat.cast_nonneg n)) hsum
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- Multiplication by the square root turns the boundary exponent into a cube. -/
theorem rpow_five_halves_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x^(5/2 : ℝ)*Real.sqrt x = x^3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hx (by norm_num : (5/2 : ℝ)+1/2 ≠ 0)]
  norm_num

end Laguerre
