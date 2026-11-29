import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit natural thresholds for the elementary logarithmic comparisons
used in the arithmetic cutoff. This elementary module does not
claim an effective cutoff for the full Laguerre theorem. -/

namespace Laguerre.EffectiveCutoff

/-- An executable, deliberately generous threshold for a fixed logarithmic
power to be dominated by a positive reciprocal integral power. -/
def logPowerThreshold (K m d : ℕ) : ℕ :=
  3 ^ (K * (m+1).factorial * d^(m+1) + 1)

theorem constant_log_pow_lt_rpow_of_threshold (K m d n : ℕ)
    (hd : 0 < d) (hn : logPowerThreshold K m d ≤ n) :
    (K : ℝ) * (Real.log n)^m < (n : ℝ)^(1/(d : ℝ)) := by
  let A : ℕ := K * (m+1).factorial * d^(m+1)
  have hpow : (3 : ℝ)^(A+1) ≤ n := by
    exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hpow
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hlog : (A : ℝ) < Real.log n := by
    have hA : (A : ℝ) < ((A+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self A
    apply hA.trans_le
    calc
      ((A+1 : ℕ) : ℝ) ≤ ((A+1 : ℕ) : ℝ) * Real.log 3 := by
        simpa using mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg (A+1))
      _ = Real.log ((3 : ℝ)^(A+1)) := (Real.log_pow 3 (A+1)).symm
      _ ≤ Real.log n := Real.log_le_log (by positivity) hpow
  have hlog0 : 0 < Real.log n := lt_of_le_of_lt (Nat.cast_nonneg A) hlog
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hf0 : (0 : ℝ) < (m+1).factorial := by exact_mod_cast Nat.factorial_pos (m+1)
  have hterm : (K : ℝ) * (Real.log n)^m <
      (Real.log n / d)^(m+1) / (m+1).factorial := by
    rw [div_pow, div_div]
    apply (lt_div_iff₀ (mul_pos (pow_pos hd0 _) hf0)).mpr
    calc
      (K : ℝ) * (Real.log n)^m * ((d : ℝ)^(m+1) * (m+1).factorial) =
          (A : ℝ) * (Real.log n)^m := by
        dsimp only [A]
        push_cast
        ring
      _ < Real.log n * (Real.log n)^m := mul_lt_mul_of_pos_right hlog (pow_pos hlog0 m)
      _ = (Real.log n)^(m+1) := by rw [pow_succ]; ring
  have hTaylor := Real.pow_div_factorial_le_exp (Real.log n / d)
    (div_nonneg hlog0.le hd0.le) (m+1)
  apply (hterm.trans_le hTaylor).trans_eq
  rw [Real.rpow_def_of_pos hn0]
  congr 1
  ring


end Laguerre.EffectiveCutoff
