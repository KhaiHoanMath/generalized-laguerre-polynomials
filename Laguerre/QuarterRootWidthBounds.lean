import Laguerre.PrimeSemiprimeQuarterWidths
import Laguerre.ParameterHeightExponent
import Laguerre.PolylogParameterComparison

/-!
# The integral exponent in the fourth-root parameter range

The numerical margin in the Farey-energy height cutoff absorbs the
ceiling needed to control every large-prime valuation. Consequently
the fourth-root prime-and-semiprime family applies to the actual
parameter and all its node exponents.
-/

namespace Laguerre
open Real Filter

/-- The factor `4800` leaves room for the natural ceiling, already
for `n ≥ 16`. No asymptotic or logarithmic-form estimate is used. -/
theorem heightExponent_le_quarter_of_log_quotient {n s : ℕ}
    (hn : 16 ≤ n) (hs : 0 < s)
    (hparam : Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ)) :
    (heightExponent n s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := by
  let A : ℝ := ((n : ℝ)/4800)^(1/4 : ℝ)
  let T : ℝ := (n : ℝ)^(1/4 : ℝ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hT0 : 0 ≤ T := Real.rpow_nonneg hn0 _
  have hA4 : A^4 = (n : ℝ)/4800 := by
    dsimp [A]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ)/4800)]
    norm_num
  have hT4 : T^4 = (n : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hn0]
    norm_num
  have htwoT : 2 ≤ T := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT0 (by decide : 4 ≠ 0)).mp
    rw [hT4]
    norm_num
    exact_mod_cast hn
  have htwoA : 2*A ≤ T := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2*A) hT0 (by decide : 4 ≠ 0)).mp
    rw [mul_pow, hA4, hT4]
    norm_num
    linarith
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hquot0 : 0 ≤ Real.log ((s : ℝ)+n)/Real.log n :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog.le
  have hceil := Nat.ceil_lt_add_one hquot0
  change (heightExponent n s : ℝ) < Real.log ((s : ℝ)+n)/Real.log n+1 at hceil
  change Real.log ((s : ℝ)+n)/Real.log n ≤ A at hparam
  change (heightExponent n s : ℝ) ≤ T
  linarith

/-- The same parameter range lies inside the already proved primitive
range `log s ≤ sqrt n`, uniformly for sufficiently large degree. -/
theorem eventually_quarter_root_height_log_le_sqrt :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ) →
      Real.log (s : ℝ) ≤ Real.sqrt n := by
  filter_upwards [eventually_log_nat_pow_lt_rpow 1 (by norm_num : (0 : ℝ) < 1/4),
    eventually_ge_atTop (2 : ℕ)] with n hslow hn
  intro s hs hparam
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hsmall : Real.log (n : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := by
    simpa only [pow_one] using hslow.le
  have hscale : ((n : ℝ)/4800)^(1/4 : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hheight := (div_le_iff₀ hlog).mp hparam
  calc
    Real.log (s : ℝ) ≤ Real.log ((s : ℝ)+n) :=
      Real.log_le_log hsR (le_add_of_nonneg_right hn0.le)
    _ ≤ ((n : ℝ)/4800)^(1/4 : ℝ)*Real.log n := hheight
    _ ≤ (n : ℝ)^(1/4 : ℝ)*(n : ℝ)^(1/4 : ℝ) :=
      mul_le_mul hscale hsmall hlog.le (Real.rpow_nonneg hn0.le _)
    _ = Real.sqrt n := by
      rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]
      norm_num

end Laguerre
