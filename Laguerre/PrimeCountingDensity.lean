import Mathlib.NumberTheory.Chebyshev

/-!
# Zero density of the primes

The elementary Chebyshev upper bound implies that the prime counting
function is sublinear. This is the cardinality estimate needed when
controlling the endpoints of a finite union of prime-indexed intervals.
No prime number theorem is used here.
-/

namespace Laguerre

open Filter Real
open scoped Topology

/-- The real-variable prime counting function has zero relative density. -/
theorem tendsto_primeCounting_floor_div :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ => (Real.log 4 + 1) / Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (Real.log 4 + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  · filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    calc
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤
          ((Real.log 4 + 1) * x / Real.log x) / x :=
        div_le_div_of_nonneg_right hx hx0.le
      _ = (Real.log 4 + 1) / Real.log x := by field_simp

/-- The number of primes at most `n` is `o(n)`. -/
theorem tendsto_primeCounting_div :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    tendsto_primeCounting_floor_div.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- Any fixed positive fraction eventually bounds the number of primes. -/
theorem eventually_primeCounting_lt_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) < ε * n := by
  filter_upwards [tendsto_primeCounting_div.eventually_lt_const hε,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  exact (div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn0)).mp hn

end Laguerre
