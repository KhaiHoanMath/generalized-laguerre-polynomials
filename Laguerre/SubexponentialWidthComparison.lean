import Laguerre.SmallPowerParameterArithmetic

/-!
# Height and mass comparisons for a prime-counting surplus of widths

An excess of `c*n/log n` coprime widths over the prime-counting deletion
budget suffices whenever the parameter logarithm exceeds a fixed
positive power of the degree. The integral valuation bound remains
within `n^a` throughout the range `log s ≤ n^a` once `n` is large.
-/

namespace Laguerre
open Real Filter Asymptotics
open scoped Topology

/-- The ceiling overhead fits below the same real power of the degree,
without shrinking its exponent. -/
theorem heightExponent_le_power_of_log_bound {n s : ℕ} {a : ℝ}
    (hn : 2≤n) (hsn : n≤s) (hu : 2≤Real.log (n : ℝ))
    (hlarge : 4≤(n : ℝ)^a) (hparam : Real.log (s : ℝ)≤(n : ℝ)^a) :
    (heightExponent n s : ℝ)≤(n : ℝ)^a := by
  have hu0 : 0<Real.log (n : ℝ) := by linarith
  have hp0 : 0≤(n : ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg n) a
  have hdiv : Real.log (s : ℝ)/Real.log n≤(n : ℝ)^a/2 := by
    apply (div_le_iff₀ hu0).mpr
    have hh := mul_le_mul_of_nonneg_left hu (show 0≤(n : ℝ)^a/2 by positivity)
    nlinarith
  have he := heightExponent_le_log_parameter_add_two hn hsn
  linarith

/-- A fixed positive power absorbs any fixed multiple of `log² n`. -/
theorem eventually_log_sq_le_mul_rpow {c ε : ℝ} (hc : 0<c) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ))^2≤c*(n : ℝ)^ε := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hh := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).bound hc).filter_mono hcast
  filter_upwards [hh,eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hlog : 0≤Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  change ‖(Real.log (n : ℝ))^(2 : ℝ)‖≤c*‖(n : ℝ)^ε‖ at hn
  simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] using hn

/-- A surplus of widths beyond the exact prime-counting deletion cost
forces the strict logarithmic mass inequality. -/
theorem coprime_width_surplus_mass {c N u v W P : ℝ}
    (hc : 0<c) (hN : 0<N) (hu : 0<u)
    (hcount : c*N/u≤W-P) (hparameter : u^2<c*v) :
    N*u<(W-P)*v := by
  have hv : 0<v := by
    by_contra h
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)
    nlinarith [sq_nonneg u]
  have hmul := mul_lt_mul_of_pos_left hparameter hN
  calc
    N*u < c*N*v/u := (lt_div_iff₀ hu).mpr (by nlinarith)
    _ = (c*N/u)*v := by ring
    _ ≤ (W-P)*v := mul_le_mul_of_nonneg_right hcount hv.le

end Laguerre
