import Laguerre.UniformPolynomialComparison

/-!
# An integral exponent controlling all large-prime node valuations

The ceiling of `log(s+n)/log n` supplies a single natural upper bound
for every valuation at a prime greater than `n`. The elementary bounds
here connect the counting arguments with the parameter-height ranges.
-/

noncomputable section
namespace Laguerre
open Real Filter
open scoped Topology

/-- The common integral height exponent for all nodes `s+j`, `j<n`. -/
def heightExponent (n s : ℕ) : ℕ :=
  ⌈Real.log ((s : ℝ)+n)/Real.log n⌉₊

theorem heightExponent_log_bound (n s : ℕ) :
    Real.log ((s : ℝ)+n)/Real.log n ≤ (heightExponent n s : ℝ) :=
  Nat.le_ceil _

/-- The same exponent bounds the parameter by an integral power. -/
theorem heightExponent_parameter_le_power {n s : ℕ} (hn : 2≤n) (hs : 0<s) :
    s ≤ n^(heightExponent n s) := by
  have hnR : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hsR : (0 : ℝ)<s := by exact_mod_cast hs
  have hlog : 0<Real.log (n : ℝ) := Real.log_pos hnR
  have hsum := (div_le_iff₀ hlog).mp (heightExponent_log_bound n s)
  have hparam := Real.log_le_log hsR (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hpower : Real.log (s : ℝ) ≤ Real.log ((n : ℝ)^heightExponent n s) := by
    rw [Real.log_pow]
    exact hparam.trans hsum
  have h := (Real.log_le_log_iff hsR (pow_pos (by linarith) _)).mp hpower
  exact_mod_cast h

/-- When `s≥n`, the ceiling loses at most two units. -/
theorem heightExponent_le_log_parameter_add_two {n s : ℕ}
    (hn : 2≤n) (hsn : n≤s) :
    (heightExponent n s : ℝ) ≤ Real.log (s : ℝ)/Real.log n+2 := by
  have hnR : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hsR : (0 : ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hlog : 0<Real.log (n : ℝ) := Real.log_pos hnR
  have hsnR : (n : ℝ)≤s := by exact_mod_cast hsn
  have hsum : Real.log ((s : ℝ)+n) ≤ Real.log 2+Real.log s := by
    rw [←Real.log_mul (by norm_num : (2 : ℝ)≠0) hsR.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hln2 : Real.log (2 : ℝ)≤Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hquotnn : 0≤Real.log ((s : ℝ)+n)/Real.log n := by
    apply div_nonneg _ hlog.le
    exact Real.log_nonneg (by linarith)
  have hceil := Nat.ceil_lt_add_one hquotnn
  change (heightExponent n s : ℝ)<Real.log ((s : ℝ)+n)/Real.log n+1 at hceil
  have hquot : Real.log ((s : ℝ)+n)/Real.log n ≤
      Real.log (s : ℝ)/Real.log n+1 := by
    apply (div_le_iff₀ hlog).mpr
    have hcancel : (Real.log (s : ℝ)/Real.log n+1)*Real.log n =
        Real.log s+Real.log n := by field_simp
    rw [hcancel]
    linarith
  linarith

/-- A lower bound for the parameter height in terms of the integral
exponent. It is useful when the exponent exceeds a fixed constant. -/
theorem heightExponent_mul_log_le {n s : ℕ} (hn : 2≤n) (hsn : n≤s) :
    ((heightExponent n s : ℝ)-2)*Real.log n ≤ Real.log s := by
  have hlog : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have h := heightExponent_le_log_parameter_add_two hn hsn
  have hquot : (heightExponent n s : ℝ)-2 ≤ Real.log (s : ℝ)/Real.log n := by linarith
  exact (le_div_iff₀ hlog).mp hquot

/-- The ceiling exponent stays below the sixth logarithmic power
uniformly throughout the lower parameter range. -/
theorem eventually_heightExponent_le_log_pow_six :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, n≤s → Real.log (s : ℝ)≤(Real.log n)^6 →
      (heightExponent n s : ℝ)≤(Real.log n)^6 := by
  have hlim := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hlim.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with n hnlog hn
  change 2≤Real.log (n : ℝ) at hnlog
  intro s hsn hs
  have hlog : 0<Real.log (n : ℝ) := by linarith
  have hquot : Real.log (s : ℝ)/Real.log n ≤ (Real.log n)^5 := by
    apply (div_le_iff₀ hlog).mpr
    nlinarith [show (Real.log (n : ℝ))^5*Real.log n=(Real.log n)^6 by ring]
  have hpow6 : 2*(Real.log n)^5≤(Real.log n)^6 := by
    have hh := mul_le_mul_of_nonneg_right hnlog (pow_nonneg hlog.le 5)
    nlinarith [show (Real.log (n : ℝ))^5*Real.log n=(Real.log n)^6 by ring]
  have hpow5 : 2≤(Real.log (n : ℝ))^5 := by
    have hh := pow_le_pow_right₀ (by linarith : 1≤Real.log (n : ℝ)) (by decide : 1≤5)
    exact hnlog.trans (by simpa only [pow_one] using hh)
  have he := heightExponent_le_log_parameter_add_two hn hsn
  linarith

end Laguerre
