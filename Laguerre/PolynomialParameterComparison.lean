import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Every fixed polynomial range lies in the subexponential range

The degree threshold may depend on the fixed exponent, but is uniform
in every positive integral parameter below that polynomial bound.
-/

namespace Laguerre
open Real Filter Asymptotics
open scoped Topology

/-- Adding the degree costs only two in a fixed polynomial exponent. -/
theorem add_degree_le_polynomial_bound {n s A : ℕ} (hn : 2 ≤ n)
    (hs : s ≤ n^A) : s+n ≤ n^(A+2) := by
  have hpow : 1 ≤ n^A := one_le_pow₀ (by omega : 1 ≤ n)
  have hnn : n+1 ≤ n^2 := by nlinarith
  calc
    s+n ≤ (n+1)*n^A := by nlinarith
    _ ≤ n^2*n^A := Nat.mul_le_mul_right _ hnn
    _ = n^(A+2) := by rw [← pow_add]; congr 1; omega

/-- The elementary logarithmic comparison needed to apply the proved
subexponential arithmetic uniformly in any fixed polynomial range. -/
theorem eventually_polynomial_parameter_log_lt (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s → s ≤ n^A →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hA : 0 < (A : ℝ)+1 := by positivity
  have hslow := hcast.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1/8)).bound
      (by positivity : (0 : ℝ) < 1/((A : ℝ)+1)))
  filter_upwards [eventually_ge_atTop 2, hslow] with n hn hbound
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  rw [Real.norm_of_nonneg hlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbound
  have hmul : ((A : ℝ)+1)*Real.log (n : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) := by
    have hh : Real.log (n : ℝ) ≤ (n : ℝ)^(1/8 : ℝ)/((A : ℝ)+1) := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hbound
    have hh' := (le_div_iff₀ hA).mp hh
    simpa only [mul_comm] using hh'
  intro s hs hsA
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsA' : (s : ℝ) ≤ (n : ℝ)^A := by exact_mod_cast hsA
  have hh := Real.log_le_log hspos hsA'
  rw [Real.log_pow] at hh
  nlinarith

end Laguerre
