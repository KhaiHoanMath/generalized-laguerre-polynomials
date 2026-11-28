import Laguerre.UniformPolynomialComparison

/-!
# Fixed logarithmic powers lie in the subexponential range

A single degree threshold controls an entire parameter range whose
logarithm is bounded by any fixed power of the logarithm of the degree.
-/

namespace Laguerre
open Real Filter Asymptotics
open scoped Topology

/-- Every fixed power of `log n` is eventually strictly smaller than
every fixed positive real power of `n`. -/
theorem eventually_log_nat_pow_lt_rpow (k : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ))^k<(n : ℝ)^a := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^k) =o[atTop] (fun x : ℝ => x^a) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (k : ℝ) ha
  have hslow := (hlittle.bound (by norm_num : (0 : ℝ)<1/2)).filter_mono hcast
  filter_upwards [hslow,eventually_ge_atTop (2 : ℕ)] with n hslow hn
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0≤Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  change ‖(Real.log (n : ℝ))^k‖≤(1/2)*‖(n : ℝ)^a‖ at hslow
  rw [Real.norm_of_nonneg (pow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le a)] at hslow
  have hp := Real.rpow_pos_of_pos hn0 a
  linarith

end Laguerre
