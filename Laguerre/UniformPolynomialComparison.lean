import Laguerre.PolynomialParameterComparison
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A uniform subexponential comparison for growing polynomial exponents

Both `(6*(A+2)!)^4 ≤ log n` and the linear admissibility condition
`96000*(A+2)! ≤ log n` bound `A` by `log n`.
Consequently `s ≤ n^A` implies `log s ≤ (log n)^2`, which lies below
`n^(1/8)` after one degree threshold independent of `A` and `s`.
Every fixed exponent eventually satisfies the factorial condition.
-/

namespace Laguerre
open Real Filter Asymptotics
open scoped Topology

/-- Any exponent at most `log n` gives a parameter in the proved
subexponential range after one threshold independent of the exponent. -/
theorem eventually_polynomial_parameter_log_lt_of_exponent_le :
    ∀ᶠ n : ℕ in atTop, ∀ A s : ℕ, 0 < s → s ≤ n^A →
      (A : ℝ) ≤ Real.log n →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^2) =o[atTop]
      (fun x : ℝ => x^(1/8 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (s := (1/8 : ℝ)) (by norm_num))
  have hslow := (hlittle.bound (by norm_num : (0 : ℝ) < 1/2)).filter_mono hcast
  filter_upwards [hslow, eventually_ge_atTop (2 : ℕ)] with n hslow hn
  intro A s hs hsA hAu
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hu : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsA' : (s : ℝ) ≤ (n : ℝ)^A := by exact_mod_cast hsA
  have hlog := Real.log_le_log hspos hsA'
  rw [Real.log_pow] at hlog
  have hlogbound : Real.log (s : ℝ) ≤ (Real.log n)^2 := by
    have hh := mul_le_mul_of_nonneg_right hAu hu.le
    nlinarith only [hh, hlog]
  change ‖(Real.log (n : ℝ))^2‖ ≤ (1/2)*‖(n : ℝ)^(1/8 : ℝ)‖ at hslow
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hslow
  have hp := Real.rpow_pos_of_pos hn0 (1/8 : ℝ)
  nlinarith only [hlogbound, hslow, hp]

/-- The established fourth-power factorial restriction is one sufficient
condition for the shared exponent comparison. -/
theorem eventually_uniform_polynomial_parameter_log_lt :
    ∀ᶠ n : ℕ in atTop, ∀ A s : ℕ, 0 < s → s ≤ n^A →
      (((6*(A+2).factorial : ℕ) : ℝ)^4 ≤ Real.log n) →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) := by
  filter_upwards [eventually_polynomial_parameter_log_lt_of_exponent_le] with n hcompare
  intro A s hs hsA hfactorial
  have hfac : A ≤ 6*(A+2).factorial := by
    have hh := Nat.self_le_factorial (A+2)
    omega
  have hfacR : (A : ℝ) ≤ (6*(A+2).factorial : ℕ) := by exact_mod_cast hfac
  have hD1 : (1 : ℝ) ≤ (6*(A+2).factorial : ℕ) := by
    exact_mod_cast (show 1 ≤ 6*(A+2).factorial by have := Nat.factorial_pos (A+2); omega)
  have hDpow : ((6*(A+2).factorial : ℕ) : ℝ) ≤
      ((6*(A+2).factorial : ℕ) : ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hD1 (by decide : 1 ≤ 4)
  have hAu : (A : ℝ) ≤ Real.log n := hfacR.trans (hDpow.trans hfactorial)
  exact hcompare A s hs hsA hAu

/-- The stronger linear factorial budget also lies in the unconditional
subexponential range, with one threshold independent of `A` and `s`. -/
theorem eventually_uniform_polynomial_parameter_log_lt_linear :
    ∀ᶠ n : ℕ in atTop, ∀ A s : ℕ, 0 < s → s ≤ n^A →
      96000*((A+2).factorial : ℝ) ≤ Real.log n →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) := by
  filter_upwards [eventually_polynomial_parameter_log_lt_of_exponent_le] with n hcompare
  intro A s hs hsA hfactorial
  have hfac : A ≤ (A+2).factorial := by
    have hh := Nat.self_le_factorial (A+2)
    omega
  have hfacR : (A : ℝ) ≤ ((A+2).factorial : ℝ) := by exact_mod_cast hfac
  have hnonneg : (0 : ℝ) ≤ (A+2).factorial := Nat.cast_nonneg _
  have hAu : (A : ℝ) ≤ Real.log n := by
    nlinarith only [hfacR, hfactorial, hnonneg]
  exact hcompare A s hs hsA hAu

/-- Every fixed exponent eventually meets the uniform factorial
constraint. The admissible exponent therefore grows without bound. -/
theorem eventually_factorial_polynomial_exponent_allowed (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (((6*(A+2).factorial : ℕ) : ℝ)^4 ≤ Real.log n) :=
  (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop _

end Laguerre
