import Laguerre.SlabScalarEstimate

/-! An explicit natural coefficient for the varying-rank prime logarithm bound. -/

namespace Laguerre.Slab
open Finset

/-- A computable natural majorant of the scalar descent constant. -/
def scalarNaturalCoefficient : ℕ := 2^65 * 50000^4

theorem scalarNaturalCoefficient_ge_two : 2 ≤ scalarNaturalCoefficient := by
  norm_num [scalarNaturalCoefficient]

theorem scalarEstimateConstant_le_nat :
    scalarEstimateConstant ≤ (scalarNaturalCoefficient : ℝ) := by
  rw [scalarEstimateConstant_closed_form]
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbase : 1000 * (1 + 49 * Real.log 2) ≤ (50000 : ℝ) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1000 * (1 + 49 * Real.log 2)) hbase 4
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2^65)
  simpa only [scalarNaturalCoefficient, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hm

/-- The actual scalar estimate with an executable natural coefficient. -/
theorem exponential_prime_logarithm_estimate_nat :
    Laguerre.ExponentialPrimeLogarithmEstimate (scalarNaturalCoefficient : ℝ) 4 := by
  intro P b B hP hB hb hnonzero
  have hraw := exponential_prime_logarithm_estimate_proved P b B hP hB hb hnonzero
  have hC0 : (0 : ℝ) ≤ scalarEstimateConstant := by linarith [scalarEstimateConstant_ge_two]
  have hpow := pow_le_pow_left₀ hC0 scalarEstimateConstant_le_nat P.card
  have hprod : (0 : ℝ) ≤ ∏ p ∈ P, Real.log p := by
    apply Finset.prod_nonneg
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  have hpower0 : (0 : ℝ) ≤ (1 + Real.log B + ∑ p ∈ P, Real.log p)^4 := by positivity
  have hbudget := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow hprod) hpower0
  exact lt_of_le_of_lt (neg_le_neg hbudget) hraw


end Laguerre.Slab
