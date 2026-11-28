import Laguerre.PrimitiveHeight
import Laguerre.SmallPowerParameterArithmetic
import Laguerre.TwoBlockReduction

/-!
# Primitive and odd-degree arithmetic from rational Matveev alone

Failure of alternating containment in a primitive action forces the
parameter height below an absolute multiple of `(log n)^9`. The proved
unconditional arithmetic range `log s ≤ n^ε`, for one fixed `ε > 0`,
eventually contains that entire exceptional range.

This proves the manuscript's primitive conclusion using only the literal
rational Matveev input. In odd degree, the proved two-block reduction
then gives both arithmetic conclusions without a simultaneous logarithm
input. No finite-group classification statement is used.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Filter Real Asymptotics
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniform alternating containment for primitive Laguerre actions,
with the rational Matveev estimate as the sole external input. -/
theorem exists_primitive_containsAlternating_of_matveev
    (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨ε, hε, Na, ha⟩ := exists_small_power_parameter_arithmetic
  obtain ⟨Nh, hh⟩ := exists_primitive_nonalternating_height_of_matveev hMat
  let K : ℝ := blockHeightConstant
  have hK : 0 < K := by norm_num [K, blockHeightConstant]
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow : ∀ᶠ n : ℕ in atTop, K*(Real.log n)^9 ≤ (n : ℝ)^ε := by
    have h := hcast.eventually
      ((isLittleO_log_rpow_rpow_atTop (9 : ℝ) hε).bound (by positivity : 0 < 1/K))
    filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hln : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hln 9),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] at hn
    calc
      K*(Real.log n)^9 ≤ K*((1/K)*(n : ℝ)^ε) :=
        mul_le_mul_of_nonneg_left hn hK.le
      _ = (n : ℝ)^ε := by field_simp
  obtain ⟨Nc, hc⟩ := eventually_atTop.mp hslow
  refine ⟨max Na (max Nh Nc), ?_⟩
  intro n s hn hs hf hprim
  by_contra hnot
  have hheight := hh n s (by omega) hs hf hprim hnot
  have hbound : Real.log s ≤ (n : ℝ)^ε := hheight.trans (hc n (by omega))
  exact hnot (ha n s (by omega) hs hbound).2

/-- Odd degrees satisfy both uniform arithmetic conclusions with the
rational Matveev estimate alone. Neither primitive classification nor
the simultaneous logarithm estimate is a premise. -/
theorem odd_degree_uniform_from_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := odd_degree_irreducible_primitive_of_matveev hMat
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating_of_matveev hMat
  refine ⟨max Ni Ng, ?_⟩
  intro n s hn hodd hs
  obtain ⟨hf, hprim⟩ := hi n s (by omega) hodd hs
  exact ⟨hf, hg n s (by omega) hs hf hprim⟩

/-- The normalized Padé numerator in odd numerator degree and the
normalized denominator in odd denominator degree inherit this one-input
uniform result for every nonnegative opposite table parameter. -/
theorem padeTable_odd_degree_uniform_from_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Odd a →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Odd b →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := odd_degree_uniform_from_matveev hMat
  refine ⟨N, ?_, ?_⟩
  · intro a b hn hodd
    obtain ⟨hi, hg⟩ := hN a (b+1) hn hodd (Nat.succ_pos b)
    have hi' : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    have hg' : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi',
      containsAlternating_C_mul (by positivity) hg'⟩
  · intro a b hn hodd
    obtain ⟨hi, hg⟩ := hN b (a+1) hn hodd (Nat.succ_pos a)
    have hi' : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    have hg' : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi'),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg')⟩

end Laguerre
