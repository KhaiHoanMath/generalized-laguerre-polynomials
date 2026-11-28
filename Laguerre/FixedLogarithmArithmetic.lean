import Laguerre.FixedLogarithmImaginaryReduction
import Laguerre.ParameterCap

/-!
# Arithmetic ranges from the fixed-eight logarithmic estimate

The elementary parameter cap already proves irreducibility when
`2*n*log n ≤ log s`. Combining it with the fixed-eight Galois reductions
gives complete arithmetic conclusions on two additional parameter ranges,
and on the entire upper range in odd degree. No varying-rank prime estimate
or simultaneous estimate is used. The fixed-eight input is explicit here.
-/

namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The unconditional parameter cap excludes reducibility above its
logarithmic bound. Equality is included because the reducible bound is strict. -/
theorem irreducible_of_log_parameter_ge_cap {n s : ℕ}
    (hn : 2 ≤ n) (hs : 0 < s)
    (hlarge : 2 * (n : ℝ) * Real.log n ≤ Real.log s) :
    Irreducible (H n (s : ℚ)) := by
  by_contra hred
  exact (reducible_parameter_cap hn hs hred).2.not_ge hlarge

/-- Complete arithmetic on the interval between the elementary
irreducibility cap and the fixed-eight primitive window. -/
theorem exists_middle_parameter_arithmetic_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      2 * (n : ℝ) * Real.log n ≤ Real.log s →
      Real.log s ≤ (n : ℝ) * Real.sqrt n →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ng, hg⟩ := exists_containsAlternating_of_log_le_degree_sqrt_of_eight hC hEight
  refine ⟨max 2 Ng, ?_⟩
  intro n s hn hs hlow hhigh
  have hf := irreducible_of_log_parameter_ge_cap (by omega) hs hlow
  exact ⟨hf, hg n s (by omega) hs hf hhigh⟩

/-- Beyond the proved imaginary quadratic cap, every specialization
has both arithmetic properties. This is an unbounded parameter range. -/
theorem exists_high_parameter_arithmetic_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      1000 * (n : ℝ)^6 * Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nb, hb⟩ := exists_imaginary_two_block_obstruction_of_eight hC hEight
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating_of_eight hC hEight
  refine ⟨max 2 (max Nb Ng), ?_⟩
  intro n s hn hs hhigh
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ≤ (n : ℝ)^6 := by
    simpa using pow_le_pow_right₀ hn1 (by decide : 1 ≤ 6)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlow : 2 * (n : ℝ) * Real.log n ≤ Real.log s := by
    calc
      _ ≤ 1000 * (n : ℝ)^6 * Real.log n :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlog
      _ ≤ _ := hhigh
  have hf := irreducible_of_log_parameter_ge_cap hn2 hs hlow
  have hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    by_contra hnot
    obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
    exact (hb n s (by omega) hs hf B).2.2.2.not_ge hhigh
  exact ⟨hf, hg n s (by omega) hs hf hprim⟩

/-- In odd degree the elementary irreducibility cap and the fixed-eight
estimate already give the entire unbounded upper parameter range. -/
theorem exists_odd_high_parameter_arithmetic_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      2 * (n : ℝ) * Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ng, hg⟩ := exists_odd_degree_containsAlternating_of_eight hC hEight
  refine ⟨max 2 Ng, ?_⟩
  intro n s hn hodd hs hhigh
  have hf := irreducible_of_log_parameter_ge_cap (by omega) hs hhigh
  exact ⟨hf, hg n s (by omega) hodd hs hf⟩

end Laguerre
