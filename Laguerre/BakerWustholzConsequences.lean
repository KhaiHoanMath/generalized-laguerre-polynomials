import BakerWustholz.RationalEight
import Laguerre.FixedLogarithmArithmetic
import Laguerre.FixedLogarithmQuadraticWindow
import Laguerre.FixedLogarithmUniform
import Laguerre.QuarterRootParameterArithmetic

/-!
# Unconditional consequences of the checked Baker–Wüstholz proof

The vendored theorem proves the fixed-eight logarithmic estimate with the
explicit absolute coefficient `2^128`. The Galois conclusions below no longer
take a logarithmic-form estimate as a hypothesis. Their irreducibility
hypotheses are displayed where still needed.

The final unrestricted arithmetic implication still has two mathematical
inputs: the varying-rank prime estimate and the nonsquare eight-form estimate.
Neither is asserted by Baker–Wüstholz or by this module.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The fixed-eight estimate is an actual theorem, with all varying
bases, coefficients, and height bounds quantified before application. -/
theorem fixedEightRationalLogarithmEstimate_proved :
    FixedEightRationalLogarithmEstimate (2^128) := by
  intro ι _ a b c A B ht ha hb hA hB hc hne
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    LaguerreBWRational.rational_eight_logarithm_lower_bound
      ht a b c A B ha hb hA hB hc hne

/-- The explicit near-quadratic logarithmic cutoff supplied by the
seven-base argument and the proved coefficient `2^128`. -/
def bakerWustholzLogCutoff (n : ℕ) : ℝ :=
  (n : ℝ)^2 / (128000 * (2 : ℝ)^128 * (Real.log (n : ℝ))^7)

/-- Primitivity throughout the near-quadratic logarithmic window. -/
theorem exists_primitive_of_log_le_bakerWustholzCutoff :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log s ≤ bakerWustholzLogCutoff n →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  simpa only [bakerWustholzLogCutoff, Nat.cast_pow, Nat.cast_ofNat] using
    exists_primitive_of_log_le_quadratic_window_of_eight (by norm_num)
      fixedEightRationalLogarithmEstimate_proved

/-- Alternating containment throughout the same near-quadratic window. -/
theorem exists_containsAlternating_of_log_le_bakerWustholzCutoff :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log s ≤ bakerWustholzLogCutoff n →
      ContainsAlternating (H n (s : ℚ)) := by
  simpa only [bakerWustholzLogCutoff, Nat.cast_pow, Nat.cast_ofNat] using
    exists_containsAlternating_of_log_le_quadratic_window_of_eight (by norm_num)
      fixedEightRationalLogarithmEstimate_proved

/-- Primitive irreducible specializations contain the alternating group
after one absolute degree threshold, uniformly in the positive parameter. -/
theorem exists_primitive_containsAlternating :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) :=
  exists_primitive_containsAlternating_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- Every irreducible odd-degree member contains the alternating group
eventually, with no logarithmic estimate supplied by the caller. -/
theorem exists_odd_degree_containsAlternating :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) :=
  exists_odd_degree_containsAlternating_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- The extended primitive window, with its logarithmic input proved. -/
theorem exists_containsAlternating_of_log_le_degree_sqrt :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log s ≤ (n : ℝ) * Real.sqrt n →
      ContainsAlternating (H n (s : ℚ)) :=
  exists_containsAlternating_of_log_le_degree_sqrt_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- Every surviving actual block is imaginary quadratic and lies strictly
between the near-quadratic primitive cutoff and the Hermite-jet cap. -/
theorem exists_imaginary_two_block_obstruction :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ∀ _hf : Irreducible (H n (s : ℚ)), ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 ∧ ¬B.HasRealEmbedding ∧
          bakerWustholzLogCutoff n < Real.log s ∧
          Real.log s < 1000 * (n : ℝ)^6 * Real.log n := by
  obtain ⟨Nb, hb⟩ := exists_imaginary_two_block_obstruction_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_bakerWustholzCutoff
  refine ⟨max Nb Np, ?_⟩
  intro n s hn hs hf B
  obtain ⟨htwo, him, -, hupper⟩ := hb n s (by omega) hs hf B
  refine ⟨htwo, him, ?_, hupper⟩
  by_contra! hsmall
  have hprim := hp n s (by omega) hs hf hsmall
  rcases hprim.isTrivialBlock_of_isBlock B.isBlock with hsub | hall
  · exact B.not_subsingleton hsub
  · exact B.ne_univ hall

/-- Both arithmetic conclusions between the elementary irreducibility cap
and the near-quadratic logarithmic cutoff. -/
theorem exists_near_quadratic_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      2 * (n : ℝ) * Real.log n ≤ Real.log s →
      Real.log s ≤ bakerWustholzLogCutoff n →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ng, hg⟩ := exists_containsAlternating_of_log_le_bakerWustholzCutoff
  refine ⟨max 2 Ng, ?_⟩
  intro n s hn hs hlow hhigh
  have hf := irreducible_of_log_parameter_ge_cap (by omega) hs hlow
  exact ⟨hf, hg n s (by omega) hs hf hhigh⟩

/-- Both arithmetic conclusions on the middle parameter interval. -/
theorem exists_middle_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      2 * (n : ℝ) * Real.log n ≤ Real.log s →
      Real.log s ≤ (n : ℝ) * Real.sqrt n →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_middle_parameter_arithmetic_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- Both arithmetic conclusions throughout an unbounded parameter range. -/
theorem exists_high_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      1000 * (n : ℝ)^6 * Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_high_parameter_arithmetic_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- The entire upper parameter range in odd degree. -/
theorem exists_odd_high_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      2 * (n : ℝ) * Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_odd_high_parameter_arithmetic_of_eight (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- Every possible counterexample to the unrestricted arithmetic theorem
lies in one of two explicit windows. In the second alternative the polynomial
is irreducible and has an actual imaginary quadratic block system. -/
theorem exists_arithmetic_counterexample_windows :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ¬(Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))) →
      (((n : ℝ)^(1/(4 : ℝ)) * Real.log n / 16 < Real.log s ∧
          Real.log s < 2 * (n : ℝ) * Real.log n) ∧
        ¬Irreducible (H n (s : ℚ))) ∨
      (Irreducible (H n (s : ℚ)) ∧
        ∃ B : RootBlock (H n (s : ℚ)), B.count = 2 ∧ ¬B.HasRealEmbedding ∧
          bakerWustholzLogCutoff n < Real.log s ∧
          Real.log s < 1000 * (n : ℝ)^6 * Real.log n) := by
  obtain ⟨Nq, hq⟩ := exists_quarter_parameter_arithmetic
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating
  obtain ⟨Nb, hb⟩ := exists_imaginary_two_block_obstruction
  refine ⟨max 2 (max Nq (max Ng Nb)), ?_⟩
  intro n s hn hs hbad
  by_cases hf : Irreducible (H n (s : ℚ))
  · right
    have hnot : ¬IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
      intro hprim
      exact hbad ⟨hf, hg n s (by omega) hs hf hprim⟩
    obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
    exact ⟨hf, B, hb n s (by omega) hs hf B⟩
  · left
    refine ⟨⟨?_, (reducible_parameter_cap (by omega) hs hf).2⟩, hf⟩
    by_contra! hsmall
    exact hbad (hq n s (by omega) hs hsmall)

/-- The unrestricted theorem with only the two genuinely remaining
logarithmic obligations: arbitrary prime rank and nonsquare simultaneous rank. -/
theorem uniform_from_prime_and_nonsquare
    (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_prime_eight_and_nonsquare hPrime (by norm_num)
    fixedEightRationalLogarithmEstimate_proved hSL

/-- In odd degree, only the varying-rank prime estimate remains. -/
theorem odd_degree_uniform_from_prime
    (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  odd_degree_uniform_from_prime_and_eight hPrime (by norm_num)
    fixedEightRationalLogarithmEstimate_proved

/-- The actual normalized Padé polynomials inherit the narrowed inputs. -/
theorem padeTable_uniform_from_prime_and_nonsquare
    (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := uniform_from_prime_and_nonsquare hPrime hSL
  exact ⟨N, padeTable_uniform hN⟩

/-- Both actual normalized Padé polynomials have both arithmetic conclusions
between the elementary irreducibility bound and the near-quadratic cutoff,
with the parameter shifts dictated by their definitions. -/
theorem padeTable_near_quadratic_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a →
        2 * (a : ℝ) * Real.log a ≤ Real.log ((b+1 : ℕ) : ℝ) →
        Real.log ((b+1 : ℕ) : ℝ) ≤ bakerWustholzLogCutoff a →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b →
        2 * (b : ℝ) * Real.log b ≤ Real.log ((a+1 : ℕ) : ℝ) →
        Real.log ((a+1 : ℕ) : ℝ) ≤ bakerWustholzLogCutoff b →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_near_quadratic_parameter_arithmetic
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hlow hhigh
    obtain ⟨hirr, halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hlow hhigh
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb hlow hhigh
    obtain ⟨hirr, halt⟩ := hN b (a+1) hb (Nat.succ_pos a) hlow hhigh
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

/-- Both actual normalized Padé polynomials have both arithmetic conclusions
throughout the unbounded upper parameter range, after the defining shifts. -/
theorem padeTable_high_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a →
        1000 * (a : ℝ)^6 * Real.log a ≤ Real.log ((b+1 : ℕ) : ℝ) →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b →
        1000 * (b : ℝ)^6 * Real.log b ≤ Real.log ((a+1 : ℕ) : ℝ) →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_high_parameter_arithmetic
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hhigh
    obtain ⟨hirr, halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hhigh
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb hhigh
    obtain ⟨hirr, halt⟩ := hN b (a+1) hb (Nat.succ_pos a) hhigh
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

end Laguerre
