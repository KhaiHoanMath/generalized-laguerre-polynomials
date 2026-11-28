import Laguerre.FixedLogarithmGalois
import Laguerre.MainProvedJets
import Laguerre.NearbyAlternating
import Laguerre.SquareSimultaneousLogarithms

/-!
# Uniform arithmetic from separated prime and fixed-rank inputs

Uniform irreducibility needs the varying-rank prime estimate. The group
height estimates use only a fixed-eight rational estimate, with an arbitrary
positive absolute coefficient. The final imaginary quadratic obstruction
uses the weighted nearby-power estimate, derived from a bounded-rank
simultaneous estimate below. This file keeps these obligations
separate without weakening any parameter quantifier.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Classification-free alternating containment throughout the entire
upper parameter range, including parameters of arbitrarily large height. -/
theorem exists_containsAlternating_above_sixth_of_eight_and_weighted_powers
    {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hW : WeightedNearbyPowerEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (Real.log n)^6 ≤ Real.log s → Irreducible (H n (s : ℚ)) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_eight hC hEight
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_eight hC hEight
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  obtain ⟨Nnear, hnear⟩ := exists_containsAlternating_of_weighted_powers_seventh hW
  refine ⟨max 1 (max Nt (max Np (max Nc (max Nnear (galoisComparisonThreshold 0))))), ?_⟩
  intro n s hn hs hlo hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  by_cases hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)
  · exact hp n s (by omega) hs hf hprim
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hprim
  obtain ⟨htwo, _⟩ := ht n s (by omega) hs hf (lt_of_not_ge hsmall) B
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  have hup : Real.log s ≤ (n : ℝ)^7 := by
    by_cases hreal : B.HasRealEmbedding
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper).le.trans
          (pow_le_pow_right₀ hn1 (by decide : 5 ≤ 7))
    · have hheight := B.imaginary_block_height_sixth hs hf htwo hreal
      have hcomparison : 1000*(n : ℝ)^6*Real.log n ≤ (n : ℝ)^7 := by
        calc
          _ = (1000*(n : ℝ)^4*Real.log n)*(n : ℝ)^2 := by ring
          _ ≤ (n : ℝ)^5*(n : ℝ)^2 :=
            mul_le_mul_of_nonneg_right bounds.imaginary_upper.le (sq_nonneg (n : ℝ))
          _ = _ := by ring
      exact hheight.le.trans hcomparison
  exact hnear n s (by omega) hs hlo hup hf

/-- Alternating containment for every irreducible positive integral
specialization, from a fixed-eight estimate and the weighted nearby-power estimate. -/
theorem exists_containsAlternating_of_eight_and_weighted_powers
    {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C)
    (hW : WeightedNearbyPowerEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nl, hl⟩ := exists_polylog_parameter_arithmetic
  obtain ⟨Nh, hh⟩ := exists_containsAlternating_above_sixth_of_eight_and_weighted_powers
    hC hEight hW
  refine ⟨max Nl Nh, ?_⟩
  intro n s hn hs hf
  rcases le_total (Real.log (s : ℝ)) ((Real.log n)^6) with hlow | hhigh
  · exact (hl n s (by omega) hs hlow).2
  · exact hh n s (by omega) hs hhigh hf

/-- The unrestricted arithmetic statement with its three different
logarithmic obligations separated. The fixed-eight input is weaker than
the full rational Matveev interface. -/
theorem uniform_from_prime_eight_and_weighted_powers
    (hPrime : MatveevPrimeEstimate) {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hW : WeightedNearbyPowerEstimate) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hPrime
  obtain ⟨Na, ha⟩ := exists_containsAlternating_of_eight_and_weighted_powers hC hEight hW
  refine ⟨max Ni Na, ?_⟩
  intro n s hn hs
  have hf := hi n s (by omega) hs
  exact ⟨hf, ha n s (by omega) hs hf⟩

/-- In odd degree the simultaneous estimate is unnecessary; the two
separate single-form inputs supply the complete arithmetic statement. -/
theorem odd_degree_uniform_from_prime_and_eight
    (hPrime : MatveevPrimeEstimate) {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hPrime
  obtain ⟨Na, ha⟩ := exists_odd_degree_containsAlternating_of_eight hC hEight
  refine ⟨max Ni Na, ?_⟩
  intro n s hn hodd hs
  have hf := hi n s (by omega) hs
  exact ⟨hf, ha n s (by omega) hodd hs hf⟩

/-- The universal simultaneous estimate is one sufficient source for the
weighted-power input. -/
theorem uniform_from_prime_eight_and_simultaneous
    (hPrime : MatveevPrimeEstimate) {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_prime_eight_and_weighted_powers hPrime hC hEight
    (weightedNearbyPowerEstimate_of_simultaneous_logarithms hSL)

/-- Only ranks nine through thirty-three, eight forms, and positive
integer bases remain in the simultaneous input. The rank-eight case
is supplied by the elementary determinant argument. -/
theorem uniform_from_prime_eight_and_nonsquare
    (hPrime : MatveevPrimeEstimate) {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) {K : ℝ}
    (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    ∃ N : ℕ, UniformFrom N := by
  have hK : 0 < max 100 K := lt_of_lt_of_le (by norm_num) (le_max_left 100 K)
  exact uniform_from_prime_eight_and_weighted_powers hPrime hC hEight
    (weightedNearbyPowerEstimate_of_bounded_rank_eight hK (boundedRankEight_of_nonsquare hSL))

end Laguerre
