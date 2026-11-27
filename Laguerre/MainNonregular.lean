import Laguerre.MainClassification
import Laguerre.PrimitiveClassificationNonregular
import Laguerre.NearbyLoxtonReduction

/-!
# The uniform theorem after the nonregular and simultaneous-form reductions

This assembly uses the proved regular-normal exclusion and the complete
extraction of the nearby logarithmic forms. Its explicit inputs are:

* the rational Matveev estimate;
* the remaining universal primitive classification for actions without
  a regular normal subgroup, at the fixed two-thirds threshold;
* the rational simultaneous logarithmic lower bound;
* the imaginary quadratic block height estimate.

The conclusion gives an existential uniform degree threshold. The three
universal statements and the imaginary height construction remain
hypotheses; this file does not assert unconditional Theorem 1.1 or an
explicit effective numerical threshold.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Alternating containment after all nearby-node arithmetic and the
regular-normal classification cases have been proved. -/
theorem alternating_from_matveev_nonregular_simultaneous_and_imaginary_bound
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s < 1000 * (n : ℝ)^4 * Real.log n) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_nonregular_classification hClass
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  obtain ⟨Nnear, hnear⟩ := exists_no_rootBlock_of_simultaneous_logarithms hSL
  refine ⟨max Nimag (max Nt (max Np (max Nc (max Nnear (galoisComparisonThreshold 0))))), ?_⟩
  intro n s hn hs hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  by_contra hnot
  have hnotprim : ¬ IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    fun hprim => hnot (hp n s (by omega) hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnotprim
  obtain ⟨htwo, hlow⟩ := ht n s (by omega) hs hf hlarge B
  have hup : Real.log s < (n : ℝ)^5 := by
    by_cases hreal : B.HasRealEmbedding
    · exact ((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper
    · exact (imag n s (by omega) hs hf hlarge B htwo hreal).trans bounds.imaginary_upper
  exact hnear n s (by omega) hs (bounds.nearby_lower.trans hlow).le hup.le hf B

/-- The strongest uniform assembly using the remaining nonregular
classification, literal simultaneous logarithmic lower bound, Matveev,
and the imaginary quadratic height construction. All assumptions are
explicit and the degree threshold is existential. -/
theorem uniform_from_matveev_nonregular_simultaneous_and_imaginary_bound
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s < 1000 * (n : ℝ)^4 * Real.log n) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng, hg⟩ := alternating_from_matveev_nonregular_simultaneous_and_imaginary_bound
    hMat hClass hSL Nimag imag
  exact ⟨max Ni Ng, uniformFrom_max Ni Ng hi hg⟩

/-- A weaker imaginary input suffices after enlarging the proved
nearby-node window: every imaginary quadratic block need only satisfy
`log s ≤ n^7`. This is still an explicit hypothesis, rather than a claimed
construction of the imaginary block estimate. -/
theorem alternating_from_matveev_nonregular_simultaneous_and_imaginary_window
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s ≤ (n : ℝ)^7) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_nonregular_classification hClass
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  obtain ⟨Nnear, hnear⟩ := exists_no_rootBlock_of_simultaneous_logarithms_seventh hSL
  refine ⟨max 1 (max Nimag (max Nt (max Np (max Nc
    (max Nnear (galoisComparisonThreshold 0)))))), ?_⟩
  intro n s hn hs hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  by_contra hnot
  have hnotprim : ¬ IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    fun hprim => hnot (hp n s (by omega) hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnotprim
  obtain ⟨htwo, hlow⟩ := ht n s (by omega) hs hf hlarge B
  have hup : Real.log s ≤ (n : ℝ)^7 := by
    by_cases hreal : B.HasRealEmbedding
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper).le.trans
          (pow_le_pow_right₀ hn1 (by decide : 5 ≤ 7))
    · exact imag n s (by omega) hs hf hlarge B htwo hreal
  exact hnear n s (by omega) hs (bounds.nearby_lower.trans hlow).le hup hf B

/-- The uniform theorem with only the seventh-power imaginary height
window. All three universal inputs and the imaginary estimate remain
explicit; the conclusion supplies an existential degree threshold. -/
theorem uniform_from_matveev_nonregular_simultaneous_and_imaginary_window
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s ≤ (n : ℝ)^7) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng, hg⟩ := alternating_from_matveev_nonregular_simultaneous_and_imaginary_window
    hMat hClass hSL Nimag imag
  exact ⟨max Ni Ng, uniformFrom_max Ni Ng hi hg⟩

/-- In odd degree, the regular-normal reduction leaves just the rational
Matveev input and the nonregular primitive classification. -/
theorem odd_degree_uniform_of_matveev_and_nonregular_classification
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := odd_degree_irreducible_primitive_of_matveev hMat
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating_of_nonregular_classification hClass
  refine ⟨max Ni Ng, ?_⟩
  intro n s hn hodd hs
  obtain ⟨hirr, hprim⟩ := hi n s ((le_max_left ..).trans hn) hodd hs
  exact ⟨hirr, hg n s ((le_max_right ..).trans hn) hs hirr hprim⟩

end Laguerre
