import Laguerre.MainNonregular
import Laguerre.PrimitiveClassificationNondiagonal

/-!
# Uniform assembly after the diagonal classification reduction

The primitive-group input is restricted further by the proved diagonal
support obstruction, at the four-fifths fixed-point threshold. The
remaining inputs are the rational Matveev estimate, the universal
nondiagonal primitive classification, the simultaneous rational logarithm
lower bound, and the imaginary quadratic block window `log s ≤ n^7`.
Every premise is explicit. The conclusion is an existential uniform
threshold, not an unconditional or numerically effective Theorem 1.1.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A weaker imaginary input suffices after enlarging the proved
nearby-node window: every imaginary quadratic block need only satisfy
`log s ≤ n^7`. This is still an explicit hypothesis, rather than a claimed
construction of the imaginary block estimate. -/
theorem alternating_from_matveev_nondiagonal_simultaneous_and_imaginary_window
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s ≤ (n : ℝ)^7) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_nondiagonal_classification hClass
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
theorem uniform_from_matveev_nondiagonal_simultaneous_and_imaginary_window
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s ≤ (n : ℝ)^7) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng, hg⟩ := alternating_from_matveev_nondiagonal_simultaneous_and_imaginary_window
    hMat hClass hSL Nimag imag
  exact ⟨max Ni Ng, uniformFrom_max Ni Ng hi hg⟩

end Laguerre
