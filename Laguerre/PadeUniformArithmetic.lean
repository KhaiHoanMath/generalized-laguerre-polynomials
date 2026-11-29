import Laguerre.Main
import Laguerre.MainClassification
import Laguerre.MainUniversal
import Laguerre.PadeTable

/-!
# Conditional arithmetic interfaces for the exponential Padé table

The irreducibility conclusion needs only the prime-base Matveev estimate.
The alternating-group conclusion is provided both for the earlier three-field
interface and for the classification and quadratic-block interface. All
polynomial normalizations and transports of actual root actions are supplied
internally. Each theorem exposes its remaining mathematical inputs.
The unconditional effective Padé corollary is in `Laguerre.TheoremOneOne`.
-/

noncomputable section
namespace Laguerre
open Polynomial

/-- Both normalized Padé polynomials are uniformly irreducible in their
own degree under the prime-base Matveev estimate. -/
theorem padeTable_irreducible_of_matveev (hMat : MatveevPrimeEstimate) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N≤a → Irreducible (padeNumerator a b)) ∧
      (∀ a b : ℕ, N≤b → Irreducible (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_irreducible_of_matveev hMat
  refine ⟨N,?_,?_⟩
  · intro a b ha
    apply irreducible_C_mul_of_ne_zero (by positivity)
    simpa only [Nat.cast_add,Nat.cast_one] using hN a (b+1) ha (Nat.succ_pos b)
  · intro a b hb
    apply irreducible_C_mul_of_ne_zero (by positivity)
    apply irreducible_comp_neg_X
    simpa only [Nat.cast_add,Nat.cast_one] using hN b (a+1) hb (Nat.succ_pos a)

/-- Corollary 1.4 from the earlier three-field Theorem 1.1 reduction.
Each assertion is uniform in the other index. -/
theorem padeTable_uniform_of_matveev_and_three_group_estimates
    (hMat : MatveevRationalEstimate) (Ngal : ℕ)
    (gal : ∀ n s : ℕ, Ngal≤n → 0<s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n)<s → ResidualAlternatingInputs n s) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N≤a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N≤b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_matveev_and_three_group_estimates hMat Ngal gal
  exact ⟨N,padeTable_uniform hN⟩

/-- Corollary 1.4 from the two universal inputs and the two remaining
quadratic-block estimates. All normalization and actual root-action
transport is proved. -/
theorem padeTable_uniform_of_matveev_classification_and_quadratic_estimates
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification)
    (Nquad : ℕ)
    (quad : ∀ n s : ℕ, Nquad ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10*Real.log n) < s → ResidualQuadraticInputs n s) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_matveev_classification_and_quadratic_estimates
    hMat hBG Nquad quad
  exact ⟨N,padeTable_uniform hN⟩

/-- Corollary 1.4 from the strongest general assembly: three universal
estimates and the actual imaginary quadratic block height. -/
theorem padeTable_uniform_of_three_universal_estimates_and_imaginary_bound
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification)
    (hW : WeightedNearbyPowerEstimate) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10*Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s < 1000*(n : ℝ)^4*Real.log n) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_three_universal_estimates_and_imaginary_bound
    hMat hBG hW Nimag imag
  exact ⟨N,padeTable_uniform hN⟩

end Laguerre
