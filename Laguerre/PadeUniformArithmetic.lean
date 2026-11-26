import Laguerre.Main
import Laguerre.PadeTable

/-!
# Uniform arithmetic of the actual exponential Padé table

The irreducibility conclusion needs only the prime-base Matveev estimate.
The alternating-group conclusion uses exactly the three residual group
inputs from the strongest current assembly of Theorem 1.1. All polynomial
normalizations and transports of actual root actions are supplied internally.
-/

noncomputable section
namespace Laguerre
open Polynomial

/-- Both normalized Padé polynomials are uniformly irreducible in their
own degree. The only unproved input is the prime-base Matveev estimate. -/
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

/-- Corollary 1.4 from exactly the remaining inputs of the strongest
current Theorem 1.1 reduction. Each assertion is uniform in the other index. -/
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

end Laguerre
