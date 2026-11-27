import Laguerre.UniformIrreducibility
import Laguerre.PairBlockExclusion
import Laguerre.CubicAlternating
import Laguerre.PadeTable

/-!
# Unconditional arithmetic throughout the small-parameter range

All analytic, prime-distribution, and group-theoretic ingredients used here
have proofs in the imported development. A single absolute degree threshold
gives both irreducibility and alternating containment for every positive
integral parameter `s < n^(5/2)`. The conclusion concerns the actual Galois
action on the complex roots. No logarithmic-form estimate is assumed.

The same threshold transfers to a growing region of the normalized
exponential Padé table. This is a partial range of Theorem 1.1 and
Corollary 1.4; it does not assert uniformity over arbitrary parameters.
-/

namespace Laguerre
open Polynomial Filter

/-- Unconditional irreducibility and alternating containment, uniformly in
every positive integral parameter below `n^(5/2)`. -/
theorem exists_small_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s : ℝ) < (n : ℝ)^(5/2 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := exists_small_parameter_irreducible
  obtain ⟨Ng, hg⟩ := exists_cubic_containsAlternating
  obtain ⟨Nc, hc⟩ := eventually_atTop.mp eventually_cubic_over_log_ge_six_rpow
  refine ⟨max Ni (max Ng Nc), ?_⟩
  intro n s hn hs hsize
  have haux : max Ng Nc ≤ n := (le_max_right ..).trans hn
  have hirr := hi n s ((le_max_left ..).trans hn) hs hsize
  refine ⟨hirr, hg n s ((le_max_left ..).trans haux) hs ?_ hirr⟩
  have hbound := hc n ((le_max_right ..).trans haux)
  have hpow : 0 ≤ (n : ℝ)^(5/2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith

/-- Unconditional arithmetic in the two corresponding growing regions of
the actual normalized exponential Padé table. -/
theorem padeTable_small_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → (b : ℝ)+1 < (a : ℝ)^(5/2 : ℝ) →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → (a : ℝ)+1 < (b : ℝ)^(5/2 : ℝ) →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_small_parameter_arithmetic
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨hi, hg⟩ := hN a (b+1) ha (Nat.succ_pos b) (by exact_mod_cast hb)
    have hi' : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    have hg' : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi',
      containsAlternating_C_mul (by positivity) hg'⟩
  · intro a b hb ha
    obtain ⟨hi, hg⟩ := hN b (a+1) hb (Nat.succ_pos a) (by exact_mod_cast ha)
    have hi' : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    have hg' : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi'),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg')⟩

end Laguerre
