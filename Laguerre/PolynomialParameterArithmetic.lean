import Laguerre.PolynomialParameterPrimitivity
import Laguerre.PrimitiveDoubleTransitiveLaguerre

/-!
# Unconditional arithmetic in every fixed polynomial parameter range

For each fixed natural exponent `A`, all positive integral specializations
with `s ≤ n^A` are irreducible and have Galois image containing the
alternating group once the degree is sufficiently large. The threshold
may depend on `A`. This is an unconditional expanding family of parameter
ranges, not the arbitrary-parameter statement of Theorem 1.1.

The proof combines the cubic prime-cycle theorem with coprime-slope
inertia packets above that range, and the elementary double-transitive
small-support theorem. No logarithmic-form or finite-group classification
statement is an input.
-/

namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- For every fixed exponent, Theorem 1.1's two arithmetic conclusions
hold unconditionally throughout the corresponding polynomial range. -/
theorem exists_polynomial_parameter_arithmetic (A : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := exists_polynomial_parameter_irreducible_primitive A
  obtain ⟨Nt, ht⟩ := exists_polynomial_parameter_two_pretransitive A
  obtain ⟨Ng, hg⟩ := exists_two_pretransitive_containsAlternating
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  refine ⟨max Ni (max Nt (max Ng Nc)), ?_⟩
  intro n s hn hs hparam
  have hirr := (hi n s (by omega) hs hparam).1
  refine ⟨hirr, ?_⟩
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n)
  · exact hc n s (by omega) hs hsmall hirr
  have htwo := (ht n s (by omega) hs hparam (lt_of_not_ge hsmall)).2
  exact hg n s (by omega) hs hirr htwo

/-- An explicit quartic instance of the fixed-polynomial family. -/
theorem exists_quartic_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → s ≤ n^4 →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_polynomial_parameter_arithmetic 4

/-- Both actual normalized Padé polynomials satisfy the unconditional
arithmetic conclusion in every fixed polynomial parameter region. -/
theorem padeTable_polynomial_parameter_arithmetic (A : ℕ) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → b+1 ≤ a^A →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → a+1 ≤ b^A →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_polynomial_parameter_arithmetic A
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨hirr, halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hb
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb ha
    obtain ⟨hirr, halt⟩ := hN b (a+1) hb (Nat.succ_pos a) ha
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

end Laguerre
