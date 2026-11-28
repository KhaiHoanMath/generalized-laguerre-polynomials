import Laguerre.SubexponentialWidthArithmetic
import Laguerre.PrimeSemiprimeWidths

/-!
# Unconditional arithmetic in the full proved subexponential range

Irreducibility and alternating containment now share the uniform range
`log s < n^(1/8)`. The prime and semiprime width union supplies a surplus
over the exact prime-counting deletion budget, and the proved width
criterion constructs actual doubly transitive Galois actions.
No logarithmic-form estimate or finite-group classification hypothesis
is supplied to either endpoint below.
-/

namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The two arithmetic conclusions of Theorem 1.1 hold unconditionally
throughout the entire previously proved subexponential irreducibility
range, with one threshold independent of the positive parameter. -/
theorem exists_subexponential_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_subexponential_parameter_arithmetic_of_width_surplus
    exists_prime_semiprime_widths_density

/-- Both normalized exponential Padé polynomials satisfy the same
unconditional subexponential parameter bound after their actual shifts. -/
theorem padeTable_subexponential_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N≤a → Real.log ((b+1 : ℕ) : ℝ)<(a : ℝ)^(1/8 : ℝ) →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N≤b → Real.log ((a+1 : ℕ) : ℝ)<(b : ℝ)^(1/8 : ℝ) →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := exists_subexponential_parameter_arithmetic
  refine ⟨N,?_,?_⟩
  · intro a b ha hb
    obtain ⟨hirr,halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hb
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb ha
    obtain ⟨hirr,halt⟩ := hN b (a+1) hb (Nat.succ_pos a) ha
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

end Laguerre
