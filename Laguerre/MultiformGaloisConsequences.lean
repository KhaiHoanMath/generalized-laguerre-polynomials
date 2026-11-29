import Laguerre.EffectiveNearbyWindow
import Laguerre.ExplicitMultiformCoefficient
import Laguerre.SquareRootArithmetic

/-!
# Galois consequences of the proved simultaneous logarithm estimate

The unconditional fixed-rank multiform estimate removes the simultaneous
logarithm hypothesis from the alternating-group argument. This file retains
prime-only assembly interfaces; the unconditional arithmetic endpoint,
using the separately proved scalar estimate, is in `TheoremOneOne`.
-/

noncomputable section
namespace Laguerre
open Polynomial UniqueFactorizationMonoid
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Above one absolute degree threshold, every irreducible member with
positive integral parameter has Galois group containing the alternating
group. There is no remaining simultaneous-logarithm hypothesis. -/
theorem exists_containsAlternating_of_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s : ℚ)) →
      ContainsAlternating (H n (s : ℚ)) := by
  exact exists_containsAlternating_of_weak_nat
    Multiform.Explicit.weakEightCoefficient_pos
    Multiform.Explicit.weak_integral_eight_explicit

/-- The complete uniform arithmetic statement follows from the remaining
varying-rank prime estimate. All simultaneous logarithm estimates used in
the Galois argument are supplied by proved theorems. -/
theorem uniform_from_prime (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ, UniformFrom N := by
  exact uniform_from_prime_and_weak_integral hPrime
    (by exact_mod_cast Multiform.Explicit.weakEightCoefficient_pos)
    Multiform.Explicit.weak_integral_eight_explicit

/-- In degrees two and three modulo four, irreducibility already implies
the full symmetric action above one absolute degree threshold. -/
theorem exists_symmetric_of_irreducible :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → (n%4=2 ∨ n%4=3) →
      Irreducible (H n (s : ℚ)) → (Gal.galActionHom (H n (s : ℚ)) ℂ).range=⊤ := by
  obtain ⟨N,hN⟩ := exists_containsAlternating_of_irreducible
  exact ⟨N,fun n s hn hs hmod hi=>galois_image_eq_top_of_mod_four hs hmod (hN n s hn hs hi)⟩

/-- The unconditional upper region now starts at `2*n*log n` in every
degree. The previous larger upper cutoff is unnecessary. -/
theorem exists_arithmetic_of_log_ge_twice_degree :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → 2*(n : ℝ)*Real.log n≤Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := exists_containsAlternating_of_irreducible
  refine ⟨max 2 N,?_⟩
  intro n s hn hs hheight
  have hi : Irreducible (H n (s : ℚ)) := by
    by_contra hred
    exact ((reducible_parameter_cap (by omega) hs hred).2).not_ge hheight
  exact ⟨hi,hN n s (by omega) hs hi⟩

/-- A possible failure of Theorem 1.1 is now necessarily reducible. The
imaginary two-block alternative is excluded unconditionally. -/
theorem exists_arithmetic_counterexample_reducible_window :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s →
      ¬(Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))) →
      ¬Irreducible (H n (s : ℚ)) ∧
        Real.sqrt n*Real.log n/5000<Real.log s ∧ Real.log s<2*(n : ℝ)*Real.log n := by
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_irreducible
  obtain ⟨Nr,hr⟩ := exists_reducible_square_root_window
  refine ⟨max Ng Nr,?_⟩
  intro n s hn hs hbad
  have hi : ¬Irreducible (H n (s : ℚ)) := fun hi=>hbad ⟨hi,hg n s (by omega) hs hi⟩
  exact ⟨hi,hr n s (by omega) hs hi⟩

/-- Both normalized exponential Padé polynomials require only the prime
estimate, with the exact numerator and denominator parameter shifts. -/
theorem padeTable_uniform_from_prime (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ,
      (∀ a b : ℕ,N≤a → Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ,N≤b → Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_prime hPrime
  exact ⟨N,padeTable_uniform hN⟩

/-- The sole prime estimate also gives full symmetric action in the two
negative-discriminant degree classes. -/
theorem uniform_symmetric_from_prime (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → (n%4=2 ∨ n%4=3) →
      Irreducible (H n (s : ℚ)) ∧ (Gal.galActionHom (H n (s : ℚ)) ℂ).range=⊤ := by
  obtain ⟨N,hN⟩ := uniform_from_prime hPrime
  refine ⟨N,?_⟩
  intro n s hn hs hmod
  obtain ⟨hi,hg⟩ := hN n s hn hs
  exact ⟨hi,galois_image_eq_top_of_mod_four hs hmod hg⟩

end Laguerre
