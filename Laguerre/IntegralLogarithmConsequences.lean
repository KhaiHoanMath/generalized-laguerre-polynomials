import Laguerre.BakerWustholzConsequences
import Laguerre.NearbyIntegralLogarithms
import Laguerre.PositiveDiscriminant

/-!
# Uniform arithmetic from the remaining integral-matrix input

The proved Baker–Wüstholz theorem supplies every fixed-eight single-form
estimate. The two hypotheses below are the remaining varying-rank prime
estimate and the eight-form estimate with integer coefficients at ranks
nine through thirty-three. The common-denominator construction transfers
the latter to the actual nearby-node forms.

These are conditional endpoints: neither remaining logarithmic estimate
is asserted by this module.
-/

noncomputable section
namespace Laguerre
open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The unrestricted arithmetic conclusion needs only the prime estimate
and the simultaneous estimate for integral coefficient matrices. Any real
coefficient is enlarged internally to a nonnegative one. -/
theorem uniform_from_prime_and_integral
    (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_prime_eight_and_weighted_powers hPrime (by norm_num)
    fixedEightRationalLogarithmEstimate_proved
    (weightedNearbyPowerEstimate_of_integral (le_max_left 0 K)
      (hSL.mono (le_max_right 0 K)))

/-- Both normalized Padé polynomials inherit the same two remaining
inputs, with their existing numerator and denominator parameter shifts. -/
theorem padeTable_uniform_from_prime_and_integral
    (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := uniform_from_prime_and_integral hPrime hSL
  exact ⟨N, padeTable_uniform hN⟩

/-- In the negative-discriminant degree classes, the same two inputs
give the full symmetric action for every positive integral parameter. -/
theorem uniform_symmetric_from_prime_and_integral
    (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨N, hN⟩ := uniform_from_prime_and_integral hPrime hSL
  refine ⟨N, ?_⟩
  intro n s hn hs hmod
  obtain ⟨hi, ha⟩ := hN n s hn hs
  exact ⟨hi, galois_image_eq_top_of_mod_four hs hmod ha⟩

/-- In degree three modulo four, only the varying-rank prime estimate
remains: the proved odd-degree argument supplies alternating containment. -/
theorem uniform_symmetric_three_mod_four_from_prime
    (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → n % 4 = 3 →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨N, hN⟩ := odd_degree_uniform_from_prime hPrime
  refine ⟨N, ?_⟩
  intro n s hn hs hmod
  have ho : Odd n := ⟨n/2, by omega⟩
  obtain ⟨hi, ha⟩ := hN n s hn ho hs
  exact ⟨hi, galois_image_eq_top_of_mod_four hs (Or.inr hmod) ha⟩

/-- Unconditional full symmetric action throughout the fourth-root
parameter region in the two negative-discriminant degree classes. -/
theorem exists_quarter_parameter_symmetric :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n % 4 = 2 ∨ n % 4 = 3) →
      Real.log (s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ)*Real.log n/16 →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨N, hN⟩ := exists_quarter_parameter_arithmetic
  refine ⟨N, ?_⟩
  intro n s hn hs hmod hheight
  obtain ⟨hi, ha⟩ := hN n s hn hs hheight
  exact ⟨hi, galois_image_eq_top_of_mod_four hs hmod ha⟩

end Laguerre
