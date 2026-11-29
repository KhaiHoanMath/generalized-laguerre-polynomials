import Laguerre.BakerWustholzConsequences
import Laguerre.NearbyIntegralLogarithms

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

end Laguerre
