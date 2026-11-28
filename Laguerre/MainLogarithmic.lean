import Laguerre.PolylogParameterArithmetic
import Laguerre.HighParameterAlternating

/-!
# Theorem 1.1 reduced to two logarithmic-form estimates

The lower range `log s≤(log n)^6` is proved by coprime packet-width
counting. The complementary range is proved using the elementary
two-orbit inertia argument, the actual block reductions, and the
proved Hermite jets. No finite-group classification hypothesis remains.

The rational Matveev estimate and the simultaneous rational-logarithm
estimate are still explicit mathematical premises. This file does not
claim an unconditional proof of either estimate or an executable
absolute degree cutoff.
-/

namespace Laguerre
open Polynomial

/-- Both conclusions of Theorem 1.1, uniformly over every positive
integral parameter, from the two literal logarithmic-form inputs alone.
The classification and Hermite-jet assertions are not hypotheses. -/
theorem uniform_from_two_logarithmic_estimates
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nl,hl⟩ := exists_polylog_parameter_arithmetic
  obtain ⟨Nh,hh⟩ := exists_arithmetic_of_logarithms_above_sixth hMat hSL
  refine ⟨max Nl Nh, ?_⟩
  intro n s hn hs
  rcases le_total (Real.log (s : ℝ)) ((Real.log n)^6) with hlow | hhigh
  · exact hl n s (by omega) hs hlow
  · exact hh n s (by omega) hs hhigh

/-- Both normalized exponential Padé polynomials inherit the same
unrestricted two-input result, with their actual root permutation actions. -/
theorem padeTable_uniform_from_two_logarithmic_estimates
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N≤a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N≤b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_two_logarithmic_estimates hMat hSL
  exact ⟨N,padeTable_uniform hN⟩

end Laguerre
