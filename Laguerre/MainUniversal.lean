import Laguerre.MainClassification
import Laguerre.NearbyBlockExclusion

/-!
# The uniform theorem with one remaining family-specific construction

The actual nearby-node construction and its numerical contradiction reduce
the last block exclusion to a universal weighted-powers estimate. Thus the
strongest general assembly now has three universal mathematical inputs and
one family-specific height bound. This is still a conditional theorem.

The universal inputs are rational Matveev, the finite primitive-group
classification, and the rank-eight weighted-powers estimate. The only
family-specific input is the imaginary quadratic block height. Its
conjugation, algebraic-integrality, and Hermite-node constructions are
proved separately; the quantitatively bounded integral jets remain open.
-/

namespace Laguerre
open Polynomial

/-- Theorem 1.1 reduced to three universal estimates and the remaining
imaginary quadratic construction. The nearby-node arithmetic, primitive
exceptional-action exclusions, and all other block cases are proved. -/
theorem uniform_from_three_universal_estimates_and_imaginary_bound
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification)
    (hW : WeightedNearbyPowerEstimate) (Nimag : ℕ)
    (imag : ∀ n s : ℕ, Nimag ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10*Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → ¬ B.HasRealEmbedding →
        Real.log s < 1000*(n : ℝ)^4*Real.log n) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nnear,hnear⟩ := exists_no_rootBlock_of_weighted_powers hW
  apply uniform_from_matveev_classification_and_quadratic_estimates
    hMat hBG (max Nimag Nnear)
  intro n s hn hs hf hlarge
  refine ⟨?_,?_⟩
  · intro B htwo _ hreal
    exact imag n s ((le_max_left ..).trans hn) hs hf hlarge B htwo hreal
  · intro hlo hhi B _
    exact hnear n s ((le_max_right ..).trans hn) hs hlo hhi hf B

end Laguerre
