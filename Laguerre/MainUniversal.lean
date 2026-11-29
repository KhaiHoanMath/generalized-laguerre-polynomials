import Laguerre.MainClassification
import Laguerre.NearbyBlockExclusion

/-!
# A conditional route through weighted nearby powers

This assembly takes the rational Matveev estimate, the finite primitive-group
classification, the rank-eight weighted-powers estimate, and an imaginary
quadratic block-height bound as explicit hypotheses. The nearby-node
construction and the other block estimates are supplied internally.

The unconditional effective endpoint is in `Laguerre.TheoremOneOne`, using
the proved scalar and simultaneous bounds and quantitative block estimates.
-/

namespace Laguerre
open Polynomial

/-- A conditional assembly from three universal estimates and an
imaginary quadratic height bound. The nearby-node arithmetic, primitive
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
