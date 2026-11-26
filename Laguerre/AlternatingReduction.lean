import Laguerre.QuadraticHeight
import Laguerre.CubicPrimitivity
import Laguerre.BlockSubpowerLarge

/-!
# Reduced inputs for the uniform alternating-group argument

The cubic range is proved primitive and therefore uses the primitive
case already required elsewhere. The full subpower block obstruction is
proved in both block-count regimes, using block-product degrees and actual
inertia orbits. This module exposes the five group estimates still needed
by the final comparison.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The remaining group estimates after supplying cubic primitivity,
the full subpower obstruction, and the real quadratic height bound. -/
structure ReducedAlternatingInputs (n s : ℕ) (C : ℝ) : Prop where
  /-- Alternating containment for a primitive root action. -/
  primitive : IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) →
    ContainsAlternating (H n (s:ℚ))
  /-- Exclusion of blocks of size two above the cubic range. -/
  pairs : (n:ℝ)^3/(10*Real.log n) < s →
    ∀ B : RootBlock (H n (s:ℚ)), B.size ≠ 2
  /-- Parameter-height bound for at least three blocks of size at least three. -/
  many_blocks : ∀ B : RootBlock (H n (s:ℚ)), 3 ≤ B.size → 3*B.size ≤ n →
    Real.log s ≤ C*(Real.log n)^9
  /-- The imaginary quadratic block-field estimate. -/
  imaginary_quadratic : ∀ B : RootBlock (H n (s:ℚ)), B.count = 2 →
    Module.finrank ℚ B.blockField = 2 → ¬ B.HasRealEmbedding →
    Real.log s < 1000*(n:ℝ)^4*Real.log n
  /-- Nearby-node exclusion in the final parameter-height window. -/
  nearby_nodes : (Real.log n)^6 ≤ Real.log s → Real.log s ≤ (n:ℝ)^5 →
    ¬ Nonempty (RootBlock (H n (s:ℚ)))

/-- Uniform alternating containment from the reduced group estimates.
All prime-counting, cubic Newton, subpower block, and real
quadratic-field inputs are supplied by proved theorems. -/
theorem alternating_from_reduced_group_estimates (Ngal A : ℕ)
    (inputs : ∀ n s : ℕ, Ngal ≤ n → 0 < s →
      Irreducible (H n (s:ℚ)) → ReducedAlternatingInputs n s A) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s:ℚ)) → ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Ncub, hcub⟩ := exists_cubic_galois_primitive
  obtain ⟨Nblock, hblock⟩ := exists_no_subpower_block
  refine ⟨max (max Ngal (max Ncub Nblock)) (galoisComparisonThreshold A), ?_⟩
  intro n s hn hs hf
  have hcut : max Ngal (max Ncub Nblock) ≤ n := (le_max_left ..).trans hn
  have haux : max Ncub Nblock ≤ n := (le_max_right ..).trans hcut
  have h := inputs n s ((le_max_left ..).trans hcut) hs hf
  apply containsAlternating_of_estimates hs hf
    (alternatingComparisons_of_threshold A ((le_max_right ..).trans hn))
  exact {
    cubic := fun hc hirr => h.primitive
      (hcub n s ((le_max_left ..).trans haux) hs hc hirr)
    primitive := h.primitive
    subpower := fun hlarge hheight =>
      hblock n ((le_max_right ..).trans haux) s hlarge hheight hf
    pairs := h.pairs
    many_blocks := h.many_blocks
    imaginary_quadratic := h.imaginary_quadratic
    nearby_nodes := h.nearby_nodes
    real_quadratic := fun hirr B hc _ hr => real_quadratic_block_height hs hirr B hc hr }

end Laguerre
