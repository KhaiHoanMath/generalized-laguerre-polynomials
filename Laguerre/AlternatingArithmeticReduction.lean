import Laguerre.AlternatingReduction
import Laguerre.BlockHeight
import Laguerre.PairBlockExclusion

/-!
# Three remaining group inputs after the block arithmetic

The many-block estimate is now a consequence of the universal rational
Matveev estimate.  Its constant is absolute and its threshold is independent
of the parameter.  Consequently it is no longer supplied as a separate
family-specific hypothesis in this interface. Blocks of size two are
excluded by the proved cubic-progression obstruction.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The three group estimates still required after the many-block bound,
pair-block exclusion, cubic range, subpower obstruction, and real
quadratic estimate have been proved. -/
structure ResidualAlternatingInputs (n s : ℕ) : Prop where
  primitive : IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) →
    ContainsAlternating (H n (s:ℚ))
  imaginary_quadratic : ∀ B : RootBlock (H n (s:ℚ)), B.count = 2 →
    Module.finrank ℚ B.blockField = 2 → ¬ B.HasRealEmbedding →
    Real.log s < 1000*(n:ℝ)^4*Real.log n
  nearby_nodes : (Real.log n)^6 ≤ Real.log s → Real.log s ≤ (n:ℝ)^5 →
    ¬ Nonempty (RootBlock (H n (s:ℚ)))

/-- The rational logarithmic-form estimate supplies both the absolute
height coefficient and its common degree threshold. -/
theorem alternating_from_matveev_and_three_group_estimates
    (hMat : MatveevRationalEstimate) (Ngal : ℕ)
    (inputs : ∀ n s : ℕ, Ngal≤n → 0<s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n)<s → ResidualAlternatingInputs n s) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Irreducible (H n (s:ℚ)) → ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Nheight,hheight⟩ := exists_many_blocks_height_of_matveev hMat
  obtain ⟨Npair,hpair⟩ := exists_no_pair_block
  apply alternating_from_reduced_group_estimates
    (max Ngal (max Nheight Npair)) blockHeightConstant
  intro n s hn hs hf hlarge
  have h := inputs n s ((le_max_left ..).trans hn) hs hf hlarge
  have haux : max Nheight Npair≤n := (le_max_right ..).trans hn
  exact {
    primitive := h.primitive
    pairs := fun _ => hpair n s ((le_max_right ..).trans haux) hs hlarge hf
    many_blocks := hheight n s ((le_max_left ..).trans haux) hs hf
    imaginary_quadratic := h.imaginary_quadratic
    nearby_nodes := h.nearby_nodes }

end Laguerre
