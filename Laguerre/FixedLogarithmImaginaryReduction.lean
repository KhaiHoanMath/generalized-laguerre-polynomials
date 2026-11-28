import Laguerre.FixedLogarithmRealBlocks
import Laguerre.HermiteOddJetRank

/-!
# The remaining imaginary quadratic obstruction

The fixed-eight logarithmic estimate leaves only actual imaginary
quadratic blocks in the displayed parameter window. The logarithmic
estimate remains an explicit hypothesis; the reduction and the
imaginary height cap are proved.
-/

namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- After the fixed-eight logarithmic estimate, any nontrivial block is
imaginary quadratic, and its parameter lies strictly above `n sqrt n`
and below the proved sixth-power imaginary height cap. -/
theorem exists_imaginary_two_block_obstruction_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ∀ _hf : Irreducible (H n (s : ℚ)), ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 ∧ ¬B.HasRealEmbedding ∧
          (n : ℝ) * Real.sqrt n < Real.log s ∧
          Real.log s < 1000 * (n : ℝ)^6 * Real.log n := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_eight hC hEight
  obtain ⟨Nr, hr⟩ := exists_no_real_quadratic_block_of_eight hC hEight
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_degree_sqrt_of_eight hC hEight
  obtain ⟨Nc, hc⟩ := exists_cubic_galois_primitive
  refine ⟨max Nt (max Nr (max Np Nc)), ?_⟩
  intro n s hn hs hf B
  have hnot : ¬IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    intro hprim
    rcases hprim.isTrivialBlock_of_isBlock B.isBlock with hsub | hall
    · exact B.not_subsingleton hsub
    · exact B.ne_univ hall
  have hlarge : (n : ℝ)^3 / (10 * Real.log n) < s := by
    by_contra! hsmall
    exact hnot (hc n s (by omega) hs hsmall hf)
  have htwo := (ht n s (by omega) hs hf hlarge B).1
  have him := hr n s (by omega) hs hf B htwo
  refine ⟨htwo, him, ?_, ?_⟩
  · by_contra! hsmall
    exact hnot (hp n s (by omega) hs hf hsmall)
  · exact B.imaginary_block_height_of_bounded_hermite_interpolation_exponent (by decide : 4 ≤ 6)
      coarseIntegralHermiteJetInterpolation hs hf htwo him


end Laguerre
