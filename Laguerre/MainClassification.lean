import Laguerre.Main
import Laguerre.PrimitiveClassificationReduction
import Laguerre.TwoBlockReduction

/-!
# A conditional assembly through primitive-group classification

The proper subset and Cartesian action models have been excluded by proved
arithmetic. The primitive conclusion therefore needs only the precisely
stated universal Burness--Guralnick classification. The two family estimates
in this interface concern actual two-block systems.

The theorem in this file is conditional: Matveev, the universal
finite-group classification, imaginary quadratic interpolation, and the
two-block nearby-node estimate are explicit arguments. In odd degree the
two-block cases cannot occur, leaving just the two universal inputs.
The unconditional effective endpoint is in `Laguerre.TheoremOneOne`.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The two family-specific inputs used after all other block and
primitive arithmetic. The nearby-node statement is needed only for an
actual partition into exactly two blocks. -/
structure ResidualQuadraticInputs (n s : ℕ) : Prop where
  imaginary_quadratic : ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 →
    Module.finrank ℚ B.blockField = 2 → ¬ B.HasRealEmbedding →
    Real.log s < 1000*(n : ℝ)^4*Real.log n
  nearby_two_blocks : (Real.log n)^6 ≤ Real.log s → Real.log s ≤ (n : ℝ)^5 →
    ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → False

/-- Alternating containment from the two universal estimates and the two
quadratic-block estimates. All actual primitive-action and
other block estimates are supplied by proofs in the repository. -/
theorem alternating_from_matveev_classification_and_quadratic_estimates
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification)
    (Nquad : ℕ)
    (quad : ∀ n s : ℕ, Nquad ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10*Real.log n) < s → ResidualQuadraticInputs n s) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_classification hBG
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  refine ⟨max Nquad (max Nt (max Np (max Nc (galoisComparisonThreshold 0)))), ?_⟩
  intro n s hn hs hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10*Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have hinput := quad n s (by omega) hs hf hlarge
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  by_contra hnot
  have hnotprim : ¬ IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    fun hprim => hnot (hp n s (by omega) hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnotprim
  obtain ⟨htwo, hlow⟩ := ht n s (by omega) hs hf hlarge B
  have hquad : Module.finrank ℚ B.blockField = 2 :=
    (B.finrank_blockField hf.separable).trans htwo
  have hup : Real.log s < (n : ℝ)^5 := by
    by_cases hreal : B.HasRealEmbedding
    · exact ((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper
    · exact (hinput.imaginary_quadratic B htwo hquad hreal).trans bounds.imaginary_upper
  exact hinput.nearby_two_blocks (bounds.nearby_lower.trans hlow).le hup.le B htwo

/-- The classification and quadratic-block reduction of Theorem 1.1.
All four mathematical inputs are visible in the type and none is an axiom.
`Laguerre.MainUniversal` further reduces the nearby-block input to a
universal weighted-powers estimate. -/
theorem uniform_from_matveev_classification_and_quadratic_estimates
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification)
    (Nquad : ℕ)
    (quad : ∀ n s : ℕ, Nquad ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10*Real.log n) < s → ResidualQuadraticInputs n s) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng, hg⟩ := alternating_from_matveev_classification_and_quadratic_estimates
    hMat hBG Nquad quad
  exact ⟨max Ni Ng, uniformFrom_max Ni Ng hi hg⟩

/-- In odd degree the full arithmetic conclusion needs only the two
universal mathematical inputs. Imaginary quadratic interpolation and the
simultaneous nearby-node estimate are unnecessary in this parity. -/
theorem odd_degree_uniform_of_matveev_and_classification
    (hMat : MatveevRationalEstimate) (hBG : BurnessGuralnickClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := odd_degree_irreducible_primitive_of_matveev hMat
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating_of_classification hBG
  refine ⟨max Ni Ng, ?_⟩
  intro n s hn hodd hs
  obtain ⟨hirr, hprim⟩ := hi n s ((le_max_left ..).trans hn) hodd hs
  exact ⟨hirr, hg n s ((le_max_right ..).trans hn) hs hirr hprim⟩

end Laguerre
