import Laguerre.HermiteOddJetRank
import Laguerre.MainFiniteJets
import Laguerre.PrimitiveClassificationAlmostSimple

/-!
# Uniform arithmetic after the finite Hermite jet rank is proved

The finite odd-jet surjectivity and the complete imaginary quadratic
height construction are theorems. The remaining inputs in this assembly
are the rational Matveev estimate, the simultaneous rational logarithm
bound, and the restricted primitive classification for prime-order
elements lying in a nonabelian simple socle.

The conclusion has an existential degree threshold. This file does not
assert that the three remaining universal inputs have been proved or
that the threshold has been made numerically effective.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Every actual imaginary quadratic block satisfies the sixth-power
height estimate. No analytic interpolation or rank assertion is an input. -/
theorem RootBlock.imaginary_block_height_sixth {n s : ℕ}
    (hs : 0<s) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) (hc : B.count=2) (him : ¬B.HasRealEmbedding) :
    Real.log s<1000*(n:ℝ)^6*Real.log n :=
  B.imaginary_block_height_of_bounded_hermite_interpolation_exponent (by decide : 4≤6)
    coarseIntegralHermiteJetInterpolation hs hf hc him

/-- The actual alternating-containment conclusion after the imaginary
block estimate has been constructed without an interpolation premise. -/
theorem alternating_from_matveev_inner_socle_and_simultaneous
    (hMat : MatveevRationalEstimate) (hClass : InnerSoclePrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n→0<s→
      Irreducible (H n (s:ℚ))→ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Nt,ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np,hp⟩ := exists_primitive_containsAlternating_of_inner_socle_classification hClass
  obtain ⟨Nc,hc⟩ := exists_cubic_containsAlternating
  obtain ⟨Nnear,hnear⟩ := exists_no_rootBlock_of_simultaneous_logarithms_seventh hSL
  refine ⟨max 1 (max Nt (max Np (max Nc (max Nnear (galoisComparisonThreshold 0))))),?_⟩
  intro n s hn hs hf
  by_cases hsmall : (s:ℝ)≤(n:ℝ)^3/(10*Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have bounds := alternatingComparisons_of_threshold 0 (n:=n) (by omega)
  by_contra hnot
  have hnotprim : ¬IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) :=
    fun hprim=>hnot (hp n s (by omega) hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnotprim
  obtain ⟨htwo,hlow⟩ := ht n s (by omega) hs hf hlarge B
  have hup : Real.log s≤(n:ℝ)^7 := by
    by_cases hreal : B.HasRealEmbedding
    · have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      exact (((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper).le.trans
          (pow_le_pow_right₀ hn1 (by decide : 5≤7))
    · have hheight := B.imaginary_block_height_sixth hs hf htwo hreal
      have hcomparison : 1000*(n:ℝ)^6*Real.log n≤(n:ℝ)^7 := by
        calc
          _ = (1000*(n:ℝ)^4*Real.log n)*(n:ℝ)^2 := by ring
          _ ≤ (n:ℝ)^5*(n:ℝ)^2 :=
            mul_le_mul_of_nonneg_right bounds.imaginary_upper.le (sq_nonneg (n:ℝ))
          _ = _ := by ring
      exact hheight.le.trans hcomparison
  exact hnear n s (by omega) hs (bounds.nearby_lower.trans hlow).le hup hf B

/-- The strongest current uniform Theorem 1.1 interface has three
explicit universal inputs. The finite Hermite interpolation assertion
has been proved and is no longer a hypothesis. -/
theorem uniform_from_matveev_inner_socle_and_simultaneous
    (hMat : MatveevRationalEstimate) (hClass : InnerSoclePrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃N : ℕ,UniformFrom N := by
  obtain ⟨Ni,hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng,hg⟩ := alternating_from_matveev_inner_socle_and_simultaneous hMat hClass hSL
  exact ⟨max Ni Ng,uniformFrom_max Ni Ng hi hg⟩

/-- Both actual Padé polynomials inherit the same three-input uniform
arithmetic conclusion, with their previously proved normalization. -/
theorem padeTable_uniform_from_matveev_inner_socle_and_simultaneous
    (hMat : MatveevRationalEstimate) (hClass : InnerSoclePrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃N : ℕ,
      (∀a b : ℕ,N≤a→Irreducible (padeNumerator a b)∧
        ContainsAlternating (padeNumerator a b))∧
      (∀a b : ℕ,N≤b→Irreducible (padeDenominator a b)∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := uniform_from_matveev_inner_socle_and_simultaneous hMat hClass hSL
  exact ⟨N,padeTable_uniform hN⟩

/-- Odd degrees need only the rational logarithm estimate and the
restricted inner-socle classification; the two-block case is impossible. -/
theorem odd_degree_uniform_from_matveev_and_inner_socle
    (hMat : MatveevRationalEstimate) (hClass : InnerSoclePrimitiveClassification) :
    ∃N : ℕ,∀n s : ℕ,N≤n→Odd n→0<s→
      Irreducible (H n (s:ℚ))∧ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Ni,hi⟩ := odd_degree_irreducible_primitive_of_matveev hMat
  obtain ⟨Ng,hg⟩ := exists_primitive_containsAlternating_of_inner_socle_classification hClass
  refine ⟨max Ni Ng,?_⟩
  intro n s hn hodd hs
  obtain ⟨hirr,hprim⟩ := hi n s (by omega) hodd hs
  exact ⟨hirr,hg n s (by omega) hs hirr hprim⟩

end Laguerre
