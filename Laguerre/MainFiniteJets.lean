import Laguerre.MainNondiagonal
import Laguerre.ImaginaryJetInput
import Laguerre.HermiteJetSurjectivity
import Laguerre.PadeTable

/-!
# Uniform arithmetic from universal inputs and explicit finite-jet interfaces

This file preserves the fourth-power and sixth-power interpolation
assemblies and the concrete rank interface. The rank argument appearing
in the last two theorems is now supplied by `HermiteOddJetRank`; the
sixth-power interpolation conclusion is consequently a theorem.
`MainProvedJets` discharges that argument and restricts the remaining
classification input to elements of a simple socle.

The three universal logarithmic and classification inputs remain explicit.
The stronger fourth-power interpolation budget is also kept as a separate
interface. No unconditional proof of Theorem 1.1 is asserted here.
-/

namespace Laguerre
open Polynomial

/-- Theorem 1.1 reduced to the rational logarithm estimate, the remaining
nonregular primitive classification, the simultaneous logarithm theorem,
and bounded finite integral Hermite interpolation. All Laguerre-specific
analytic conditions of the imaginary block argument are discharged. -/
theorem uniform_from_matveev_nonregular_simultaneous_and_finite_jets
    (hMat : MatveevRationalEstimate) (hClass : NonregularPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hJets : BoundedIntegralHermiteJetInterpolation) :
    ∃ N : ℕ, UniformFrom N := by
  apply uniform_from_matveev_nonregular_simultaneous_and_imaginary_bound
    hMat hClass hSL 0
  intro n s _ hs hf _ B hc him
  exact B.imaginary_block_height_of_bounded_hermite_interpolation hJets hs hf hc him

/-- The fourth-power finite-jet assembly also supplies the proved
exclusion of literal diagonal primitive actions. The four displayed
inputs remain mathematical obligations; none is an added axiom. -/
theorem uniform_from_matveev_nondiagonal_simultaneous_and_finite_jets
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hJets : BoundedIntegralHermiteJetInterpolation) :
    ∃ N : ℕ, UniformFrom N := by
  apply uniform_from_matveev_nondiagonal_simultaneous_and_imaginary_window
    hMat hClass hSL (max 1 (galoisComparisonThreshold 0))
  intro n s hn hs hf _ B hc him
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact ((B.imaginary_block_height_of_bounded_hermite_interpolation
    hJets hs hf hc him).trans bounds.imaginary_upper).le.trans
      (pow_le_pow_right₀ hn1 (by decide : 5 ≤ 7))

/-- The same four explicit inputs give the full uniform arithmetic
conclusion for both actual normalized polynomials in Corollary 1.4. -/
theorem padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_finite_jets
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hJets : BoundedIntegralHermiteJetInterpolation) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := uniform_from_matveev_nondiagonal_simultaneous_and_finite_jets
    hMat hClass hSL hJets
  exact ⟨N, padeTable_uniform hN⟩

/-- A coarser sixth-power coefficient-height budget already suffices
for Theorem 1.1. This is the budget available from direct adjugate lifts
of the full odd-jet matrix once its surjectivity is established. -/
theorem uniform_from_matveev_nondiagonal_simultaneous_and_coarse_finite_jets
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hJets : CoarseIntegralHermiteJetInterpolation) :
    ∃ N : ℕ, UniformFrom N := by
  apply uniform_from_matveev_nondiagonal_simultaneous_and_imaginary_window
    hMat hClass hSL (max 1 (galoisComparisonThreshold 0))
  intro n s hn hs hf _ B hc him
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  have hheight := B.imaginary_block_height_of_bounded_hermite_interpolation_exponent
    (by decide : 4 ≤ 6) hJets hs hf hc him
  have hcomparison : 1000*(n : ℝ)^6*Real.log n ≤ (n : ℝ)^7 := by
    calc
      _ = (1000*(n : ℝ)^4*Real.log n)*(n : ℝ)^2 := by ring
      _ ≤ (n : ℝ)^5*(n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right bounds.imaginary_upper.le (sq_nonneg (n : ℝ))
      _ = _ := by ring
  exact hheight.le.trans hcomparison

/-- Both actual Padé polynomials inherit the coarser finite-jet input
with no further normalization or Galois-action hypotheses. -/
theorem padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_coarse_finite_jets
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hJets : CoarseIntegralHermiteJetInterpolation) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := uniform_from_matveev_nondiagonal_simultaneous_and_coarse_finite_jets
    hMat hClass hSL hJets
  exact ⟨N, padeTable_uniform hN⟩

/-- The uniform assembly with an explicit concrete rank argument.
The rank argument is proved by `Laguerre.hermiteOddJetSurjectivity` in
`HermiteOddJetRank`; `MainProvedJets` supplies the resulting three-input
assembly. The logarithmic and classification statements are still
hypotheses, so this theorem is conditional. -/
theorem uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hRank : HermiteOddJetSurjectivity) :
    ∃ N : ℕ, UniformFrom N := by
  exact uniform_from_matveev_nondiagonal_simultaneous_and_coarse_finite_jets
    hMat hClass hSL (coarseIntegralHermiteJetInterpolation_of_surjectivity hRank)

/-- Corollary 1.4 for both actual normalized Padé polynomials with the
explicit rank argument retained for compatibility. `MainProvedJets`
discharges it using the proved concrete rank theorem. -/
theorem padeTable_uniform_of_matveev_nondiagonal_simultaneous_and_jet_surjectivity
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hRank : HermiteOddJetSurjectivity) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity
    hMat hClass hSL hRank
  exact ⟨N, padeTable_uniform hN⟩

end Laguerre
