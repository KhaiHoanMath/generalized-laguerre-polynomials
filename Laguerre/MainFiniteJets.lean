import Laguerre.MainNondiagonal
import Laguerre.ImaginaryJetInput
import Laguerre.HermiteJetSurjectivity
import Laguerre.PadeTable

/-!
# Uniform arithmetic from the remaining universal and finite inputs

This is the assembly after constructing the nearby logarithmic
coordinates and all analytic data of the imaginary quadratic argument.
The four remaining inputs are stated independently of the target
arithmetic conclusion. Each is an explicit theorem argument, so this
file does not assert an unconditional proof of Theorem 1.1.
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

/-- The strongest current uniform assembly. The entire quantitative and
analytic imaginary-block construction is supplied by the proved reduction
from surjectivity of the concrete finite odd-jet matrix. The four displayed
inputs remain unproved; in particular, this is a conditional theorem. -/
theorem uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity
    (hMat : MatveevRationalEstimate) (hClass : NondiagonalPrimitiveClassification)
    (hSL : SimultaneousRationalLogarithmLowerBound)
    (hRank : HermiteOddJetSurjectivity) :
    ∃ N : ℕ, UniformFrom N := by
  exact uniform_from_matveev_nondiagonal_simultaneous_and_coarse_finite_jets
    hMat hClass hSL (coarseIntegralHermiteJetInterpolation_of_surjectivity hRank)

/-- Corollary 1.4 for both actual normalized Padé polynomials, reduced to
the same four inputs as the strongest current Theorem 1.1 interface. -/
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
