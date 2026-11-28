import Laguerre.PrimitiveHeight
import Laguerre.MainProvedJets

/-!
# Uniform arithmetic above the sixth logarithmic power

The elementary two-packet argument bounds exceptional primitive actions.
For nonprimitive actions, the proved two-block reduction and the proved
real and imaginary quadratic block estimates supply a polynomial height
bound. The simultaneous nearby-node theorem excludes both cases.

The result is uniform over every positive integral parameter satisfying
`(log n)^6 ≤ log s`, with no upper restriction on `s` and no finite-group
classification premise. The rational Matveev estimate and the simultaneous
rational logarithm estimate remain explicit inputs. The interval below
this logarithmic boundary is not settled by this module.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Classification-free alternating containment throughout the entire
upper parameter range, including parameters of arbitrarily large height. -/
theorem exists_containsAlternating_of_logarithms_above_sixth
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (Real.log n)^6 ≤ Real.log s → Irreducible (H n (s : ℚ)) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_primitive_containsAlternating_of_logarithms_above_sixth hMat hSL
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  obtain ⟨Nnear, hnear⟩ := exists_containsAlternating_of_simultaneous_logarithms_seventh hSL
  refine ⟨max 1 (max Nt (max Np (max Nc (max Nnear (galoisComparisonThreshold 0))))), ?_⟩
  intro n s hn hs hlo hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n)
  · exact hc n s (by omega) hs hsmall hf
  by_cases hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)
  · exact hp n s (by omega) hs hlo hf hprim
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hprim
  obtain ⟨htwo, _⟩ := ht n s (by omega) hs hf (lt_of_not_ge hsmall) B
  have bounds := alternatingComparisons_of_threshold 0 (n := n) (by omega)
  have hup : Real.log s ≤ (n : ℝ)^7 := by
    by_cases hreal : B.HasRealEmbedding
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (((real_quadratic_block_height hs hf B htwo hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper).le.trans
          (pow_le_pow_right₀ hn1 (by decide : 5 ≤ 7))
    · have hheight := B.imaginary_block_height_sixth hs hf htwo hreal
      have hcomparison : 1000*(n : ℝ)^6*Real.log n ≤ (n : ℝ)^7 := by
        calc
          _ = (1000*(n : ℝ)^4*Real.log n)*(n : ℝ)^2 := by ring
          _ ≤ (n : ℝ)^5*(n : ℝ)^2 :=
            mul_le_mul_of_nonneg_right bounds.imaginary_upper.le (sq_nonneg (n : ℝ))
          _ = _ := by ring
      exact hheight.le.trans hcomparison
  exact hnear n s (by omega) hs hlo hup hf

/-- Both conclusions of Theorem 1.1 hold in the entire upper parameter
range under the two literal logarithmic-form estimates alone. -/
theorem exists_arithmetic_of_logarithms_above_sixth
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (Real.log n)^6 ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Ng, hg⟩ := exists_containsAlternating_of_logarithms_above_sixth hMat hSL
  refine ⟨max Ni Ng, ?_⟩
  intro n s hn hs hlo
  have hf := hi n s (by omega) hs
  exact ⟨hf, hg n s (by omega) hs hlo hf⟩

/-- Any remaining exceptional parameter lies below the sixth
logarithmic power. This is a restriction on the unresolved range,
not an assertion of alternating containment throughout that range. -/
theorem exists_nonalternating_log_bound_of_logarithms
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ¬ContainsAlternating (H n (s : ℚ)) →
      Real.log s < (Real.log n)^6 := by
  obtain ⟨N, hN⟩ := exists_containsAlternating_of_logarithms_above_sixth hMat hSL
  refine ⟨N, ?_⟩
  intro n s hn hs hf hnot
  exact lt_of_not_ge (fun hlog => hnot (hN n s hn hs hlog hf))

end Laguerre
