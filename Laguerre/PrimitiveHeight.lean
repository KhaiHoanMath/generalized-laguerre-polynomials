import Laguerre.PrimitiveHeightWitness
import Laguerre.BlockHeight
import Laguerre.Alternating
import Laguerre.NearbyAlternating

/-!
# A classification-free height cap for exceptional primitive actions

The elementary one-or-two-packet theorem supplies the complete paired-node
arithmetic witness. Applying the existing rational Matveev calculation
then bounds `log s` by `blockHeightConstant * (log n)^9` whenever the
actual primitive root action does not contain the alternating group.

Together with the proved simultaneous-logarithm window, this gives
alternating containment for every `log s ≥ (log n)^6` in the primitive
case. Only the two explicitly stated logarithmic-form estimates remain
as premises of that conclusion.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Filter
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The primitive exceptional parameter has a uniform logarithmic
height cap, using the rational Matveev estimate alone. No classification
of finite primitive groups is an input. -/
theorem exists_primitive_nonalternating_height_of_matveev
    (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ¬ContainsAlternating (H n (s : ℚ)) →
      Real.log s ≤ (blockHeightConstant : ℝ)*(Real.log n)^9 := by
  obtain ⟨Nw, hw⟩ := eventually_atTop.mp eventually_exists_primitiveHeightWitness
  refine ⟨max Nw (max (galoisComparisonThreshold blockHeightConstant) 3), ?_⟩
  intro n s hn hs hf hprim hnot
  obtain ⟨W⟩ := hw n (by omega) s hs hf hprim hnot
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : 1 ≤ Real.log (n : ℝ) := by
    calc
      1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
  have bounds := alternatingComparisons_of_threshold blockHeightConstant (n := n) (by omega)
  exact W.parameter_log_bound hMat hs hu
    (bounds.logarithmic_cap.trans_le (Real.sqrt_le_self_iff.mpr (Or.inr hn1)))

/-- There is no upper restriction on the parameter in the primitive
high-logarithm conclusion: failure of alternating containment itself
places the parameter in the already excluded finite-height window. -/
theorem exists_primitive_containsAlternating_of_logarithms_above_sixth
    (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (Real.log n)^6 ≤ Real.log s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Nh, hh⟩ := exists_primitive_nonalternating_height_of_matveev hMat
  obtain ⟨Na, ha⟩ := exists_containsAlternating_of_simultaneous_logarithms_seventh hSL
  refine ⟨max (max Nh Na) (max (galoisComparisonThreshold blockHeightConstant) 1), ?_⟩
  intro n s hn hs hlo hf hprim
  by_contra hnot
  have hcap := hh n s (by omega) hs hf hprim hnot
  have bounds := alternatingComparisons_of_threshold blockHeightConstant (n := n) (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hhi : Real.log s ≤ (n : ℝ)^7 := by
    calc
      _ ≤ (blockHeightConstant : ℝ)*(Real.log n)^9 := hcap
      _ ≤ Real.sqrt n := bounds.logarithmic_cap.le
      _ ≤ (n : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hn1)
      _ ≤ (n : ℝ)^7 := by simpa only [pow_one] using pow_le_pow_right₀ hn1 (by decide : 1 ≤ 7)
  exact hnot (ha n s (by omega) hs hlo hhi hf)

end Laguerre
