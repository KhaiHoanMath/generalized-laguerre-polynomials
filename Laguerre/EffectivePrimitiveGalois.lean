import Laguerre.EffectivePrimitivePolylog
import Laguerre.PrimitiveHeightWitness
import Laguerre.BlockHeight
import Laguerre.Alternating
import Laguerre.BakerWustholzConsequences

/-! An explicit natural degree cutoff for alternating containment in
every irreducible primitive Laguerre action. The fixed-eight logarithm
estimate is applied with its already proved absolute coefficient; the
only remaining analytic premise is the numerical theta certificate. -/

namespace Laguerre.EffectiveCutoff
open Polynomial MulAction Real
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Allocation and degree comparisons for the primitive exceptional
height bound. All constituent constants are natural numbers. -/
def primitiveHeightCutoff (T C : ℕ) : ℕ :=
  max (oneOrTwoPrimeNodeCutoff T) (max (widthPrimeCutoff T)
    (max (galoisComparisonThreshold (blockHeightConstantFor C)) 3))

theorem primitive_nonalternating_height_explicit {T C n s : ℕ}
    (hC : 0<C) (hEight : FixedEightRationalLogarithmEstimate C)
    (hθ : ThetaLogSquareBound T) (hn : primitiveHeightCutoff T C≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    (hnot : ¬ContainsAlternating (H n (s : ℚ))) :
    Real.log (s : ℝ)≤(blockHeightConstantFor C : ℝ)*(Real.log n)^9 := by
  have hnnode : oneOrTwoPrimeNodeCutoff T≤n := (le_max_left _ _).trans hn
  have hrest := (le_max_right _ _).trans hn
  have hnwidth : widthPrimeCutoff T≤n := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hncomp : galoisComparisonThreshold (blockHeightConstantFor C)≤n :=
    (le_max_left _ _).trans hrest'
  have hn3 : 3≤n := (le_max_right _ _).trans hrest'
  have hn10 : 10≤n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hnnode)
  obtain ⟨W⟩ := blockHeightWitness_of_primitive_prime_budget (by omega : 6≤n) hs
    (primitiveHeightPrimes_selection_budget_explicit hθ hnwidth) (by
      intro P hP ℓ hℓ p hp hnp hnode
      by_contra hval
      obtain ⟨hPprime,hlo,hhi⟩ := mem_primitiveHeightPrimes.mp hP
      exact hnot (containsAlternating_of_one_or_two_prime_width_node_explicit hθ hnnode
        hs hf hprim p P ℓ hp hnp hPprime hlo hhi hℓ hnode hval))
  have hn1 : (1 : ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hu : 1≤Real.log (n : ℝ) := by
    calc
      1≤Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
      _≤Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
  have bounds := alternatingComparisons_of_threshold (blockHeightConstantFor C) hncomp
  exact W.parameter_log_bound_of_eight hC hEight hs hu
    (bounds.logarithmic_cap.trans_le (Real.sqrt_le_self_iff.mpr (Or.inr hn1)))

/-- The unrestricted primitive-action cutoff. The last power absorbs
the fixed coefficient in the ninth-power height estimate. -/
def primitiveGaloisCutoff (T C : ℕ) : ℕ :=
  max (primitiveHeightCutoff T C)
    (max (primitivePolylogCutoff T) (3^(blockHeightConstantFor C)))

theorem primitive_containsAlternating_of_eight_explicit {T C n s : ℕ}
    (hC : 0<C) (hEight : FixedEightRationalLogarithmEstimate C)
    (hθ : ThetaLogSquareBound T) (hn : primitiveGaloisCutoff T C≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) :
    ContainsAlternating (H n (s : ℚ)) := by
  have hnheight : primitiveHeightCutoff T C≤n := (le_max_left _ _).trans hn
  have hrest := (le_max_right _ _).trans hn
  have hnpoly : primitivePolylogCutoff T≤n := (le_max_left _ _).trans hrest
  have hnlog : 3^(blockHeightConstantFor C)≤n := (le_max_right _ _).trans hrest
  by_contra hnot
  have hheight := primitive_nonalternating_height_explicit hC hEight hθ hnheight hs hf hprim hnot
  have hK : (blockHeightConstantFor C : ℝ)≤Real.log n := log_ge_of_three_pow hnlog
  have hu : 0≤Real.log (n : ℝ) := (Nat.cast_nonneg (blockHeightConstantFor C)).trans hK
  have hbudget : Real.log (s : ℝ)≤(Real.log n)^10 := by
    calc
      Real.log (s : ℝ)≤(blockHeightConstantFor C : ℝ)*(Real.log n)^9 := hheight
      _≤Real.log n*(Real.log n)^9 := mul_le_mul_of_nonneg_right hK (pow_nonneg hu 9)
      _=(Real.log n)^10 := by ring
  exact hnot (primitive_polylog_containsAlternating_explicit hθ hnpoly hs hbudget hf hprim)

/-- The actual proved fixed-eight coefficient determines a literal
natural cutoff for the primitive-action part of Theorem 1.1. -/
def primitiveAlternatingCutoff (T : ℕ) : ℕ := primitiveGaloisCutoff T (2^128)

theorem primitive_containsAlternating_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : primitiveAlternatingCutoff T≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) :
    ContainsAlternating (H n (s : ℚ)) :=
  primitive_containsAlternating_of_eight_explicit (by positivity)
    fixedEightRationalLogarithmEstimate_proved hθ hn hs hf hprim

end Laguerre.EffectiveCutoff
