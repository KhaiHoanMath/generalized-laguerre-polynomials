import Laguerre.EffectiveImaginaryWindow
import Laguerre.EffectiveNearbyWindow
import Laguerre.ExplicitMultiformCoefficient

/-! Explicit primitivity in every positive integral parameter, conditional
only on one numerical Chebyshev estimate. All scalar and simultaneous
logarithmic inequalities are supplied by checked theorems. -/

namespace Laguerre.EffectiveCutoff
open Real Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

def primitiveCutoffOfWeak (T C E : ℕ) : ℕ :=
  max (imaginaryBlockCutoff T (2^128)) (max (nearbyWitnessCutoff T)
    (max bakerWustholzWindowThreshold (weakNearbyWindowThreshold C E)))

/-- A finite structural cutoff plus a specified weak eight-form estimate
excludes every nontrivial root block, uniformly in the positive parameter. -/
theorem galois_primitive_explicit_of_weak_nat {T C E n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hSL : WeakIntegralEightLogarithmEstimate (C : ℝ) E)
    (hn : primitiveCutoffOfWeak T C E≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ))) :
    IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨hnB,hnW,hnH,hnE⟩ :
      imaginaryBlockCutoff T (2^128)≤n ∧ nearbyWitnessCutoff T≤n ∧
        bakerWustholzWindowThreshold≤n ∧ weakNearbyWindowThreshold C E≤n := by
    simpa only [primitiveCutoffOfWeak,max_le_iff] using hn
  obtain ⟨hn3,hu6,_,hcap⟩ := bakerWustholzWindowThreshold_bounds n hnH
  have hn1 : (1 : ℝ)≤n := by exact_mod_cast (show 1≤n from (by decide : 1≤3).trans hn3)
  have hroot : (1 : ℝ)≤Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hnroot : (n : ℝ)≤(n : ℝ)*Real.sqrt n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α:=ℝ) n)
  by_contra hnot
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  obtain ⟨_,_,hlo,hhi⟩ := imaginary_two_block_obstruction_explicit hθ hnB hs hf B
  have hLlow : (n : ℝ)≤Real.log s := hnroot.trans hlo.le
  have hLupper : Real.log s≤(n : ℝ)^7 := hhi.le.trans hcap
  obtain ⟨W⟩ := nearbyBlockWitness_explicit hθ hnW hs (hu6.trans hLlow) hf B
  exact no_weighted_nearby_of_weak_nat hC hSL hnE hs hLlow hLupper W.weightedPowerData

/-- Executable all-parameter primitivity threshold, using the explicit
rank-33 simultaneous coefficient and its fixed exponent 132. -/
def primitiveCutoff (T : ℕ) : ℕ :=
  primitiveCutoffOfWeak T Multiform.Explicit.weakEightCoefficient 132

/-- Primitivity for every irreducible member past the named natural
threshold. The only analytic hypothesis is the explicitly displayed
theta estimate; every other numerical constant is included in the cutoff. -/
theorem galois_primitive_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : primitiveCutoff T≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ))) :
    IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
  galois_primitive_explicit_of_weak_nat hθ Multiform.Explicit.weakEightCoefficient_pos
    Multiform.Explicit.weak_integral_eight_explicit hn hs hf

end Laguerre.EffectiveCutoff
