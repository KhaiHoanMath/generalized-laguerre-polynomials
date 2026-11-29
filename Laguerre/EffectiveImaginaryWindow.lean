import Laguerre.EffectiveBlockReduction
import Laguerre.EffectiveCubicGalois
import Laguerre.BakerWustholzConsequences

/-! Explicit structural cutoffs for the remaining imaginary two-block
window. Only the displayed numerical theta estimate remains a hypothesis
in the final specialized endpoint; the fixed-rank logarithmic estimate
is supplied by the proved Baker–Wüstholz theorem. -/

namespace Laguerre.EffectiveCutoff
open Real Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

def sqrtPrimitiveCutoff (T : ℕ) : ℕ :=
  max (cubicArithmeticCutoff T) (max (subpowerBlockCutoff T) (galoisComparisonThreshold 0))

/-- The square-root primitive window at an explicit degree. -/
theorem primitive_of_log_le_sqrt_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : sqrtPrimitiveCutoff T≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ)))
    (hupper : Real.log (s : ℝ)≤Real.sqrt n) :
    IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  have hcubic := cubic_galois_primitive_of_theta hθ (le_max_left _ _) (le_max_right _ _)
    ((le_max_left _ _).trans hn) hs
  have hrest := (le_max_right _ _).trans hn
  have hsub := no_subpower_block_explicit (s:=s) hθ ((le_max_left _ _).trans hrest)
  have bounds := alternatingComparisons_of_threshold 0 ((le_max_right _ _).trans hrest)
  clear hn hrest
  by_cases hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)
  · exact hcubic hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have hns := bounds.cubic_large.trans hlarge
  by_contra hnot
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  have hheight : (n : ℝ)^(101/200 : ℝ)≤Real.log ((s : ℝ)+n)/Real.log n :=
    le_of_not_gt (fun hsp => hsub hlarge hsp hf ⟨B⟩)
  have hsum : (n : ℝ)^(101/200 : ℝ)*Real.log n≤Real.log ((s : ℝ)+n) :=
    (le_div_iff₀ bounds.log_pos).mp hheight
  have hs' : (0 : ℝ)<s := by exact_mod_cast hs
  have hlog2 : Real.log ((s : ℝ)+n)≤Real.log 2+Real.log s := by
    rw [←Real.log_mul (by norm_num) hs'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  linarith [bounds.subpower_lower]

def degreeSqrtPrimitiveCutoff (T C : ℕ) : ℕ :=
  max (sqrtPrimitiveCutoff T) (max (nearbyWitnessCutoff T)
    (max (logPowerThreshold (64000*C) 7 2) (logPowerThreshold 1 6 2)))

/-- The fixed-eight theorem excludes blocks up through `n sqrt n`,
with every former elementary and structural threshold specified. -/
theorem primitive_of_log_le_degree_sqrt_explicit {T C n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : degreeSqrtPrimitiveCutoff T C≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ)))
    (hupper : Real.log (s : ℝ)≤(n : ℝ)*Real.sqrt n) :
    IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  have hp := primitive_of_log_le_sqrt_explicit hθ ((le_max_left _ _).trans hn) hs hf
  have hrest := (le_max_right _ _).trans hn
  have hW := (le_max_left _ _).trans hrest
  have hnum := (le_max_right _ _).trans hrest
  have hslow₀ := constant_log_pow_lt_rpow_of_threshold (64000*C) 7 2 n
    (by decide) ((le_max_left _ _).trans hnum)
  have hsix₀ := constant_log_pow_lt_rpow_of_threshold 1 6 2 n
    (by decide) ((le_max_right _ _).trans hnum)
  have hslow : (64000*(C : ℝ))*(Real.log n)^7<Real.sqrt n := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_eq_rpow] using hslow₀
  have hsix : (Real.log n)^6<Real.sqrt n := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_ofNat,Real.sqrt_eq_rpow] using hsix₀
  have hwidth := (le_max_left _ _).trans hW
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hwidth
  have hu := (theta_error_le_thousandth hθ (hthird.trans (Nat.div_le_self n 3))).1
  have hnodes : (Real.log n)^6≤Real.log s→∀ B : RootBlock (H n (s : ℚ)),
      Nonempty (NearbyBlockWitness n s) := fun hheight B =>
    nearbyBlockWitness_explicit hθ hW hs hheight hf B
  clear hn hrest hW hnum hwidth hthird hslow₀ hsix₀
  by_cases hsmall : Real.log (s : ℝ)≤Real.sqrt n
  · exact hp hsmall
  have hlower : Real.sqrt n<Real.log (s : ℝ) := lt_of_not_ge hsmall
  by_contra hnot
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  obtain ⟨W⟩ := hnodes (hsix.trans hlower).le B
  have hu0 : 0≤Real.log (n : ℝ) := by linarith
  have hpow : (Real.log (n : ℝ))^2≤(Real.log (n : ℝ))^6 :=
    pow_le_pow_right₀ (by linarith) (by decide : 2≤6)
  have h2u : 2*Real.log (n : ℝ)≤Real.log s := by nlinarith
  have hH : (1 : ℝ)≤1000*(Real.log (n : ℝ))^2 := by nlinarith
  have hpair := W.weightedPowerData.pair_parameter_log_inequality_of_eight
    hEight (by omega : 3≤n) hs hH h2u
  have hineq : Real.log s<(64000*(C : ℝ)*(Real.log (n : ℝ))^7)*
      (max 1 (Real.log s/(n : ℝ)))^2 := by
    convert hpair using 1
    ring
  exact quadratic_log_height_window_contradiction
    (by exact_mod_cast (show 0<n by omega)) (by positivity) hslow hlower hupper hineq

def realQuadraticBlockCutoff (T C : ℕ) : ℕ :=
  max (degreeSqrtPrimitiveCutoff T C) (logPowerThreshold 2 1 2)

/-- Real quadratic blocks are impossible past an explicit natural cutoff. -/
theorem no_real_quadratic_block_explicit {T C n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : realQuadraticBlockCutoff T C≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ)))
    (hc : B.count=2) : ¬B.HasRealEmbedding := by
  have hp := primitive_of_log_le_degree_sqrt_explicit hθ hC hEight
    ((le_max_left _ _).trans hn) hs hf
  have hslow₀ := constant_log_pow_lt_rpow_of_threshold 2 1 2 n
    (by decide) ((le_max_right _ _).trans hn)
  have hslow : 2*Real.log (n : ℝ)<Real.sqrt n := by
    simpa only [Nat.cast_ofNat,pow_one,Real.sqrt_eq_rpow] using hslow₀
  clear hn hslow₀
  intro hr
  have hreal := real_quadratic_block_height hs hf B hc hr
  have hcomp := mul_le_mul_of_nonneg_left hslow.le (show (0 : ℝ)≤n by positivity)
  have hupper : Real.log (s : ℝ)≤(n : ℝ)*Real.sqrt n := by nlinarith only [hreal,hcomp]
  have hprim := hp hupper
  rcases hprim.isTrivialBlock_of_isBlock B.isBlock with hsub | hall
  · exact B.not_subsingleton hsub
  · exact B.ne_univ hall

def imaginaryBlockCutoff (T C : ℕ) : ℕ :=
  max (twoBlockCutoff T C) (max (realQuadraticBlockCutoff T C)
    (max (degreeSqrtPrimitiveCutoff T C) (cubicArithmeticCutoff T)))

/-- Exact imaginary two-block window at a numerical structural cutoff. -/
theorem imaginary_two_block_obstruction_explicit_of_eight {T C n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : imaginaryBlockCutoff T C≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ))) :
    B.count=2 ∧ ¬B.HasRealEmbedding ∧
      (n : ℝ)*Real.sqrt n<Real.log s ∧ Real.log s<1000*(n : ℝ)^6*Real.log n := by
  have htwo := two_block_reduction_explicit hθ hC hEight ((le_max_left _ _).trans hn) hs hf
  have hrest := (le_max_right _ _).trans hn
  have hreal := no_real_quadratic_block_explicit hθ hC hEight
    ((le_max_left _ _).trans hrest) hs hf B
  have hrest' := (le_max_right _ _).trans hrest
  have hprimitive := primitive_of_log_le_degree_sqrt_explicit hθ hC hEight
    ((le_max_left _ _).trans hrest') hs hf
  have hcubic := cubic_galois_primitive_of_theta hθ (le_max_left _ _) (le_max_right _ _)
    ((le_max_right _ _).trans hrest') hs
  clear hn hrest hrest'
  have hnot : ¬IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    intro hprim
    rcases hprim.isTrivialBlock_of_isBlock B.isBlock with hsub | hall
    · exact B.not_subsingleton hsub
    · exact B.ne_univ hall
  have hlarge : (n : ℝ)^3/(10*Real.log n)<s := by
    by_contra! hsmall
    exact hnot (hcubic hsmall hf)
  have hcount := (htwo hlarge B).1
  have him := hreal hcount
  refine ⟨hcount,him,?_,?_⟩
  · by_contra! hsmall
    exact hnot (hprimitive hsmall)
  · exact B.imaginary_block_height_of_bounded_hermite_interpolation_exponent
      (by decide : 4≤6) coarseIntegralHermiteJetInterpolation hs hf hcount him

/-- The fixed-eight Baker–Wüstholz instance removes every logarithmic
assumption from the explicit structural endpoint. -/
theorem imaginary_two_block_obstruction_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : imaginaryBlockCutoff T (2^128)≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ))) :
    B.count=2 ∧ ¬B.HasRealEmbedding ∧
      (n : ℝ)*Real.sqrt n<Real.log s ∧ Real.log s<1000*(n : ℝ)^6*Real.log n :=
  imaginary_two_block_obstruction_explicit_of_eight hθ (by positivity)
    fixedEightRationalLogarithmEstimate_proved hn hs hf B

end Laguerre.EffectiveCutoff
