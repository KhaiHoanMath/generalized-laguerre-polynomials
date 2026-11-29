import Laguerre.EffectivePolynomialOddNodes
import Laguerre.EffectivePrimeCounting
import Laguerre.EffectiveSemiprimeWidths
import Laguerre.PolynomialParameterComparison
import Laguerre.ParameterHeightExponent
import Laguerre.CoprimeWidthCriterion
import Laguerre.CoprimeWidthDensity
import Laguerre.PolylogWidthMass

/-! Explicit alternating containment for primitive actions in fixed
polynomial and logarithmic parameter ranges. Every cutoff is a natural
arithmetic expression; the sole analytic premise is the displayed theta
error certificate. -/

namespace Laguerre.EffectiveCutoff
open Polynomial MulAction Real
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The fixed-polynomial cutoff when irreducibility and primitivity
are already supplied by the application. -/
def primitivePolynomialCutoff (T A : ℕ) : ℕ :=
  max 2 (max (polynomialOddNodeCutoff (A+2) 2) (twoTransitiveAlternatingCutoff T))

theorem primitive_polynomial_containsAlternating_explicit {T A n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : primitivePolynomialCutoff T A≤n)
    (hs : 0<s) (hsA : s≤n^A) (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) :
    ContainsAlternating (H n (s : ℚ)) := by
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hrest := (le_max_right _ _).trans hn
  have hnode : polynomialOddNodeCutoff (A+2) 2≤n := (le_max_left _ _).trans hrest
  have htwo : twoTransitiveAlternatingCutoff T≤n := (le_max_right _ _).trans hrest
  by_cases hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)
  · exact cubic_containsAlternating_explicit hθ ((le_max_right _ _).trans htwo) hs hsmall hf
  have hsum : s+n≤n^(A+2) := add_degree_le_polynomial_bound hn2 hsA
  obtain ⟨p,j,hp,hnp,hj,hdiv,hwidth,_,hsize,_,_,hcop⟩ :=
    polynomial_odd_node_explicit (by omega : 0<A+2) (by decide : 0<2)
      hnode hs (lt_of_not_ge hsmall) hsum
  apply two_pretransitive_containsAlternating_explicit hθ htwo hs hf
  exact two_pretransitive_of_coprime_node hf hprim hp hnp hs hj hdiv hcop
    (by omega) (by omega)

/-- An elementary upper bound for the temporary common valuation
exponent in the tenth logarithmic power range. -/
theorem heightExponent_le_log_pow_ten {n s : ℕ}
    (hn : 2≤n) (hu : 2≤Real.log (n : ℝ)) (hns : n≤s)
    (hs : Real.log (s : ℝ)≤(Real.log n)^10) :
    (heightExponent n s : ℝ)≤(Real.log n)^10 := by
  have hlog : 0<Real.log (n : ℝ) := by linarith
  have hquot : Real.log (s : ℝ)/Real.log n≤(Real.log n)^9 := by
    apply (div_le_iff₀ hlog).mpr
    nlinarith [show (Real.log (n : ℝ))^9*Real.log n=(Real.log n)^10 by ring]
  have hpow : 2*(Real.log n)^9≤(Real.log n)^10 := by
    have hh := mul_le_mul_of_nonneg_right hu (pow_nonneg hlog.le 9)
    nlinarith [show (Real.log (n : ℝ))^9*Real.log n=(Real.log n)^10 by ring]
  have hpow9 : 2≤(Real.log (n : ℝ))^9 := by
    have hh := pow_le_pow_right₀ (by linarith : 1≤Real.log (n : ℝ)) (by decide : 1≤9)
    exact hu.trans (by simpa only [pow_one] using hh)
  have he := heightExponent_le_log_parameter_add_two hn hns
  linarith

/-- A natural cutoff for primitive actions in the tenth logarithmic
power range. No real-valued threshold is used in its definition. -/
def primitivePolylogCutoff (T : ℕ) : ℕ :=
  max (3^1000) (max (primitivePolynomialCutoff T 100000000)
    (max (primeCountingCutoff T) (semiprimeWidthCutoff T 1000 10)))

theorem primitive_polylog_containsAlternating_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hN : primitivePolylogCutoff T≤n)
    (hs : 0<s) (hsbound : Real.log (s : ℝ)≤(Real.log n)^10)
    (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) :
    ContainsAlternating (H n (s : ℚ)) := by
  have hnlog : 3^1000≤n := (le_max_left _ _).trans hN
  have hrest := (le_max_right _ _).trans hN
  have hnpol : primitivePolynomialCutoff T 100000000≤n := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hnπ : primeCountingCutoff T≤n := (le_max_left _ _).trans hrest'
  have hnsemi : semiprimeWidthCutoff T 1000 10≤n := (le_max_right _ _).trans hrest'
  have hn8 : 8≤n := (by norm_num : 8≤(3 : ℕ)^2).trans
    ((pow_le_pow_right' (by decide : 1≤(3 : ℕ)) (by decide : 2≤1000)).trans hnlog)
  have hn2 : 2≤n := by omega
  have hn0 : 0<n := by omega
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn0
  have hu : (1000 : ℝ)≤Real.log n := by
    exact_mod_cast log_ge_of_three_pow hnlog
  have hulog : 0<Real.log (n : ℝ) := by linarith
  have hπ : (n.primeCounting : ℝ)≤2*(n : ℝ)/Real.log n := by
    have hh := primeCounting_le_one_hundred_one_percent hθ hnπ
    apply hh.trans
    apply div_le_div_of_nonneg_right _ hulog.le
    exact mul_le_mul_of_nonneg_right (by norm_num : (101/100 : ℝ)≤2) hnR.le
  by_cases hsn : s≤n
  · have hp : n≤n^100000000 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn0 (by decide : 1≤100000000)
    exact primitive_polynomial_containsAlternating_explicit hθ hnpol hs (hsn.trans hp) hf hprim
  have hns : n≤s := by omega
  let E := heightExponent n s
  by_cases hsmall : E≤100000000
  · have hpower : n^E≤n^100000000 := pow_le_pow_right₀ (by omega : 1≤n) hsmall
    have hsE : s≤n^E := heightExponent_parameter_le_power hn2 hs
    exact primitive_polynomial_containsAlternating_explicit hθ hnpol hs (hsE.trans hpower) hf hprim
  have hE : (100000000 : ℝ)≤E := by exact_mod_cast (show 100000000≤E by omega)
  have hE1 : 1≤E := by omega
  have hheight : Real.log ((s : ℝ)+n)/Real.log n≤(E : ℝ) := heightExponent_log_bound n s
  have hparameter : ((E : ℝ)-2)*Real.log n≤Real.log s := heightExponent_mul_log_le hn2 hns
  have htwo : twoTransitiveAlternatingCutoff T≤n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hnpol)
  apply two_pretransitive_containsAlternating_explicit hθ htwo hs hf
  by_cases hmoderate : (E : ℝ)≤Real.log n/100
  · obtain ⟨W,hW,hcop,hcard⟩ := exists_many_coprime_widths_of_log_bound hn8 hE1 hmoderate
    apply two_pretransitive_of_many_coprime_widths (by omega) hs hf hprim W
      (fun w hw => ⟨(hW w hw).1,by have := (hW w hw).2; omega⟩) hheight hcop
    exact primorial_coprime_width_mass hulog hnR hE hmoderate hπ hcard hparameter
  · obtain ⟨W,hW,hcard,hcop⟩ := many_semiprime_coprime_widths_explicit hθ hnsemi
    have hEbound : (E : ℝ)≤(Real.log n)^10 :=
      heightExponent_le_log_pow_ten hn2 (by linarith) hns hsbound
    apply two_pretransitive_of_many_coprime_widths (by omega) hs hf hprim W
      hW hheight (hcop E hEbound)
    exact semiprime_coprime_width_mass hu hnR (lt_of_not_ge hmoderate) hπ hcard hparameter

end Laguerre.EffectiveCutoff
