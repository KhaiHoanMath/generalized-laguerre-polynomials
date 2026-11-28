import Laguerre.PolylogParameterComparison
import Laguerre.ParameterHeightExponent
import Laguerre.PolynomialParameterArithmetic
import Laguerre.CoprimeWidthCriterion
import Laguerre.CoprimeWidthDensity
import Laguerre.SemiprimeWidthCounting
import Laguerre.PolylogWidthMass
import Laguerre.BlockHeightPrimes

/-!
# Unconditional arithmetic throughout a sixth-power logarithmic range

One degree threshold works for every positive integral parameter with
`log s ≤ (log n)^6`. The proof partitions the common integral valuation
bound into three ranges. A fixed polynomial theorem handles bounded
exponents, primorial coprime widths handle the intermediate range, and
semiprime widths handle the remaining logarithmic range. Actual inertia
and an elementary double-transitivity support bound then give
alternating containment without a finite-group classification input.
-/

namespace Laguerre
open Polynomial MulAction Filter Real
open scoped Topology
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Irreducibility and actual alternating containment, uniformly in all
positive integral parameters whose logarithm is at most `(log n)^6`. -/
theorem exists_polylog_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s : ℝ)≤(Real.log n)^6 →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni,hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Np,hp⟩ := exists_polynomial_parameter_arithmetic 100000000
  obtain ⟨Na,ha⟩ := exists_two_pretransitive_containsAlternating
  have hloglim := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      Real.log (s : ℝ)≤(Real.log n)^6 →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
    filter_upwards [eventually_ge_atTop Ni,eventually_ge_atTop Np,eventually_ge_atTop Na,
      eventually_ge_atTop (8 : ℕ),hloglim.eventually_ge_atTop 1000,
      eventually_log_nat_pow_lt_rpow 6 (by norm_num : (0 : ℝ)<1/8),
      eventually_primeCounting_le_one_add (ε:=1) (by norm_num),
      eventually_many_semiprime_coprime_widths 1000 (by norm_num) 6,
      eventually_heightExponent_le_log_pow_six] with n hni hnp hna hn hu hslow hπ hsemi hexp
    intro s hs hsbound
    have hn0 : 0<n := by omega
    have hn2 : 2≤n := by omega
    have hnR : (0 : ℝ)<n := by exact_mod_cast hn0
    have hu' : 1000≤Real.log (n : ℝ) := hu
    have hulog : 0<Real.log (n : ℝ) := by linarith
    have hπ' : (n.primeCounting : ℝ)≤2*(n : ℝ)/Real.log n := by
      norm_num at hπ ⊢
      exact hπ
    have hnpow : n≤n^100000000 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn0 (by decide : 1≤100000000)
    by_cases hsn : s≤n
    · exact hp n s hnp hs (hsn.trans hnpow)
    have hns : n≤s := by omega
    let E := heightExponent n s
    by_cases hsmall : E≤100000000
    · have hpower : n^E≤n^100000000 :=
        pow_le_pow_right₀ (by omega : 1≤n) hsmall
      have hsE : s≤n^E := heightExponent_parameter_le_power hn2 hs
      exact hp n s hnp hs (hsE.trans hpower)
    have hE : (100000000 : ℝ)≤E := by exact_mod_cast (show 100000000≤E by omega)
    have hE1 : 1≤E := by omega
    have hheight : Real.log ((s : ℝ)+n)/Real.log n≤(E : ℝ) :=
      heightExponent_log_bound n s
    have hparameter : ((E : ℝ)-2)*Real.log n≤Real.log s :=
      heightExponent_mul_log_le hn2 hns
    obtain ⟨hirr,hprim⟩ := hi n s hni hs (hsbound.trans_lt hslow)
    refine ⟨hirr,ha n s hna hs hirr ?_⟩
    by_cases hmoderate : (E : ℝ)≤Real.log n/100
    · obtain ⟨W,hW,hcop,hcard⟩ := exists_many_coprime_widths_of_log_bound hn hE1 hmoderate
      apply two_pretransitive_of_many_coprime_widths (by omega) hs hirr hprim W
        (fun w hw => ⟨(hW w hw).1,by have := (hW w hw).2; omega⟩) hheight hcop
      exact primorial_coprime_width_mass hulog hnR hE hmoderate hπ' hcard hparameter
    · obtain ⟨W,hW,hcard,hcop⟩ := hsemi
      have hEbound : (E : ℝ)≤(Real.log n)^6 := hexp s hns hsbound
      apply two_pretransitive_of_many_coprime_widths (by omega) hs hirr hprim W
        hW hheight (hcop E hEbound)
      exact semiprime_coprime_width_mass hu' hnR (lt_of_not_ge hmoderate) hπ' hcard hparameter
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  exact ⟨N,fun n s hn hs hbound => hN n hn s hs hbound⟩

/-- Both normalized exponential Padé polynomials inherit the same
uniform sixth-power logarithmic parameter range. -/
theorem padeTable_polylog_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N≤a → Real.log ((b+1 : ℕ) : ℝ)≤(Real.log a)^6 →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N≤b → Real.log ((a+1 : ℕ) : ℝ)≤(Real.log b)^6 →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := exists_polylog_parameter_arithmetic
  refine ⟨N,?_,?_⟩
  · intro a b ha hb
    obtain ⟨hirr,halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hb
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb ha
    obtain ⟨hirr,halt⟩ := hN b (a+1) hb (Nat.succ_pos a) ha
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

end Laguerre
