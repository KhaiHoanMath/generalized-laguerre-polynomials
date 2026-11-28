import Laguerre.SubexponentialWidthComparison

/-!
# Arithmetic from a surplus of coprime widths

This assembly lemma isolates the exact counting statement needed to
extend alternating containment to the full already proved
irreducibility range `log s < n^(1/8)`. The counting hypothesis is a
finite-set assertion with all constants and quantifiers displayed.
-/

namespace Laguerre
open Polynomial MulAction Filter Real
open scoped Topology
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A positive width-count surplus beyond `π(n)` upgrades the existing
irreducibility range to alternating containment. -/
theorem exists_subexponential_parameter_arithmetic_of_width_surplus
    (hwidths : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Finset ℕ,
      (∀ w ∈ W, 2≤w ∧ w<n) ∧
      c*(n : ℝ)/Real.log n≤(W.card : ℝ)-n.primeCounting ∧
      (∀ w ∈ W, ∀ e : ℕ, 0<e → (e : ℝ)≤(n : ℝ)^(1/8 : ℝ) → Nat.Coprime w e)) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨c,hc,hcount⟩ := hwidths
  obtain ⟨ε,hε,Ns,hspecial⟩ := exists_small_power_parameter_arithmetic
  obtain ⟨Ni,hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Ng,hg⟩ := exists_two_pretransitive_containsAlternating
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hloglim := Real.tendsto_log_atTop.comp hcast
  have hpowlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/8)).comp hcast
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
    filter_upwards [eventually_ge_atTop Ns,eventually_ge_atTop Ni,eventually_ge_atTop Ng,
      eventually_ge_atTop (2 : ℕ),hloglim.eventually_ge_atTop 2,hpowlim.eventually_ge_atTop 4,
      eventually_log_nat_pow_lt_rpow 1 hε,eventually_log_sq_le_mul_rpow hc hε,hcount]
      with n hnspecial hni hng hn hu hlarge hlogsmall hmasssmall hwidth
    intro s hs hsbound
    by_cases hsmall : Real.log (s : ℝ)≤(n : ℝ)^ε
    · exact hspecial n s hnspecial hs hsmall
    have hlargeparam : (n : ℝ)^ε<Real.log (s : ℝ) := lt_of_not_ge hsmall
    have hnR : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hsR : (0 : ℝ)<s := by exact_mod_cast hs
    have hu' : 2≤Real.log (n : ℝ) := hu
    have hu0 : 0<Real.log (n : ℝ) := by linarith
    have hlogsmall' : Real.log (n : ℝ)<(n : ℝ)^ε := by
      simpa only [pow_one] using hlogsmall
    have hnsR : (n : ℝ)<s :=
      (Real.log_lt_log_iff hnR hsR).mp (hlogsmall'.trans hlargeparam)
    have hns : n≤s := by exact_mod_cast hnsR.le
    obtain ⟨hirr,hprim⟩ := hi n s hni hs hsbound
    refine ⟨hirr,hg n s hng hs hirr ?_⟩
    let E := heightExponent n s
    have hEbound : (E : ℝ)≤(n : ℝ)^(1/8 : ℝ) :=
      heightExponent_le_power_of_log_bound hn hns hu' hlarge hsbound.le
    obtain ⟨W,hW,hcard,hcop⟩ := hwidth
    apply two_pretransitive_of_many_coprime_widths (by omega) hs hirr hprim W hW
      (heightExponent_log_bound n s)
    · intro w hw e he heE
      exact hcop w hw e he ((by exact_mod_cast heE : (e : ℝ)≤E).trans hEbound)
    · exact coprime_width_surplus_mass hc hnR hu0 hcard
        (hmasssmall.trans_lt (mul_lt_mul_of_pos_left hlargeparam hc))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  exact ⟨N,fun n s hn hs hbound => hN n hn s hs hbound⟩

end Laguerre
