import Laguerre.PolylogParameterArithmetic

/-!
# An unconditional subexponential arithmetic region

There is a fixed positive exponent `ε` such that one degree threshold
works for every positive integral parameter with `log s ≤ n^ε`.
The sixth-power logarithmic theorem handles the lower range. Above it,
the semiprime width density supplies coprime transitive inertia packets
throughout this genuinely subexponential region.
-/

namespace Laguerre
open Polynomial MulAction Filter Real
open scoped Topology
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The integral valuation bound stays below the semiprime factor cutoff
when the parameter exponent is at most half that cutoff exponent. -/
theorem heightExponent_le_power_of_parameter_bound {n s : ℕ} {ε a : ℝ}
    (hn : 2≤n) (hsn : n≤s) (hu : 1≤Real.log (n : ℝ))
    (hlarge : 4≤(n : ℝ)^(a/2)) (hεa : ε≤a/2)
    (hparam : Real.log (s : ℝ)≤(n : ℝ)^ε) :
    (heightExponent n s : ℝ)≤(n : ℝ)^a := by
  have hnR : (1 : ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0 : ℝ)≤n := Nat.cast_nonneg _
  have hu0 : 0<Real.log (n : ℝ) := by linarith
  have hp := Real.rpow_le_rpow_of_exponent_le hnR hεa
  have hpow0 : 0≤(n : ℝ)^ε := Real.rpow_nonneg hn0 _
  have hdiv : Real.log (s : ℝ)/Real.log n≤(n : ℝ)^ε := by
    apply (div_le_iff₀ hu0).mpr
    exact hparam.trans (le_mul_of_one_le_right hpow0 hu)
  have hsq : ((n : ℝ)^(a/2))^2=(n : ℝ)^a := by
    rw [←Real.rpow_mul_natCast hn0]
    congr 1
    ring
  have he := heightExponent_le_log_parameter_add_two hn hsn
  nlinarith

/-- The arithmetic conclusions of Theorem 1.1 hold unconditionally in
one uniform genuinely subexponential parameter region. -/
theorem exists_small_power_parameter_arithmetic :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s : ℝ)≤(n : ℝ)^ε →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨a,ha,hsemiprime⟩ := exists_semiprimeWidths_density 1000 (by norm_num)
  let ε : ℝ := min (a/2) (1/16)
  have hε : 0<ε := lt_min (half_pos ha) (by norm_num)
  have hεa : ε≤a/2 := min_le_left _ _
  have hεsmall : ε<(1/8 : ℝ) := by
    have hh : ε≤(1/16 : ℝ) := min_le_right _ _
    linarith
  obtain ⟨Nl,hl⟩ := exists_polylog_parameter_arithmetic
  obtain ⟨Ni,hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Na,hg⟩ := exists_two_pretransitive_containsAlternating
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hloglim := Real.tendsto_log_atTop.comp hcast
  have hpowlim := (tendsto_rpow_atTop (half_pos ha)).comp hcast
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      Real.log (s : ℝ)≤(n : ℝ)^ε →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
    filter_upwards [eventually_ge_atTop Nl,eventually_ge_atTop Ni,eventually_ge_atTop Na,
      eventually_ge_atTop (2 : ℕ),hloglim.eventually_ge_atTop 1000,
      hpowlim.eventually_ge_atTop 4,hsemiprime,
      eventually_primeCounting_le_one_add (ε:=1) (by norm_num)] with n hnl hni hng hn hu hlarge hsemi hπ
    intro s hs hsbound
    by_cases hlow : Real.log (s : ℝ)≤(Real.log n)^6
    · exact hl n s hnl hs hlow
    have hhigh : (Real.log n)^6<Real.log (s : ℝ) := lt_of_not_ge hlow
    have hnR : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hn0 : (0 : ℝ)<n := by linarith
    have hsR : (0 : ℝ)<s := by exact_mod_cast hs
    have hu' : 1000≤Real.log (n : ℝ) := hu
    have hu1 : 1≤Real.log (n : ℝ) := by linarith
    have hu0 : 0<Real.log (n : ℝ) := by linarith
    have hu6 : Real.log (n : ℝ)≤(Real.log n)^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hu1 (by decide : 1≤6)
    have hnsR : (n : ℝ)<s := (Real.log_lt_log_iff hn0 hsR).mp (hu6.trans_lt hhigh)
    have hns : n≤s := by exact_mod_cast hnsR.le
    have hsmall : Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) :=
      hsbound.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hnR hεsmall)
    obtain ⟨hirr,hprim⟩ := hi n s hni hs hsmall
    refine ⟨hirr,hg n s hng hs hirr ?_⟩
    let E := heightExponent n s
    have hEbound : (E : ℝ)≤(n : ℝ)^a :=
      heightExponent_le_power_of_parameter_bound hn hns hu1 hlarge hεa hsbound
    have hheight : Real.log ((s : ℝ)+n)/Real.log n≤(E : ℝ) :=
      heightExponent_log_bound n s
    have hlogsE : Real.log (s : ℝ)≤(E : ℝ)*Real.log n := by
      apply le_trans (Real.log_le_log hsR (le_add_of_nonneg_right (Nat.cast_nonneg n)))
      exact (div_le_iff₀ hu0).mp hheight
    have hu26 : (Real.log (n : ℝ))^2≤(Real.log n)^6 :=
      pow_le_pow_right₀ hu1 (by decide : 2≤6)
    have hEmore : Real.log n/100<(E : ℝ) := by
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ)<100)).mpr
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    have hπ' : (n.primeCounting : ℝ)≤2*(n : ℝ)/Real.log n := by
      norm_num at hπ ⊢
      exact hπ
    apply two_pretransitive_of_many_coprime_widths (by omega) hs hirr hprim
      (semiprimeWidths n a) semiprimeWidths_proper hheight (hsemi.2 E hEbound)
    exact semiprime_coprime_width_mass hu' hn0 hEmore hπ' hsemi.1
      (heightExponent_mul_log_le hn hns)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  exact ⟨ε,hε,N,fun n s hn hs hbound => hN n hn s hs hbound⟩

end Laguerre
