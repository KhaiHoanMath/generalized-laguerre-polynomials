import Laguerre.QuarterRootIrreducibility
import Laguerre.QuarterRootWidthBounds
import Laguerre.SubexponentialWidthArithmetic

/-!
# Unconditional arithmetic in the fourth-root height range

The Farey-energy argument proves irreducibility throughout the closed
range `log(s+n)/log n ≤ (n/4800)^(1/4)`. Primitivity follows from the
existing square-root height theorem. The prime-and-semiprime width
surplus then supplies two-transitivity, and the proved small-support
argument gives alternating containment.

The degree threshold is independent of every positive integral
parameter in this range. This is a strengthened unconditional region;
the unrestricted parameter statement of Theorem 1.1 is not asserted.
-/

namespace Laguerre
open Polynomial MulAction Filter Real
open scoped Topology
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Both arithmetic conclusions for every sufficiently large degree
and every positive integral parameter in the closed Farey height range.
No logarithmic-form or finite-group classification premise remains. -/
theorem exists_quarter_root_height_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨c, hc, hcount⟩ := exists_quarter_prime_semiprime_widths_density
  obtain ⟨ε, hε, Ns, hspecial⟩ := exists_small_power_parameter_arithmetic
  obtain ⟨Ni, hi⟩ := exists_quarter_root_height_irreducible
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_sqrt
  obtain ⟨Ng, hg⟩ := exists_two_pretransitive_containsAlternating
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hloglim := Real.tendsto_log_atTop.comp hcast
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
    filter_upwards [eventually_ge_atTop Ns, eventually_ge_atTop Ni,
      eventually_ge_atTop Np, eventually_ge_atTop Ng, eventually_ge_atTop (16 : ℕ),
      hloglim.eventually_ge_atTop 2, eventually_log_sq_le_mul_rpow hc hε,
      eventually_quarter_root_height_log_le_sqrt, hcount]
      with n hnspecial hni hnp hng hn hu hmasssmall hsqrt hwidth
    intro s hs hsbound
    by_cases hsmall : Real.log (s : ℝ) ≤ (n : ℝ)^ε
    · exact hspecial n s hnspecial hs hsmall
    have hlargeparam : (n : ℝ)^ε < Real.log (s : ℝ) := lt_of_not_ge hsmall
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu' : 2 ≤ Real.log (n : ℝ) := hu
    have hu0 : 0 < Real.log (n : ℝ) := by linarith
    have hirr := hi n s hni hs hsbound
    have hprim := hp n s hnp hs hirr (hsqrt s hs hsbound)
    refine ⟨hirr, hg n s hng hs hirr ?_⟩
    have hEbound : (heightExponent n s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) :=
      heightExponent_le_quarter_of_log_quotient hn hs hsbound
    obtain ⟨W, hW, hcard, hcop⟩ := hwidth
    apply two_pretransitive_of_many_coprime_widths (by omega) hs hirr hprim W hW
      (heightExponent_log_bound n s)
    · intro w hw e he heE
      exact hcop w hw e he
        ((by exact_mod_cast heE : (e : ℝ) ≤ heightExponent n s).trans hEbound)
    · exact coprime_width_surplus_mass hc hnR hu0 hcard
        (hmasssmall.trans_lt (mul_lt_mul_of_pos_left hlargeparam hc))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  exact ⟨N, fun n s hn hs hbound => hN n hn s hs hbound⟩

/-- A simpler parameter-only form of the enlarged unconditional region.
The two conclusions hold together with one absolute degree threshold. -/
theorem exists_quarter_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ)*Real.log n/16 →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨N, hN⟩ := exists_quarter_root_height_arithmetic
  refine ⟨max N (32^4), ?_⟩
  intro n s hn hs hheight
  exact hN n s ((le_max_left ..).trans hn) hs
    (log_quotient_le_quarter_of_parameter_height ((le_max_right ..).trans hn) hs hheight)

/-- Both actual normalized exponential Padé polynomials inherit the
fourth-root logarithmic parameter region after their defining shifts. -/
theorem padeTable_quarter_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a →
        Real.log ((b+1 : ℕ) : ℝ) ≤ (a : ℝ)^(1/4 : ℝ)*Real.log a/16 →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b →
        Real.log ((a+1 : ℕ) : ℝ) ≤ (b : ℝ)^(1/4 : ℝ)*Real.log b/16 →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_quarter_parameter_arithmetic
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨hirr, halt⟩ := hN a (b+1) ha (Nat.succ_pos b) hb
    have hi : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi,
      containsAlternating_C_mul (by positivity) hg⟩
  · intro a b hb ha
    obtain ⟨hirr, halt⟩ := hN b (a+1) hb (Nat.succ_pos a) ha
    have hi : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hirr
    have hg : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using halt
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg)⟩

end Laguerre
