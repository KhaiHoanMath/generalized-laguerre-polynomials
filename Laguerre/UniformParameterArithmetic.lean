import Laguerre.LcmParameterNodes
import Laguerre.UniformPolynomialComparison
import Laguerre.PolynomialParameterPrimitivity
import Laguerre.PrimitiveDoubleTransitiveLaguerre

/-!
# An unconditional arithmetic range with a growing exponent

A single degree threshold works simultaneously for every positive
integral parameter `s ≤ n^A` satisfying
`96000*lcm(1,...,A+2) ≤ log n`. The exponent is quantified after the
threshold. Chebyshev's elementary lcm bound turns this into an explicit
superpolynomial region. No logarithmic-form estimate, classification,
or Hermite interpolation assertion is a hypothesis.
-/

namespace Laguerre
open Polynomial MulAction Filter Real
open scoped Topology
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- One threshold, uniform in the exponent and the parameter, under the
least-common-multiple admissibility condition. -/
theorem exists_uniform_lcm_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s A : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      96000*(Nat.lcmUpto (A+2) : ℝ) ≤ Real.log n →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Nh, hh⟩ := eventually_atTop.mp
    eventually_polynomial_parameter_log_lt_of_exponent_le
  obtain ⟨Nn, hn⟩ := exists_lcm_odd_node 2 (by decide)
  obtain ⟨Ng, hg⟩ := exists_two_pretransitive_containsAlternating
  obtain ⟨Nc, hc⟩ := exists_cubic_containsAlternating
  refine ⟨max 2 (max Ni (max Nh (max Nn (max Ng Nc)))), ?_⟩
  intro n s A hN hs hsA hbudget
  have hAlcm : A ≤ Nat.lcmUpto (A+2) := by
    have hdiv := dvd_lcmUpto_of_pos_le (by omega : 0 < A+2) (le_refl (A+2))
    have hle := Nat.le_of_dvd (Nat.lcmUpto_pos (A+2)) hdiv
    omega
  have hAlcmR : (A : ℝ) ≤ (Nat.lcmUpto (A+2) : ℝ) := by exact_mod_cast hAlcm
  have hAlog : (A : ℝ) ≤ Real.log n := by
    have hL := Nat.cast_nonneg (α := ℝ) (Nat.lcmUpto (A+2))
    nlinarith only [hAlcmR, hbudget, hL]
  obtain ⟨hirr, hprim⟩ := hi n s (by omega) hs (hh n (by omega) A s hs hsA hAlog)
  refine ⟨hirr, ?_⟩
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n)
  · exact hc n s (by omega) hs hsmall hirr
  have hlarge := lt_of_not_ge hsmall
  have hsum : s+n ≤ n^(A+2) := add_degree_le_polynomial_bound (by omega) hsA
  obtain ⟨p, j, hp, hnp, hj, hnode, hwidth, _, hsize, _, _, hcop⟩ :=
    hn n s (A+2) (by omega) (by omega) (by norm_num; exact hbudget) hs hlarge hsum
  have htwo := two_pretransitive_of_coprime_node hirr hprim hp hnp hs hj hnode hcop
    (by omega) (by omega)
  exact hg n s (by omega) hs hirr htwo

/-- The previously proposed factorial budget follows from the stronger
lcm result. The degree threshold is still independent of the exponent. -/
theorem exists_uniform_factorial_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s A : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      96000*((A+2).factorial : ℝ) ≤ Real.log n →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := exists_uniform_lcm_parameter_arithmetic
  refine ⟨N, ?_⟩
  intro n s A hn hs hsA hbudget
  apply hN n s A hn hs hsA
  apply le_trans _ hbudget
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 96000)
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (A+2))
    (Nat.lcmUpto_dvd_factorial (A+2))

/-- A convenient entirely real-valued sufficient condition for the lcm
budget, obtained from the elementary bound `log lcm(1,...,a) ≤ 7a`. -/
theorem lcm_parameter_budget_of_loglog {n A : ℕ} (hn : 2 ≤ n)
    (hbudget : 7*((A : ℝ)+2)+Real.log 96000 ≤ Real.log (Real.log n)) :
    96000*(Nat.lcmUpto (A+2) : ℝ) ≤ Real.log n := by
  have hL : (0 : ℝ) < Nat.lcmUpto (A+2) := by exact_mod_cast Nat.lcmUpto_pos (A+2)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply (Real.log_le_log_iff (mul_pos (by norm_num : (0 : ℝ) < 96000) hL) hlog).mp
  rw [Real.log_mul (by norm_num : (96000 : ℝ) ≠ 0) hL.ne']
  have hbound := log_lcmUpto_le_seven_mul (A+2)
  push_cast at hbound
  linarith

/-- A logarithmic-exponent formulation of the unconditional range. -/
theorem exists_loglog_exponent_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s A : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      7*((A : ℝ)+2)+Real.log 96000 ≤ Real.log (Real.log n) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := exists_uniform_lcm_parameter_arithmetic
  refine ⟨max 2 N, ?_⟩
  intro n s A hn hs hsA hbudget
  exact hN n s A (by omega) hs hsA (lcm_parameter_budget_of_loglog (by omega) hbudget)

/-- The ceiling exponent `ceil(log log n / 14)` eventually meets the
explicit lcm budget, uniformly in the degree. -/
theorem eventually_loglog_ceil_budget :
    ∀ᶠ n : ℕ in atTop,
      7*((⌈Real.log (Real.log (n : ℝ))/14⌉₊ : ℝ)+2)+Real.log 96000 ≤
        Real.log (Real.log n) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlim := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)
  filter_upwards [hlim.eventually_ge_atTop (42+2*Real.log 96000)] with n hn
  change 42+2*Real.log 96000 ≤ Real.log (Real.log (n : ℝ)) at hn
  have hconst : 0 ≤ Real.log (96000 : ℝ) := Real.log_nonneg (by norm_num)
  have hu : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (Real.log (n : ℝ))/14 by positivity)
  linarith

/-- Theorem 1.1's arithmetic conclusions hold unconditionally on this
single superpolynomial region. Its exponent tends to infinity, while the
degree threshold is independent of the positive integral parameter. -/
theorem exists_superpolynomial_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s : ℝ) ≤ (n : ℝ)^(Real.log (Real.log n)/14) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Na, ha⟩ := exists_loglog_exponent_parameter_arithmetic
  obtain ⟨Nb, hb⟩ := eventually_atTop.mp eventually_loglog_ceil_budget
  refine ⟨max 2 (max Na Nb), ?_⟩
  intro n s hn hs hsbound
  let A : ℕ := ⌈Real.log (Real.log (n : ℝ))/14⌉₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ)^(Real.log (Real.log n)/14) ≤ (n : ℝ)^A := by
    have hh := Real.rpow_le_rpow_of_exponent_le hn1
      (Nat.le_ceil (Real.log (Real.log (n : ℝ))/14))
    simpa only [Real.rpow_natCast] using hh
  have hsA : s ≤ n^A := by exact_mod_cast hsbound.trans hpow
  exact ha n s A (by omega) hs hsA (hb n (by omega))

/-- Both normalized exponential Padé polynomials inherit the same
superpolynomial parameter region, with the actual shifts `b+1`, `a+1`. -/
theorem padeTable_superpolynomial_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a →
        ((b+1 : ℕ) : ℝ) ≤ (a : ℝ)^(Real.log (Real.log a)/14) →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b →
        ((a+1 : ℕ) : ℝ) ≤ (b : ℝ)^(Real.log (Real.log b)/14) →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_superpolynomial_parameter_arithmetic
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
