import Laguerre.SmallParameter
import Laguerre.RootGapUniform
import Laguerre.CubicAlternating
import Laguerre.PadeTable

/-!
# Unconditional arithmetic throughout the cubic-over-logarithm range

The sharpened prime-square count has coefficient six. In the range
`s ≤ n³/(10 log n)` its upper bound is `3d/(5 log n)+6`, whereas
the quantitative prime interval theorem gives more than `4d/(5 log n)`.
The Padé factor-degree lower bound absorbs the rounding allowance.

Consequently irreducibility and alternating containment are both proved
throughout the full cubic range, without Matveev or any other supplied
mathematical estimate. The same result transfers to the actual normalized
exponential Padé polynomials.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics
open scoped Topology

private theorem cubic_parameter_log_height {n s : ℕ} (hn : 2 ≤ n)
    (hu : 1 ≤ Real.log (n : ℝ)) (hs : 0 < s)
    (hsmall : (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n)) :
    Real.log ((s : ℝ)+n) ≤ 4*Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs3 : (s : ℝ) ≤ (n : ℝ)^3 := hsmall.trans
    (div_le_self (by positivity) (by linarith))
  have hn3 : (n : ℝ) ≤ (n : ℝ)^3 := by nlinarith [sq_nonneg ((n : ℝ)-1)]
  have hsum : (s : ℝ)+n ≤ (n : ℝ)^4 := by
    have hh := mul_le_mul_of_nonneg_right hn2 (pow_nonneg hn0.le 3)
    nlinarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (s : ℝ)+n) hsum
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

private theorem eventually_cubic_factor_rounding :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧
      (Real.log (n : ℝ))^2 ≤ (n : ℝ)/40000000 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := hcast.eventually ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1/40000000))
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,hslow] with n hn hu hs
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at hs
  exact ⟨hn,hu,by linarith⟩

/-- Unconditional irreducibility in the full cubic-over-logarithm range.
The threshold is independent of the positive integral parameter. -/
theorem exists_cubic_parameter_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n) → Irreducible (H n (s : ℚ)) := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n) → Irreducible (H n (s : ℚ)) := by
    filter_upwards [eventually_small_factor_degree_of_gap,
      eventually_prime_interval_lower 400000 (by norm_num),
      eventually_cubic_factor_rounding] with n hdegree hprimes hcomp
    obtain ⟨hn,hu,hsquare⟩ := hcomp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 < Real.log (n : ℝ) := by linarith
    intro s hs hsmall
    by_contra hirr
    obtain ⟨d,hd0,hd,f,hf,hfd,hdiv⟩ := exists_smallFactor n s (by omega) hirr
    subst d
    have hdl := hdegree s hs (cubic_parameter_log_height hn hu hs hsmall)
      (fun z hz => quarter_root_gap_nat n s hs hz) f hf hdiv hd0
    have hpl := hprimes f.natDegree hd hdl
    have hpu := prime_square_count_real_six (by omega) hs hdiv hd0 hd
    have hdl' : (n : ℝ) < (f.natDegree : ℝ)*(400000*Real.log n) :=
      (div_lt_iff₀ (by positivity)).mp hdl
    have hlarge : 40*Real.log (n : ℝ) < f.natDegree := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_right hh hlog.le
      nlinarith
    have hterm : 6*(s : ℝ)*f.natDegree/(n : ℝ)^3 ≤
        3*(f.natDegree : ℝ)/(5*Real.log n) := by
      have hs' := (le_div_iff₀ (by positivity : (0 : ℝ) < 10*Real.log n)).mp hsmall
      apply (div_le_div_iff₀ (pow_pos hn0 3) (by positivity : (0 : ℝ) < 5*Real.log n)).mpr
      have hm := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg f.natDegree : (0 : ℝ) ≤ _)
      nlinarith
    have hround : 6 < (f.natDegree : ℝ)/(5*Real.log n) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    have heq : 4*(f.natDegree : ℝ)/(5*Real.log n) =
        3*(f.natDegree : ℝ)/(5*Real.log n)+(f.natDegree : ℝ)/(5*Real.log n) := by ring
    rw [heq] at hpl
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨N,fun n s hn => hN n hn s⟩

/-- The irreducibility and alternating-containment conclusions of Theorem
1.1, unconditionally up to `n³/(10 log n)`. The threshold is existential;
this declaration does not construct a computable numerical cutoff. -/
theorem exists_cubic_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s : ℝ) ≤ (n : ℝ)^3/(10*Real.log n) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni,hi⟩ := exists_cubic_parameter_irreducible
  obtain ⟨Ng,hg⟩ := exists_cubic_containsAlternating
  refine ⟨max Ni Ng,?_⟩
  intro n s hn hs hsmall
  have hirr := hi n s ((le_max_left ..).trans hn) hs hsmall
  exact ⟨hirr,hg n s ((le_max_right ..).trans hn) hs hsmall hirr⟩

/-- Both normalized exponential Padé polynomials satisfy the unconditional
arithmetic conclusion in the corresponding cubic regions. -/
theorem padeTable_cubic_parameter_arithmetic :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → (b : ℝ)+1 ≤ (a : ℝ)^3/(10*Real.log a) →
        Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → (a : ℝ)+1 ≤ (b : ℝ)^3/(10*Real.log b) →
        Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := exists_cubic_parameter_arithmetic
  refine ⟨N,?_,?_⟩
  · intro a b ha hb
    obtain ⟨hi,hg⟩ := hN a (b+1) ha (Nat.succ_pos b) (by exact_mod_cast hb)
    have hi' : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hi
    have hg' : ContainsAlternating (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi',
      containsAlternating_C_mul (by positivity) hg'⟩
  · intro a b hb ha
    obtain ⟨hi,hg⟩ := hN b (a+1) hb (Nat.succ_pos a) (by exact_mod_cast ha)
    have hi' : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hi
    have hg' : ContainsAlternating (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hg
    exact ⟨irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi'),
      containsAlternating_C_mul (by positivity) (containsAlternating_comp_neg_X hg')⟩

end Laguerre
