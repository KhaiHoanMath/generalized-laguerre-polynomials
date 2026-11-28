import Laguerre.CoprimeNodeModulus
import Laguerre.UniformPolynomialCutoffs
import Laguerre.PolynomialOddNodes

/-!
# Coprime inertia nodes with least-common-multiple steps

The progression modulus only needs to be divisible by the possible
positive valuations. The smaller choice `6*lcm(1,...,a)` therefore
replaces `6*a!`. Its logarithm is at most `7*a`, by Mathlib's proved
Chebyshev bound. All eventual assertions below have a single threshold
before the varying exponent and positive integral parameter.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics
open scoped Topology

/-- Every positive integer at most `a` divides the chosen lcm. -/
theorem dvd_lcmUpto_of_pos_le {e a : ℕ} (he : 0 < e) (hea : e ≤ a) :
    e ∣ Nat.lcmUpto a := by
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨he, hea⟩)

/-- The lcm grows at most exponentially, with an elementary explicit
constant. No prime number theorem or logarithmic-form bound is used. -/
theorem log_lcmUpto_le_seven_mul (a : ℕ) :
    Real.log (Nat.lcmUpto a : ℝ) ≤ 7*(a : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg a)).trans
  have hfour : Real.log 4 ≤ (3 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg a)

/-- Every fixed width fraction admits a single threshold for all the
lcm steps fitting the displayed linear logarithmic budget. -/
theorem eventually_exists_lcm_odd_node (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ a s : ℕ, 0 < a →
      48000*(c : ℝ)*(Nat.lcmUpto a : ℝ) ≤ Real.log n → 0 < s →
      (n : ℝ)^3/(10*Real.log n) < s → s+n ≤ n^a →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        0 < (s+j).factorization p ∧ (s+j).factorization p < a ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  filter_upwards [eventually_uniform_polynomial_cutoffs_linear c hc,
    eventually_cubic_over_log_ge_six_rpow] with n hcut hgrowth
  intro a s ha hmodulus hs hlarge hupper
  have hstep : 8000*(c : ℝ)*((6*Nat.lcmUpto a : ℕ) : ℝ) ≤ Real.log n := by
    push_cast
    nlinarith only [hmodulus]
  obtain ⟨hk,hlog,h04,h09,h05,hcount⟩ :=
    hcut (6*Nat.lcmUpto a) (by have := Nat.lcmUpto_pos a; omega) hstep
  have hstart : (n : ℝ)^(5/2 : ℝ) ≤ s := by
    have hp := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (5/2 : ℝ)
    linarith
  exact exists_coprime_odd_node_of_finite_tests ha hc
    (by have := Nat.lcmUpto_pos a; omega)
    (by exact ⟨3*Nat.lcmUpto a, by ring⟩)
    (fun e he hlt => dvd_mul_of_dvd_right (dvd_lcmUpto_of_pos_le he hlt.le) 6)
    hk h04 h05 h09 hlog hcount hs hstart hupper

/-- Existential-threshold form of the lcm-node construction. -/
theorem exists_lcm_odd_node (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n s a : ℕ, N ≤ n → 0 < a →
      48000*(c : ℝ)*(Nat.lcmUpto a : ℝ) ≤ Real.log n → 0 < s →
      (n : ℝ)^3/(10*Real.log n) < s → s+n ≤ n^a →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        0 < (s+j).factorization p ∧ (s+j).factorization p < a ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_lcm_odd_node c hc)
  exact ⟨N,fun n s a hn ha hmod hs hlarge hupper =>
    hN n hn a s ha hmod hs hlarge hupper⟩

end Laguerre
