import Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic

/-!
# The real roots for a positive real parameter

Euler's integral for the gamma function gives a positive moment representation
for the even members. The Appell derivative identity then makes each odd member
strictly increasing. These are the real-root assertions of Section 2.1.
-/

namespace Laguerre

open Polynomial MeasureTheory Set Real Filter
open scoped BigOperators Topology

/-- The unnormalized density in Euler's gamma integral. -/
noncomputable def gammaWeight (s t : ℝ) : ℝ := Real.exp (-t) * t ^ (s-1)

private theorem gamma_add_nat (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s+k) = rising s k * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc, Real.Gamma_add_one (by positivity : s+(k:ℝ) ≠ 0), ih,
      rising_succ]
    ring

private theorem mul_gammaWeight (s : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    t^k * gammaWeight s t = gammaWeight (s+k) t := by
  rw [gammaWeight, gammaWeight, show s+(k:ℝ)-1 = (k:ℝ)+(s-1) by ring,
    Real.rpow_add ht, Real.rpow_natCast]
  ring

private theorem binomial_gammaWeight (n : ℕ) (s x : ℝ) {t : ℝ} (ht : 0 < t) :
    (x+t)^n * gammaWeight s t =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * x^j * gammaWeight (s+(n-j:ℕ)) t := by
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_gammaWeight s (n-j) ht]
  ring

private theorem integrableOn_moment (n : ℕ) (s x : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (x+t)^n * gammaWeight s t) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => ∑ j ∈ Finset.range (n+1),
      (n.choose j : ℝ) * x^j * gammaWeight (s+(n-j:ℕ)) t) (Ioi 0) :=
    integrable_finsetSum _ fun j _ =>
      (Real.GammaIntegral_convergent (by positivity : 0 < s+(n-j:ℕ))).const_mul _
  exact h.congr_fun (fun t ht => (binomial_gammaWeight n s x ht).symm) measurableSet_Ioi

/-- Equation (2.6), with `Γ(s)` multiplied across. -/
theorem gamma_integral_H (n : ℕ) (s x : ℝ) (hs : 0 < s) :
    (H n s).eval x * Real.Gamma s = ∫ t in Ioi 0, (x+t)^n * gammaWeight s t := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => binomial_gammaWeight n s x ht)]
  rw [integral_finsetSum (f := fun j (t : ℝ) => (n.choose j : ℝ) * x^j * gammaWeight (s+(n-j:ℕ)) t)
    _ (fun j _ =>
    (Real.GammaIntegral_convergent (by positivity : 0 < s+(n-j:ℕ))).const_mul _)]
  rw [eval_H, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, show (∫ t in Ioi (0:ℝ), gammaWeight (s+(n-j:ℕ)) t) =
    Real.Gamma (s+(n-j:ℕ)) from (Real.Gamma_eq_integral (by positivity)).symm,
    gamma_add_nat s hs]
  ring

/-- Every even-degree member is positive on the whole real line. -/
theorem eval_H_even_pos (m : ℕ) (s x : ℝ) (hs : 0 < s) : 0 < (H (2*m) s).eval x := by
  apply (mul_pos_iff_of_pos_right (Real.Gamma_pos_of_pos hs)).mp
  rw [gamma_integral_H _ _ _ hs, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (max 0 (-x)) ⊆
        Function.support (fun t : ℝ => (x+t)^(2*m) * gammaWeight s t) ∩ Ioi 0 := by
      intro t ht
      have ht' : max 0 (-x) < t := ht
      have ht0 : 0 < t := (le_max_left _ _).trans_lt ht'
      have hxt : 0 < x+t := by linarith [(le_max_right 0 (-x)).trans_lt ht']
      refine ⟨?_, ht0⟩
      apply mul_ne_zero (pow_pos hxt _).ne'
      exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)).ne'
    exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (max 0 (-x)))) (measure_mono hsub)
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) ?_
    intro t ht
    have hp : 0 ≤ (x+t)^(2*m) := by rw [pow_mul]; positivity
    exact mul_nonneg hp (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos ht _).le)
  · exact integrableOn_moment _ s x hs

/-- For positive `s`, an odd-degree member is strictly increasing. -/
theorem strictMono_H_odd (m : ℕ) (s : ℝ) (hs : 0 < s) :
    StrictMono (fun x : ℝ => (H (2*m+1) s).eval x) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [Polynomial.deriv, derivative_H, eval_mul, eval_C]
  exact mul_pos (by positivity) (eval_H_even_pos m s x hs)

theorem rising_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < rising s k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ]; positivity

/-- There are no nonnegative real roots at a positive real parameter. -/
theorem eval_H_pos_of_nonneg (n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 < (H n s).eval x := by
  rw [eval_H]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (mul_nonneg (by positivity) (rising_pos hs _).le) (pow_nonneg hx _)
  · exact ⟨0, by simp, by simpa using rising_pos hs n⟩

/-- Every odd-degree member has exactly one real root, and this root is negative. -/
theorem exists_unique_negative_root_H_odd (m : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ x : ℝ, x < 0 ∧ (H (2*m+1) s).IsRoot x ∧
      ∀ y : ℝ, (H (2*m+1) s).IsRoot y → y = x := by
  let P := H (2*m+1) s
  have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by simp [P])
  have hlim : Tendsto (fun y => (P.comp (-X)).eval y) atTop atBot := by
    apply tendsto_atBot_of_leadingCoeff_nonpos
    · simpa using hd
    · rw [comp_neg_X_leadingCoeff_eq, (monic_H _ _).leadingCoeff, natDegree_H]
      simp [pow_add, pow_mul]
  obtain ⟨b, hb⟩ := (tendsto_atBot.mp hlim 0).exists
  have hb' : P.eval (-b) ≤ 0 := by simpa using hb
  have hc : 0 < P.eval 0 := by simpa [P] using rising_pos hs (2*m+1)
  obtain ⟨x, hx⟩ := intermediate_value_univ (-b) 0 (f := P.eval)
    (continuous_iff_continuousAt.mpr fun t => (P.hasDerivAt t).continuousAt)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hb', hc.le⟩)
  change P.eval x = 0 at hx
  have hmono := strictMono_H_odd m s hs
  refine ⟨x, ?_, hx, fun y hy => hmono.injective (hy.eq_zero.trans hx.symm)⟩
  exact hmono.lt_iff_lt.mp (show P.eval x < P.eval 0 by rw [hx]; exact hc)

end Laguerre
