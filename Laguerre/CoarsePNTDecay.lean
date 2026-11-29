/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license; see third_party/RiemannGaussian_LICENSE.
Authors: David Sanftenberg

Adapted to the explicit threshold 1000, logarithmic power 12, and the
coarse first coefficient 1/16 with decay rate 1/10; see
third_party/ExplicitPNTDecay_PROVENANCE.md for the source pin and changes.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# An explicit exponential budget for the coarse prime estimate

This file imports only the repository's pinned Mathlib. It does not assert any
prime-number estimate. The separately named estimate uses coefficient `1/16` and decay rate `1/10`,
leaving the sharper upstream theorem unchanged.
The monotonicity argument follows the elementary method
in David Sanftenberg's Apache-2.0 `RosserSchoenfeldSmoothingBudget.lean` at
RiemannGaussian commit `bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`.
-/

namespace Laguerre.CoarsePNTDecay
noncomputable section
open Real Set

private theorem pow_exp_le (n : ℕ) (hn : 1 ≤ n) {a r : ℝ}
    (ha : 0 < a) (hna : (n : ℝ) ≤ 1000*a) (hr : 1000 ≤ r) :
    r^n*exp (-a*r) ≤ 1000^n*exp (-a*1000) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y^n*exp (-a*y))
      (x^(n-1)*exp (-a*x)*((n : ℝ)-a*x)) x := by
    have hh := ((hasDerivAt_id x).pow n).mul
      (((hasDerivAt_id x).const_mul (-a)).exp)
    apply hh.congr_deriv
    have hp : x^n = x^(n-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hn]
    dsimp only [Pi.pow_apply, id_eq]
    rw [hp]
    ring
  have hanti : AntitoneOn (fun y : ℝ => y^n*exp (-a*y)) (Ici 1000) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1000) (by fun_prop)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hx' : 1000 ≤ x := interior_subset hx
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    nlinarith
  exact hanti (by simp) hr hr

private theorem first_anchor :
    (1/16 : ℝ)*1000^12*exp (-(1/10)*1000) ≤ 1/4 := by
  have he := pow_div_factorial_le_exp ((1/10 : ℝ)*1000) (by norm_num) 50
  norm_num [Nat.factorial] at he
  rw [show -(1/10 : ℝ)*1000 = -((1/10)*1000) by ring,
    exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  norm_num
  nlinarith only [he]

private theorem second_anchor :
    ((3/4 : ℝ)*1000^13+8*1000^12)*exp (-(3/8)*1000) ≤ 1/4 := by
  have he := pow_div_factorial_le_exp ((3/8 : ℝ)*1000) (by norm_num) 26
  norm_num [Nat.factorial] at he
  rw [show -(3/8 : ℝ)*1000 = -((3/8)*1000) by ring,
    exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  norm_num
  nlinarith only [he]

private theorem third_anchor : (1000 : ℝ)^12*exp (-1000) ≤ 1/4 := by
  have he := pow_div_factorial_le_exp (1000 : ℝ) (by norm_num) 26
  norm_num [Nat.factorial] at he
  rw [exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  norm_num
  nlinarith only [he]

/-- A fully numerical decay estimate with coarse first coefficient `1/16`,
with no asymptotic threshold or prime-distribution hypothesis. -/
theorem exponential_budget {r : ℝ} (hr : 1000 ≤ r) :
    (1/16 : ℝ)*exp (-(1/10)*r) +
      (8+(3/4)*r)*exp (-(3/8)*r) + exp (-r^2) ≤ 1/r^12 := by
  have hr0 : 0 < r := by linarith
  have h1 := mul_le_mul_of_nonneg_left
    (pow_exp_le 12 (by norm_num) (a := 1/10) (by norm_num) (by norm_num) hr)
    (by norm_num : (0 : ℝ) ≤ 1/16)
  have h2 := mul_le_mul_of_nonneg_left
    (pow_exp_le 13 (by norm_num) (a := 3/8) (by norm_num) (by norm_num) hr)
    (by norm_num : (0 : ℝ) ≤ 3/4)
  have h3 := mul_le_mul_of_nonneg_left
    (pow_exp_le 12 (by norm_num) (a := 3/8) (by norm_num) (by norm_num) hr)
    (by norm_num : (0 : ℝ) ≤ 8)
  have h4 := pow_exp_le 12 (by norm_num) (a := 1) (by norm_num) (by norm_num) hr
  have hs : r^12*exp (-r^2) ≤ r^12*exp (-r) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith
  norm_num only [neg_mul, one_mul] at h4
  have ha := first_anchor
  have hb := second_anchor
  have hc := third_anchor
  apply (le_div_iff₀ (show 0 < r^12 by positivity)).mpr
  nlinarith only [h1, h2, h3, h4, hs, ha, hb, hc]

end
end Laguerre.CoarsePNTDecay
