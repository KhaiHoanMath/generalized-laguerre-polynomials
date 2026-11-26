import Laguerre.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Integral specializations of small degree

For a positive integer parameter the translated cubic has no integer root.
Gauss's lemma transfers the result to the rational polynomial.
-/

namespace Laguerre

open Polynomial

/-- Writing `y = x + s` puts the cubic in depressed form. -/
theorem eval_H_three {R : Type*} [CommRing R] (x s : R) :
    (H 3 s).eval x = (x+s)^3 + 3*s*(x+s) + 2*s := by
  simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, rising, Nat.choose]
  ring

/-- A positive integral specialization of the cubic is irreducible over the rationals. -/
theorem irreducible_H_three (s : ℤ) (hs : 0 < s) : Irreducible (H 3 (s : ℚ)) := by
  suffices h : Irreducible (H 3 s) by
    simpa using ((monic_H 3 s).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  apply ((monic_H 3 s).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simp) (by simp)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have he := (mem_roots (monic_H 3 s).ne_zero).mp hx
  rw [IsRoot, eval_H_three] at he
  let y := x + s
  change y^3 + 3*s*y + 2*s = 0 at he
  rcases le_or_gt 0 y with hy | hy
  · nlinarith [mul_nonneg hs.le hy, pow_nonneg hy 3]
  · have hsy : s*y ≤ -s := by nlinarith [mul_nonneg hs.le (show 0 ≤ -1-y by omega)]
    have hcube : y^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy.le]
    nlinarith

/-- Evaluation in the centered coordinate in degree four. -/
theorem eval_H_four {R : Type*} [CommRing R] (x s : R) :
    (H 4 s).eval x = (x+s)^4 + 6*s*(x+s)^2 + 8*s*(x+s) + 3*s^2+6*s := by
  simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, rising, Nat.choose]
  ring

private theorem quadratic_eval {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 2) (x : ℤ) :
    f.eval x = x^2 + f.coeff 1 * x + f.coeff 0 := by
  have h2 : f.coeff 2 = 1 := hd ▸ hf.coeff_natDegree
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, h2]
  ring

/-- Eliminating the two constant coefficients of putative monic quadratic
factors gives a cubic equation in the square of the linear coefficient. -/
private theorem quartic_no_pair (s a b d : ℤ) (hs : 0 < s)
    (h₂ : b+d = 6*s + a^2) (h₁ : a*(d-b) = 8*s)
    (h₀ : b*d = 3*s^2+6*s) : False := by
  have eqn : a^2*((6*s+a^2)^2-4*(3*s^2+6*s)) = (8*s)^2 := by
    rw [← h₂, ← h₁, ← h₀]
    ring
  by_cases h : 4 ≤ a^2
  · have e : 0 < (a^2)^3 + 12*s*(a^2)*(a^2-2) + 8*s^2*(3*a^2-8) := by
      have hu : 0 < a^2 := by omega
      have hv : 0 < a^2-2 := by omega
      have hw : 0 < 3*a^2-8 := by omega
      positivity
    nlinarith
  · have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> by_contra! ha
      · nlinarith [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]
    obtain ⟨hal, hau⟩ := ha
    interval_cases a <;> nlinarith [sq_nonneg (s-1)]

/-- All positive integral specializations of the quartic are irreducible over ℚ. -/
theorem irreducible_H_four (s : ℤ) (hs : 0 < s) : Irreducible (H 4 (s : ℚ)) := by
  suffices h : Irreducible (H 4 s) by
    simpa using ((monic_H 4 s).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  let p := taylor (-s) (H 4 s)
  change Irreducible (H 4 s)
  apply (MulEquiv.irreducible_iff (taylorEquiv (-s))).mp
  change Irreducible p
  have hd : p.natDegree = 4 := by simp [p, natDegree_taylor]
  have hm : p.Monic := by simpa [p, Monic, leadingCoeff_taylor] using (monic_H 4 s).leadingCoeff
  have hev (x : ℤ) : p.eval x = x^4+6*s*x^2+8*s*x+3*s^2+6*s := by
    simp [p, taylor_eval, eval_H_four]
  apply (hm.irreducible_iff_natDegree').mpr
  refine ⟨fun h => by simp [h] at hd, ?_⟩
  intro f g hf hg hfg hgd
  rw [hd] at hgd
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by
    simp only [Finset.mem_Ioc] at hgd; omega) with h₁ | h₂
  · let x := -g.coeff 0
    have hroot : g.eval x = 0 := by conv_lhs => rw [hg.eq_X_add_C h₁]; simp [x]
    have e := hev x
    rw [← hfg, eval_mul, hroot, mul_zero] at e
    have pos : 0 < 3*x^4 + 2*s*(3*x+2)^2 + 9*s^2+10*s := by positivity
    nlinarith
  · have hfd : f.natDegree = 2 := by
      have deg := congrArg Polynomial.natDegree hfg
      rw [hf.natDegree_mul hg, hd, h₂] at deg
      omega
    let a := f.coeff 1
    let b := f.coeff 0
    let c := g.coeff 1
    let d := g.coeff 0
    have he (x : ℤ) : (x^2+a*x+b)*(x^2+c*x+d) = x^4+6*s*x^2+8*s*x+3*s^2+6*s := by
      rw [← hev, ← hfg, eval_mul, quadratic_eval hf hfd, quadratic_eval hg h₂]
    have e₀ := he 0
    have e₁ := he 1
    have em := he (-1)
    have e₂ := he 2
    have h3 : c = -a := by linarith only [e₀,e₁,em,e₂]
    have h0 : b*d=3*s^2+6*s := by linarith only [e₀]
    rw [h3] at e₁ em e₂
    exact quartic_no_pair s a b d hs (by linarith only [e₀,e₁,em])
      (by linarith only [e₁,em]) h0

end Laguerre
