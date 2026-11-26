import Laguerre.RootRaySeparation

/-!
# Separation on the negative real ray

The imaginary Wronskian excludes coincident nonreal root rays. On the
negative real ray a real energy current instead has nonnegative derivative.
It excludes two distinct negative roots for every real parameter, including
the intervals between singular fibers required by the boundary-label argument.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- Laguerre's equation on the negative real ray, in real coordinates. -/
theorem ode_H_on_negative_real_ray (n : ℕ) (s r : ℝ) :
    r * (derivative (derivative (H n s))).eval (-r) +
      (r-(s+n-1)) * (-(derivative (H n s)).eval (-r)) -
      n * (H n s).eval (-r) = 0 := by
  have h := congrArg (fun P : ℝ[X] => P.eval (-r)) (ode_H n s)
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_zero] at h
  linear_combination -h

/-- A positive current derivative on the negative real ray. -/
theorem hasDerivAt_negative_ray_energy (n : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ => rayWeight (s+n-1) (-1) x *
        (H n s).eval (-x) * (-(derivative (H n s)).eval (-x)))
      (rayWeight (s+n-1) (-1) r *
        (((derivative (H n s)).eval (-r))^2 + n/r*((H n s).eval (-r))^2)) r := by
  have hP : HasDerivAt (fun x : ℝ => (H n s).eval (-x))
      (-(derivative (H n s)).eval (-r)) r := by
    simpa only [Function.comp_def, mul_neg_one] using
      ((H n s).hasDerivAt (-r)).comp r (hasDerivAt_neg r)
  have hD : HasDerivAt (fun x : ℝ => -(derivative (H n s)).eval (-x))
      ((derivative (derivative (H n s))).eval (-r)) r := by
    simpa only [Function.comp_def, mul_neg_one, neg_neg, Pi.neg_apply] using!
      (((derivative (H n s)).hasDerivAt (-r)).comp r (hasDerivAt_neg r)).neg
  have hW := hasDerivAt_rayWeight (s+n-1) (-1) hr
  have h := (hW.mul hP).mul hD
  convert! h using 1
  simp only [neg_re, one_re, neg_neg, Pi.mul_apply]
  have hode := ode_H_on_negative_real_ray n s r
  field_simp
  linear_combination -rayWeight (s+n-1) (-1) r * (H n s).eval (-r) * hode

/-- Two distinct negative real roots are impossible for every real
parameter; no positivity condition on the parameter is needed. -/
theorem negative_real_roots_unique (n : ℕ) (s : ℝ) {a b : ℝ}
    (ha : a < 0) (hb : b < 0) (haroot : (H n s).IsRoot a)
    (hbroot : (H n s).IsRoot b) : a = b := by
  by_cases hn : n=0
  · subst n
    simp [Polynomial.IsRoot.def] at haroot
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hnr : (0:ℝ)<n := by exact_mod_cast hn0
  wlog hab : a < b generalizing a b
  · by_cases he : a=b
    · exact he
    · exact (this hb ha hbroot haroot (lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm he))).symm
  let l := -b
  let u := -a
  have hl : 0 < l := by dsimp [l]; linarith
  have hlu : l < u := by dsimp [l,u]; linarith
  let W : ℝ → ℝ := fun r => rayWeight (s+n-1) (-1) r *
    (H n s).eval (-r) * (-(derivative (H n s)).eval (-r))
  have hW : ContinuousOn W (Icc l u) := by
    intro r hr
    exact (hasDerivAt_negative_ray_energy n s (hl.trans_le hr.1)).continuousAt.continuousWithinAt
  have hmono : MonotoneOn W (Icc l u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l u) hW
    · intro r hr
      rw [interior_Icc] at hr
      exact (hasDerivAt_negative_ray_energy n s (hl.trans hr.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hasDerivAt_negative_ray_energy n s (hl.trans hr.1)).deriv]
      exact mul_nonneg (rayWeight_pos _ _ (hl.trans hr.1)).le
        (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hnr.le (hl.trans hr.1).le) (sq_nonneg _)))
  have hends : W l = 0 ∧ W u = 0 := by simp [W,l,u,haroot.eq_zero,hbroot.eq_zero]
  have hconstant : ∀ r ∈ Icc l u, W r = 0 := by
    intro r hr
    exact le_antisymm (by simpa only [hends.2] using hmono hr ⟨hlu.le,le_rfl⟩ hr.2)
      (by simpa only [hends.1] using hmono ⟨le_rfl,hlu.le⟩ hr hr.1)
  let t := (l+u)/2
  have ht : t ∈ Ioo l u := by dsimp [t]; constructor <;> linarith
  have ht0 : 0<t := hl.trans ht.1
  have hzero : HasDerivAt W 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hconstant r ⟨hr.1.le,hr.2.le⟩
  have hcurr := (hasDerivAt_negative_ray_energy n s ht0).unique hzero
  have hsum : ((derivative (H n s)).eval (-t))^2 + n/t*((H n s).eval (-t))^2 = 0 :=
    (mul_eq_zero.mp hcurr).resolve_left (rayWeight_pos _ _ ht0).ne'
  have hvalue : (H n s).eval (-t) = 0 := by
    have hcoef := div_pos hnr ht0
    have hnon := sq_nonneg ((derivative (H n s)).eval (-t))
    have hval := sq_nonneg ((H n s).eval (-t))
    have hh : ((H n s).eval (-t))^2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hh
  have hderiv : (derivative (H n s)).eval (-t) = 0 := by
    rw [hvalue] at hsum
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero,sq_eq_zero_iff] using hsum
  have hz : (-(t:ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht0.ne')
  have hcroot : (H n (s:ℂ)).IsRoot (-(t:ℂ)) := by
    have hm := (show (H n s).IsRoot (-t) from hvalue).map (f := Complex.ofRealHom)
    rw [map_H] at hm
    change (H n (s:ℂ)).IsRoot ((-t:ℝ):ℂ) at hm
    simpa only [Complex.ofReal_neg] using hm
  have hcderiv : (derivative (H n (s:ℂ))).eval (-(t:ℂ))=0 := by
    have hm := (show (derivative (H n s)).IsRoot (-t) from hderiv).map (f := Complex.ofRealHom)
    rw [← derivative_map, map_H] at hm
    change (derivative (H n (s:ℂ))).IsRoot ((-t:ℝ):ℂ) at hm
    simpa only [Complex.ofReal_neg] using hm.eq_zero
  exact False.elim ((derivative_ne_zero_at_nonzero_root n (s:ℂ) hz hcroot) hcderiv)

end Laguerre

namespace Laguerre
open Polynomial Complex Set

/-- Every ray other than the nonnegative real ray contains at most one
nonzero root, for every real parameter. -/
theorem roots_on_off_positive_ray_unique (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {z : ℂ}
    (hz : z.im ≠ 0 ∨ z.re < 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haRoot : (H n (s : ℂ)).IsRoot (z*a))
    (hbRoot : (H n (s : ℂ)).IsRoot (z*b)) : a=b := by
  by_cases him : z.im ≠ 0
  · exact roots_on_nonreal_ray_unique n hn s him ha hb haRoot hbRoot
  · have him0 : z.im=0 := not_ne_iff.mp him
    have hneg : z.re < 0 := hz.resolve_left him
    have hzreal : z=(z.re:ℂ) := Complex.ext rfl him0
    have haRoot' : (H n s).IsRoot (z.re*a) := by
      apply Polynomial.IsRoot.of_map (f := Complex.ofRealHom) _ Complex.ofReal_injective
      rw [map_H]
      change (H n (s:ℂ)).IsRoot ((z.re*a:ℝ):ℂ)
      simpa only [Complex.ofReal_mul,←hzreal] using haRoot
    have hbRoot' : (H n s).IsRoot (z.re*b) := by
      apply Polynomial.IsRoot.of_map (f := Complex.ofRealHom) _ Complex.ofReal_injective
      rw [map_H]
      change (H n (s:ℂ)).IsRoot ((z.re*b:ℝ):ℂ)
      simpa only [Complex.ofReal_mul,←hzreal] using hbRoot
    exact mul_left_cancel₀ hneg.ne (negative_real_roots_unique n s
      (mul_neg_of_neg_of_pos hneg ha) (mul_neg_of_neg_of_pos hneg hb) haRoot' hbRoot')

end Laguerre
