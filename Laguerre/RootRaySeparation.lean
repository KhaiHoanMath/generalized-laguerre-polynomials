import Laguerre.Traces
import Laguerre.Annulus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A weighted Wronskian along root rays

The Laguerre differential equation has a real integrating factor after
restriction to a fixed complex ray. Its weighted imaginary Wronskian has
a derivative of one sign on the radial range used in Appendix A.
-/

namespace Laguerre

open Polynomial Complex Set Filter
open scoped Topology ComplexConjugate

/-- The integrating factor for the radial Laguerre equation. -/
noncomputable def rayWeight (A : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  Real.exp (-z.re*r) * r^(-A)

/-- The imaginary Wronskian corrected by the ray angle. -/
noncomputable def rayCurrent (z u v : ℂ) : ℝ :=
  (v*conj u).im-z.im/2*normSq u

theorem rayWeight_pos (A : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < rayWeight A z r := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)

private theorem hasDerivAt_real_part {f : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hf : HasDerivAt f v r) : HasDerivAt (fun x => (f x).re) v.re r := by
  simpa only [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hf

private theorem hasDerivAt_imaginary_part {f : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hf : HasDerivAt f v r) : HasDerivAt (fun x => (f x).im) v.im r := by
  simpa only [Function.comp_def] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hf

/-- Derivative of the real integrating factor on the positive radius axis. -/
theorem hasDerivAt_rayWeight (A : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rayWeight A z) ((-z.re-A/r)*rayWeight A z r) r := by
  have he := ((hasDerivAt_id r).const_mul (-z.re)).exp
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := -A) (Or.inl hr.ne')
  convert! he.mul hp using 1
  dsimp [rayWeight]
  rw [Real.rpow_sub hr, Real.rpow_one]
  field_simp
  ring

/-- Derivative of the corrected current before using the differential equation. -/
theorem hasDerivAt_rayCurrent {f g : ℝ → ℂ} {u v w z : ℂ} {r : ℝ}
    (hf : HasDerivAt f v r) (hg : HasDerivAt g w r) (hu : f r = u) (hv : g r = v) :
    HasDerivAt (fun x => rayCurrent z (f x) (g x))
      ((w*conj u).im-z.im*(v*conj u).re) r := by
  have hfr := hasDerivAt_real_part hf
  have hfi := hasDerivAt_imaginary_part hf
  have hgr := hasDerivAt_real_part hg
  have hgi := hasDerivAt_imaginary_part hg
  have ht := (hgi.mul hfr).sub (hgr.mul hfi)
  have hn := ((hfr.pow 2).add (hfi.pow 2)).const_mul (z.im/2)
  convert! ht.sub hn using 1
  · funext x
    simp only [rayCurrent, mul_im, conj_re, conj_im, normSq_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
    ring
  · rw [hu, hv]
    simp only [mul_im, mul_re, conj_re, conj_im]
    ring

/-- The radial differential equation gives the exact current derivative. -/
theorem rayCurrent_ode_identity {r A N : ℝ} {z u v w : ℂ} (hr : r ≠ 0)
    (hode : (r : ℂ)*w-(z*r+(A : ℂ))*v+(N : ℂ)*z*u=0) :
    (w*conj u).im-z.im*(v*conj u).re =
      (z.re+A/r)*rayCurrent z u v-
        z.im*((N-A/2)/r-z.re/2)*normSq u := by
  have hi := congrArg (fun q : ℂ => (q*conj u).im) hode
  simp only [mul_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im,
    sub_re, sub_im, add_re, add_im, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_im] at hi
  simp only [rayCurrent, mul_im, mul_re, conj_re, conj_im, normSq_apply]
  field_simp
  linear_combination 2*hi

/-- The weighted current has a derivative with the prescribed sign. -/
theorem hasDerivAt_weighted_rayCurrent {f g : ℝ → ℂ} {u v w z : ℂ}
    {r A N : ℝ} (hr : 0 < r) (hf : HasDerivAt f v r) (hg : HasDerivAt g w r)
    (hu : f r = u) (hv : g r = v)
    (hode : (r : ℂ)*w-(z*r+(A : ℂ))*v+(N : ℂ)*z*u=0) :
    HasDerivAt (fun x => rayWeight A z x*rayCurrent z (f x) (g x))
      (-rayWeight A z r*z.im*((N-A/2)/r-z.re/2)*normSq u) r := by
  have hW := (hasDerivAt_rayWeight A z hr).mul (hasDerivAt_rayCurrent (z := z) hf hg hu hv)
  rw [rayCurrent_ode_identity hr.ne' hode, hu, hv] at hW
  convert! hW using 1
  ring

/-- The derivative of a polynomial restricted to an arbitrary complex ray. -/
theorem hasDerivAt_polynomial_ray (P : ℂ[X]) (z : ℂ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval (z*x))
      (z*(derivative P).eval (z*r)) r := by
  have h := (P.hasDerivAt (z*(r : ℂ))).comp (r : ℂ)
    ((hasDerivAt_id (r : ℂ)).const_mul z)
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using! h.comp_ofReal

/-- Laguerre's differential equation after restriction to a complex ray. -/
theorem ode_H_on_ray (n : ℕ) (s : ℝ) (z : ℂ) (r : ℝ) :
    (r : ℂ)*(z^2*(derivative (derivative (H n (s : ℂ)))).eval (z*r))-
      (z*r+((s+n-1 : ℝ) : ℂ))*(z*(derivative (H n (s : ℂ))).eval (z*r))+
      (n : ℂ)*z*(H n (s : ℂ)).eval (z*r)=0 := by
  have h := congrArg (fun Q : ℂ[X] => Q.eval (z*r)) (ode_H n (s : ℂ))
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_zero] at h
  push_cast
  linear_combination z*h

/-- The weighted Wronskian for the actual Laguerre polynomial. -/
noncomputable def laguerreRayWronskian (n : ℕ) (s : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  rayWeight (s+n-1) z r * rayCurrent z ((H n (s : ℂ)).eval (z*r))
    (z*(derivative (H n (s : ℂ))).eval (z*r))

/-- Exact radial derivative identity for the actual Laguerre family. -/
theorem hasDerivAt_laguerreRayWronskian (n : ℕ) (s : ℝ) (z : ℂ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (laguerreRayWronskian n s z)
      (-rayWeight (s+n-1) z r*z.im*
        (((n : ℝ)-(s+n-1)/2)/r-z.re/2)*normSq ((H n (s : ℂ)).eval (z*r))) r := by
  have hfirst := hasDerivAt_polynomial_ray (H n (s : ℂ)) z r
  have hsecond := (hasDerivAt_polynomial_ray (derivative (H n (s : ℂ))) z r).const_mul z
  have hsecond' : HasDerivAt (fun x : ℝ => z*(derivative (H n (s : ℂ))).eval (z*x))
      (z^2*(derivative (derivative (H n (s : ℂ)))).eval (z*r)) r := by
    convert! hsecond using 1
    ring
  exact hasDerivAt_weighted_rayCurrent hr hfirst hsecond' rfl rfl
    (by simpa only [Complex.ofReal_natCast] using ode_H_on_ray n s z r)

/-- Equal endpoint values of a current with derivative `-c |P|²`, for
strictly positive `c`, force the polynomial value to vanish throughout
the interval. -/
theorem vanishing_of_weighted_current {a b : ℝ} (hab : a < b)
    {W c : ℝ → ℝ} {P : ℝ → ℂ} (hW : ContinuousOn W (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt W (-c r*normSq (P r)) r)
    (hc : ∀ r ∈ Ioo a b, 0 < c r) (he : W a = W b) :
    ∀ r ∈ Ioo a b, P r = 0 := by
  have hmono : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hW
    · intro r hr
      rw [interior_Icc] at hr
      exact (hd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hd r hr).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc r hr).le) (normSq_nonneg _)
  have hconstant : ∀ r ∈ Icc a b, W r = W a := by
    intro r hr
    apply le_antisymm
    · exact hmono ⟨le_rfl,hab.le⟩ hr hr.1
    · rw [he]
      exact hmono hr ⟨hab.le,le_rfl⟩ hr.2
  intro r hr
  have hz : HasDerivAt W 0 r := by
    apply (hasDerivAt_const r (W a)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact hconstant t ⟨ht.1.le,ht.2.le⟩
  have hzero := (hd r hr).unique hz
  exact normSq_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (neg_ne_zero.mpr (hc r hr).ne'))

private theorem ray_potential_pos {n : ℕ} {s a b r : ℝ} {z : ℂ}
    (ha : 0 < a) (hr : r ∈ Icc a b)
    (haR : z.re*a < (n : ℝ)+1-s) (hbR : z.re*b < (n : ℝ)+1-s) :
    0 < ((n : ℝ)-(s+n-1)/2)/r-z.re/2 := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hR : z.re*r < (n : ℝ)+1-s := by
    by_cases hz : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left hr.2 hz).trans_lt hbR
    · exact (mul_le_mul_of_nonpos_left hr.1 (le_of_not_ge hz)).trans_lt haR
  apply sub_pos.mpr
  apply (lt_div_iff₀ hr0).mpr
  nlinarith

/-- Two distinct positive radii on an upper-half-plane ray cannot both
be roots when their real parts lie below the radial turning line. -/
theorem no_two_roots_on_upper_ray_of_re_bound (n : ℕ) (s : ℝ) {z : ℂ}
    (hz : 0 < z.im) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (haRoot : (H n (s : ℂ)).IsRoot (z*a))
    (hbRoot : (H n (s : ℂ)).IsRoot (z*b))
    (haR : z.re*a < (n : ℝ)+1-s) (hbR : z.re*b < (n : ℝ)+1-s) : False := by
  let W := laguerreRayWronskian n s z
  let P := fun r : ℝ => (H n (s : ℂ)).eval (z*r)
  let c := fun r : ℝ => rayWeight (s+n-1) z r*z.im*
    (((n : ℝ)-(s+n-1)/2)/r-z.re/2)
  have hW : ContinuousOn W (Icc a b) := by
    intro r hr
    exact (hasDerivAt_laguerreRayWronskian n s z (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hd : ∀ r ∈ Ioo a b, HasDerivAt W (-c r*normSq (P r)) r := by
    intro r hr
    convert! hasDerivAt_laguerreRayWronskian n s z (ha.trans hr.1) using 1
    dsimp [c, P]
    ring
  have hc : ∀ r ∈ Ioo a b, 0 < c r := by
    intro r hr
    exact mul_pos (mul_pos (rayWeight_pos _ _ (ha.trans hr.1)) hz)
      (ray_potential_pos ha ⟨hr.1.le,hr.2.le⟩ haR hbR)
  have he : W a = W b := by
    simp [W, laguerreRayWronskian, rayCurrent, haRoot.eq_zero, hbRoot.eq_zero]
  have hvanish := vanishing_of_weighted_current hab hW hd hc he
  let t := (a+b)/2
  have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
  have ht0 : 0 < t := ha.trans ht.1
  have hP0 : HasDerivAt P 0 t := by
    apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hvanish r hr
  have hroot : (H n (s : ℂ)).IsRoot (z*t) := hvanish t ht
  have hz0 : z ≠ 0 := by intro hez; simp [hez] at hz
  have hzt : z*(t : ℂ) ≠ 0 := mul_ne_zero hz0 (Complex.ofReal_ne_zero.mpr ht0.ne')
  have hsimple := derivative_ne_zero_at_nonzero_root n (s : ℂ) hzt hroot
  exact (mul_ne_zero hz0 hsimple) ((hasDerivAt_polynomial_ray (H n (s : ℂ)) z t).unique hP0)

/-- Every nonreal Laguerre root lies strictly to the left of the turning
line in the radial Wronskian equation, for every real parameter. -/
theorem nonreal_root_re_lt_ray_cutoff (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {x : ℂ}
    (hx : x.im ≠ 0) (hroot : (H n (s : ℂ)).IsRoot x) :
    x.re < (n : ℝ)+1-s := by
  by_cases hs : 0 < s
  · have h := (abs_lt.mp (centered_root_strip n hn s hs hroot)).2
    linarith
  · have hoff : ∀ t : ℝ, 0 ≤ t → x ≠ (t : ℂ) := by
      intro t _ he
      exact hx (by rw [he]; simp)
    have hbound := (annulus_off_nonnegative_axis n hn s hoff hroot).2
    have hre := Complex.re_le_norm x
    linarith

/-- For every real parameter, an upper-half-plane ray contains at most
one Laguerre root. No choice of argument or complex power is required. -/
theorem roots_on_upper_ray_unique (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {z : ℂ}
    (hz : 0 < z.im) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haRoot : (H n (s : ℂ)).IsRoot (z*a))
    (hbRoot : (H n (s : ℂ)).IsRoot (z*b)) : a=b := by
  have haIm : (z*(a : ℂ)).im ≠ 0 := by
    simpa using (mul_ne_zero hz.ne' ha.ne' : z.im*a ≠ 0)
  have hbIm : (z*(b : ℂ)).im ≠ 0 := by
    simpa using (mul_ne_zero hz.ne' hb.ne' : z.im*b ≠ 0)
  have haR : z.re*a < (n : ℝ)+1-s := by
    simpa using nonreal_root_re_lt_ray_cutoff n hn s haIm haRoot
  have hbR : z.re*b < (n : ℝ)+1-s := by
    simpa using nonreal_root_re_lt_ray_cutoff n hn s hbIm hbRoot
  rcases lt_trichotomy a b with h | h | h
  · exact (no_two_roots_on_upper_ray_of_re_bound n s hz ha h haRoot hbRoot haR hbR).elim
  · exact h
  · exact (no_two_roots_on_upper_ray_of_re_bound n s hz hb h hbRoot haRoot hbR haR).elim

/-- Distinct roots never lie on the same nonreal ray, for any real
parameter. This is the ray-separation assertion used in Appendix A. -/
theorem roots_on_nonreal_ray_unique (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haRoot : (H n (s : ℂ)).IsRoot (z*a))
    (hbRoot : (H n (s : ℂ)).IsRoot (z*b)) : a=b := by
  rcases lt_or_gt_of_ne hz with hi | hi
  · have hconj : 0 < (conj z).im := by simpa using neg_pos.mpr hi
    have har : (H n (s : ℂ)).IsRoot (conj z*a) := by
      simpa only [map_H, Complex.conj_ofReal, map_mul] using haRoot.map (f := starRingEnd ℂ)
    have hbr : (H n (s : ℂ)).IsRoot (conj z*b) := by
      simpa only [map_H, Complex.conj_ofReal, map_mul] using hbRoot.map (f := starRingEnd ℂ)
    exact roots_on_upper_ray_unique n hn s hconj ha hb har hbr
  · exact roots_on_upper_ray_unique n hn s hi ha hb haRoot hbRoot

end Laguerre
