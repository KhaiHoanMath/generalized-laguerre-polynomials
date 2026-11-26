import Laguerre.RootGap
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A boundary-sign route to the root gap

The arithmetic root gap needs monotonicity of the modulus excess, rather
than the full representing measure.  This file derives that monotonicity
from a continuous holomorphic extension to the closed upper half-plane,
nonnegative imaginary boundary values, and a real limit at infinity.
These analytic hypotheses are kept explicit; their verification for every
Laguerre root branch is a separate task.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter
open scoped Topology

/-- A maximum principle on the upper half-plane with a finite limiting norm
at infinity.  The limit is needed only in the open half-plane. -/
theorem upperHalfPlane_norm_le_of_tendsto {f : ℂ → ℂ} {C : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, ‖f x‖ ≤ C)
    (hinfty : Tendsto (fun z => ‖f z‖)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 C))
    {z : ℂ} (hz : 0 ≤ z.im) : ‖f z‖ ≤ C := by
  by_contra! hbad
  have hzcl : z ∈ closure {z : ℂ | 0 < z.im} := by
    simpa only [Complex.closure_setOfPred_lt_im, Set.mem_ofPred_eq] using hz
  have hevent : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 (closure {z : ℂ | 0 < z.im}),
      ‖f w‖ ≤ ‖f z‖ := by
    have he := hinfty.eventually (ge_mem_nhds hbad)
    rw [eventually_inf_principal] at he ⊢
    filter_upwards [he] with w hw hcl
    have him : 0 ≤ w.im := by
      simpa only [Complex.closure_setOfPred_lt_im, Set.mem_ofPred_eq] using hcl
    rcases eq_or_lt_of_le him with hzero | hpos
    · have hwreal : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using hzero.symm)
      rw [hwreal]
      exact (hboundary w.re).trans hbad.le
    · exact hw hpos
  obtain ⟨w,hwcl,hwmax⟩ := hf.continuousOn.norm.exists_isMaxOn' isClosed_closure hzcl hevent
  have hlarge : C < ‖f w‖ := hbad.trans_le (hwmax hzcl)
  have hwpos : 0 < w.im := by
    have him : 0 ≤ w.im := by
      simpa only [Complex.closure_setOfPred_lt_im, Set.mem_ofPred_eq] using hwcl
    rcases eq_or_lt_of_le him with hzero | hpos
    · have hwreal : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using hzero.symm)
      exact False.elim (hlarge.not_ge (by rw [hwreal]; exact hboundary w.re))
    · exact hpos
  have hconstant := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_im_gt 0).isPreconnected
    (isOpen_lt continuous_const Complex.continuous_im) hf hwpos
    (hwmax.on_subset subset_closure)
  have h0 : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    simp [Complex.closure_setOfPred_lt_im]
  have heq : ‖f 0‖ = ‖f w‖ := hconstant h0
  exact hlarge.not_ge (heq ▸ hboundary 0)

/-- A holomorphic function whose boundary imaginary part is nonnegative
and whose limit at infinity is real has nonnegative imaginary part above
the axis. -/
theorem upperHalfPlane_im_nonneg_of_tendsto_real {f : ℂ → ℂ} {a : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, 0 ≤ (f x).im)
    (hinfty : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (a:ℂ)))
    {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (f z).im := by
  let g : ℂ → ℂ := fun w => Complex.exp (Complex.I * f w)
  have hg : DiffContOnCl ℂ g {z : ℂ | 0 < z.im} := by
    exact ⟨(hf.differentiableOn.const_mul I).cexp,
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)⟩
  have hnorm (w : ℂ) : ‖g w‖ = Real.exp (-(f w).im) := by
    simp [g, Complex.norm_exp, Complex.mul_re]
  have hb (x : ℝ) : ‖g x‖ ≤ 1 := by
    rw [hnorm]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hboundary x))
  have hginfty : Tendsto (fun w => ‖g w‖)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 1) := by
    have h := ((Complex.continuous_exp.tendsto (Complex.I * (a:ℂ))).comp
      (hinfty.const_mul Complex.I)).norm
    simpa [g, Complex.norm_exp, Complex.mul_re] using h
  have h := upperHalfPlane_norm_le_of_tendsto hg hb hginfty hz
  rw [hnorm, Real.exp_le_one_iff] at h
  linarith

/-- The derivative along a real interval of a holomorphic upper-half-plane
map is nonnegative wherever its boundary value is real.  The proof takes
the vertical difference quotient, so no representation theorem is used. -/
theorem real_derivative_nonneg_of_upperHalfPlane {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasDerivAt f d (x:ℂ)) (hx : (f x).im = 0)
    (hupper : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im) : 0 ≤ d.re := by
  have hline : HasDerivAt (fun y : ℝ => (f ((x:ℂ)+(y:ℂ)*I)).im) d.re 0 := by
    have hcomp : HasDerivAt (fun w : ℂ => f ((x:ℂ)+w*I)) (d*I) 0 := by
      simpa only [Function.comp_def, id_eq, one_mul] using! (show HasDerivAt f d ((x:ℂ)+ (0:ℂ)*I) by simpa using hf).comp (0:ℂ) (((hasDerivAt_id (0:ℂ)).mul_const I).const_add (x:ℂ))
    have h := (hcomp.mul_const (-I)).real_of_complex
    simpa [Complex.mul_re, Complex.mul_im] using h
  apply ge_of_tendsto hline.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  have him : 0 < ((x:ℂ)+(y:ℂ)*I).im := by simpa using hy'
  have hnonneg := hupper _ him
  simpa [hx, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hy'.le) hnonneg

/-- Nonnegative boundary imaginary part and a real limit at infinity imply
monotonicity on any positive real interval where the values are real. -/
theorem monotoneOn_of_upperHalfPlane_boundary {f : ℂ → ℂ} {a : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, 0 ≤ (f x).im)
    (hinfty : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (a:ℂ)))
    (hpos : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ f (x:ℂ))
    (hreal : ∀ x : ℝ, 0 < x → (f x).im=0) :
    MonotoneOn (fun x : ℝ => (f x).re) (Ioi 0) := by
  have hupper (z : ℂ) (hz : 0 < z.im) : 0 ≤ (f z).im :=
    upperHalfPlane_im_nonneg_of_tendsto_real hf hboundary hinfty hz.le
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => (f x).re) (deriv f (x:ℂ)).re x :=
    (hpos x hx).hasDerivAt.real_of_complex
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    exact real_derivative_nonneg_of_upperHalfPlane (hpos x hx').hasDerivAt
      (hreal x hx') hupper

/-- The excess of a modulus continuation is monotone from the boundary sign
and its real asymptotic constant. -/
theorem monotone_modulus_excess_of_boundary {q : ℂ → ℂ} {a : ℝ}
    (hq : DiffContOnCl ℂ q {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, 0 ≤ (q x).im)
    (hinfty : Tendsto (fun z => q z-z)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (a:ℂ)))
    (hpos : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ q (x:ℂ))
    (hreal : ∀ x : ℝ, 0 < x → (q x).im=0) :
    MonotoneOn (fun x : ℝ => (q x).re-x) (Ioi 0) := by
  have h := monotoneOn_of_upperHalfPlane_boundary
    (hq.sub differentiable_id.diffContOnCl)
    (fun x => by simpa using hboundary x) hinfty
    (fun x hx => (hpos x hx).sub differentiableAt_id)
    (fun x hx => by simpa using hreal x hx)
  simpa only [Pi.sub_apply, id_eq, Complex.sub_re, Complex.ofReal_re] using h

/-- The Schur-parameter estimate propagates to every `s ≥ 1` from boundary
positivity.  This is a direct route to the geometric input in Theorem 1.1. -/
theorem root_gap_of_modulus_boundary {n : ℕ} {q : ℂ → ℂ} {a : ℝ}
    (hq : DiffContOnCl ℂ q {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, 0 ≤ (q x).im)
    (hinfty : Tendsto (fun z => q z-z)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (a:ℂ)))
    (hpos : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ q (x:ℂ))
    (hreal : ∀ x : ℝ, 0 < x → (q x).im=0)
    {z₀ : ℂ} (hz₀ : (H n (1:ℂ)).IsRoot z₀) (hbase : (q 1).re=‖z₀‖)
    {s : ℝ} (hs : 1 ≤ s) : schurConstant*(n+1) < (q s).re-s+1 := by
  have hm := monotone_modulus_excess_of_boundary hq hboundary hinfty hpos hreal
    (show 1 ∈ Ioi (0:ℝ) by norm_num) (show s ∈ Ioi (0:ℝ) by change 0 < s; linarith) hs
  have hgap := schur_root_gap n hz₀
  norm_num only [Complex.ofReal_one] at hm
  rw [hbase] at hm
  linarith

end Laguerre
