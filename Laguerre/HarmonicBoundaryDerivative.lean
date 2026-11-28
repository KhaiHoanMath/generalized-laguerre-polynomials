import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A quantitative positive boundary derivative from Poisson's formula

A nonnegative harmonic function on a disk has the standard lower
Harnack bound. On the unit disk tangent to the real axis at `x`, this
bounds its vertical quotient below by half its value at `x+I`.
Consequently an analytic upper-half-plane map with positive interior
imaginary part and real boundary value has strictly positive real
derivative. No representing-measure theorem is used.
-/

noncomputable section
namespace Laguerre
open Complex InnerProductSpace Metric Real Set Filter
open scoped Topology

/-- A nonconstant analytic map with nonnegative imaginary part has
strictly positive imaginary part throughout the upper half-plane. -/
theorem im_pos_of_nonconstant_upperHalfPlane {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.im})
    (hnon : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hconst : ¬ ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → f z=c)
    {z : ℂ} (hz : 0 < z.im) : 0 < (f z).im := by
  have hopen := (hf.is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected).resolve_left hconst
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have himage := hopen _ (Subset.refl _) hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp himage (f z) ⟨z, hz, rfl⟩
  apply lt_of_le_of_ne (hnon z hz)
  intro he
  have hmem : f z-(ε/2 : ℝ)*I ∈ ball (f z) ε := by
    rw [mem_ball_iff_norm]
    have hh : f z-(ε/2 : ℝ)*I-f z = -((ε/2 : ℝ)*I) := by ring
    rw [hh, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨w, hw, hwe⟩ := hball hmem
  have hn := hnon w hw
  rw [hwe] at hn
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_im, I_re,
    mul_one, mul_zero, add_zero] at hn
  linarith

/-- Strict increase of the real boundary values certifies the nonconstant
case of the open mapping theorem, without an explicit nonconstancy input. -/
theorem im_pos_of_strictMono_upperHalfPlane {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0<z.im})
    (hnon : ∀ z : ℂ, 0<z.im → 0≤(f z).im)
    (hm : StrictMonoOn (fun x : ℝ => (f x).re) (Ioi 0))
    {z : ℂ} (hz : 0<z.im) : 0<(f z).im := by
  apply im_pos_of_nonconstant_upperHalfPlane
    (hf.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)) hnon
    ?_ hz
  rintro ⟨c,hc⟩
  have he : EqOn f (fun _ => c) {z : ℂ | 0<z.im} := fun w hw => hc w hw
  have hecl := he.of_subset_closure hf.continuousOn continuousOn_const
    subset_closure (Subset.refl _)
  have he1 := congrArg Complex.re (hecl (show (1 : ℂ) ∈ closure {z : ℂ | 0<z.im} by
    simp [Complex.closure_setOfPred_lt_im]))
  have he2 := congrArg Complex.re (hecl (show (2 : ℂ) ∈ closure {z : ℂ | 0<z.im} by
    simp [Complex.closure_setOfPred_lt_im]))
  have hstrict := hm (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num : (1 : ℝ)<2)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat] at hstrict
  rw [he1,he2] at hstrict
  exact (lt_irrefl _) hstrict

/-- The lower Harnack estimate, obtained directly from the pinned
Poisson formula and the pointwise lower bound for its kernel. -/
theorem harmonic_lower_harnack {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : HarmonicContOnCl u (ball c R))
    (hnon : ∀ z ∈ sphere c R, 0 ≤ u z) (hw : w ∈ ball c R) :
    ((R-‖w-c‖)/(R+‖w-c‖))*u c ≤ u w := by
  have hu' : HarmonicContOnCl u (ball c |R|) := by simpa [abs_of_pos hR] using hu
  have hci : CircleIntegrable u c R :=
    (hu'.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable'
  have hk : ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (sphere c |R|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)
  have h := circleAverage_mono
    (hci.const_smul (a := (R-‖w-c‖)/(R+‖w-c‖))) (hci.continuousOn_smul hk)
    (fun z hz => mul_le_mul_of_nonneg_right
      (le_re_herglotzRieszKernel (by simpa [abs_of_pos hR] using hz) hw)
      (hnon z (by simpa [abs_of_pos hR] using hz)))
  have hpoisson := hu.circleAverage_re_herglotzRieszKernel_smul hw
  change circleAverage ((Complex.re ∘ herglotzRieszKernel c w)*u) c R=u w at hpoisson
  simpa only [circleAverage_smul, smul_eq_mul, hu'.circleAverage_eq, hpoisson] using h

private theorem tangent_unit_ball_subset (x : ℝ) :
    ball ((x : ℂ)+I) 1 ⊆ {z : ℂ | 0 < z.im} := by
  intro z hz
  have hdist : ‖z-((x : ℂ)+I)‖ < 1 := mem_ball_iff_norm.mp hz
  have him := (abs_le.mp (Complex.abs_im_le_norm (z-((x : ℂ)+I)))).1
  simp only [sub_im, add_im, ofReal_im, I_im, zero_add] at him
  change 0<z.im
  linarith

/-- A quantitative boundary derivative bound: the real derivative is
at least half the interior imaginary value at vertical distance one. -/
theorem real_derivative_ge_half_im_of_upperHalfPlane
    {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hderiv : HasDerivAt f d (x : ℂ)) (hx : (f x).im=0)
    (hnon : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (f z).im) :
    (f ((x : ℂ)+I)).im/2 ≤ d.re := by
  let c : ℂ := (x : ℂ)+I
  have hball := hf.mono (tangent_unit_ball_subset x)
  have hU : HarmonicContOnCl (fun z => (f z).im) (ball c 1) := by
    refine ⟨?_, Complex.continuous_im.comp_continuousOn hball.continuousOn⟩
    intro z hz
    exact (hball.differentiableOn.analyticOnNhd isOpen_ball z hz).harmonicAt_im
  have hpositive : 0 ≤ (f c).im := hnon c (by simp [c])
  have hline : HasDerivAt (fun y : ℝ => (f ((x : ℂ)+(y : ℂ)*I)).im) d.re 0 := by
    have hcomp : HasDerivAt (fun w : ℂ => f ((x : ℂ)+w*I)) (d*I) 0 := by
      simpa only [Function.comp_def, id_eq, one_mul] using!
        (show HasDerivAt f d ((x : ℂ)+(0 : ℂ)*I) by simpa using hderiv).comp
          (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).mul_const I).const_add (x : ℂ))
    have h := (hcomp.mul_const (-I)).real_of_complex
    simpa [Complex.mul_re, Complex.mul_im] using h
  apply ge_of_tendsto hline.tendsto_slope_zero_right
  have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, y<1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))
  filter_upwards [self_mem_nhdsWithin, hsmall]
    with y hy hy1
  have hy0 : 0 < y := hy
  have hynorm : ‖((x : ℂ)+(y : ℂ)*I)-c‖ = 1-y := by
    have he : ((x : ℂ)+(y : ℂ)*I)-c = ((y-1 : ℝ) : ℂ)*I := by
      dsimp [c]
      push_cast
      ring
    rw [he, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : y-1<0)]
    ring
  have hw : (x : ℂ)+(y : ℂ)*I ∈ ball c 1 := by
    rw [mem_ball_iff_norm, hynorm]
    linarith
  have hnoncircle : ∀ z ∈ sphere c 1, 0 ≤ (f z).im := by
    intro z hz
    apply hnon
    have hnorm : ‖z-c‖=1 := mem_sphere_iff_norm.mp hz
    have him := (abs_le.mp (Complex.abs_im_le_norm (z-c))).1
    simp only [sub_im, c, add_im, ofReal_im, I_im, zero_add] at him
    linarith
  have hh := harmonic_lower_harnack (by norm_num : (0 : ℝ)<1) hU hnoncircle hw
  rw [hynorm] at hh
  have hfactor : y/2 ≤ (1-(1-y))/(1+(1-y)) := by
    apply (le_div_iff₀ (by linarith : 0 < 1+(1-y))).mpr
    nlinarith
  have hbound : y*((f c).im/2) ≤ (f ((x : ℂ)+(y : ℂ)*I)).im := by
    have hm := mul_le_mul_of_nonneg_right hfactor hpositive
    nlinarith [hh]
  have hquot : (f c).im/2 ≤ y⁻¹*(f ((x : ℂ)+(y : ℂ)*I)).im := by
    have hh' := (le_div_iff₀ hy0).mpr (by simpa [mul_comm] using hbound)
    simpa only [div_eq_mul_inv, mul_comm] using hh'
  simpa [hx, smul_eq_mul, c] using hquot

/-- Strict positivity at one interior point makes the boundary
derivative strictly positive. -/
theorem real_derivative_pos_of_upperHalfPlane
    {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hderiv : HasDerivAt f d (x : ℂ)) (hx : (f x).im=0)
    (hnon : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (f z).im)
    (hpos : 0 < (f ((x : ℂ)+I)).im) : 0 < d.re :=
  (half_pos hpos).trans_le (real_derivative_ge_half_im_of_upperHalfPlane hf hderiv hx hnon)

end Laguerre
