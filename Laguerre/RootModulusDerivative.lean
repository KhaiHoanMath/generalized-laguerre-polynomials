import Laguerre.HarmonicBoundaryDerivative
import Laguerre.RootModulusStrict

/-!
# Strict positivity of the first root-modulus derivative

The excess of an actual root modulus is a nonconstant holomorphic map
with nonnegative imaginary part in the upper half-plane. The open mapping
theorem makes its interior imaginary part positive. The tangent-disk
Poisson estimate then gives a strictly positive first derivative at every
positive real parameter.

This strengthens strict monotonicity to a pointwise derivative statement.
It neither constructs a representing measure nor asserts the signs of
higher derivatives.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter
open scoped Topology

/-- The imaginary part of an actual modulus excess is strictly positive
in the open upper half-plane. Its nonconstancy follows from the already
proved strict increase on the positive axis. -/
theorem actual_modulus_excess_im_pos {n : ℕ} (hn : 2 ≤ n)
    {f g q : ℂ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s ≠ 0 ∧ (q s)^2 = f s*g s)
    (hreal : ∀ x : ℝ, 0 < x → q x = (‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) {z : ℂ} (hz : 0 < z.im) :
    0 < (upperSlitExtension q z-z).im := by
  let E : ℂ → ℂ := fun z => upperSlitExtension q z-z
  have hE : DiffContOnCl ℂ E rootUpperHalfPlane :=
    (diffContOnCl_upperSlitExtension (by omega : 0<n) hf hg hq hr).sub
      differentiable_id.diffContOnCl
  have hb (x : ℝ) : 0 ≤ (E x).im := by
    dsimp [E]
    simp only [sub_zero]
    by_cases hx : 0<x
    · rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx), hreal x hx]
      simp
    · rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
      exact modulusBoundarySign_of_two_le hn f g q hf hg hq hr hreal x (le_of_not_gt hx)
  have hlimE : Tendsto E (cocompact ℂ ⊓ 𝓟 rootUpperHalfPlane) (𝓝 (θ : ℂ)) := by
    apply (hlim.mono_left (inf_le_inf_left _
      (Filter.principal_mono.mpr rootUpperHalfPlane_subset_slitPlane))).congr'
    have hm : ∀ᶠ t in cocompact ℂ ⊓ 𝓟 rootUpperHalfPlane, t∈rootUpperHalfPlane :=
      eventually_inf_principal.mpr (Eventually.of_forall (fun _ ht => ht))
    filter_upwards [hm] with t ht
    exact congrArg (fun w : ℂ => w-t)
      (upperSlitExtension_eqOn q (rootUpperHalfPlane_subset_slitPlane ht)).symm
  have hnon (w : ℂ) (hw : 0 ≤ w.im) : 0 ≤ (E w).im :=
    upperHalfPlane_im_nonneg_of_tendsto_real hE hb hlimE hw
  have hstrict : StrictMonoOn (fun x : ℝ => (E x).re) (Ioi 0) := by
    intro x hx y hy hxy
    have hh := strictMonoOn_actual_modulus_excess hn hθ hf hg hq hr hreal hlim hx hy hxy
    simpa only [E, upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx),
      upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hy),
      sub_re, ofReal_re] using hh
  exact im_pos_of_strictMono_upperHalfPlane hE (fun w hw => hnon w hw.le) hstrict hz

/-- Every actual normalized holomorphic root modulus has a strictly
positive excess derivative at every positive parameter. -/
theorem deriv_actual_modulus_excess_pos {n : ℕ} (hn : 2 ≤ n)
    {f g q : ℂ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s ≠ 0 ∧ (q s)^2 = f s*g s)
    (hreal : ∀ x : ℝ, 0 < x → q x = (‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) {s : ℝ} (hs : 0<s) :
    0 < deriv (fun x : ℝ => (q x).re-x) s := by
  let E : ℂ → ℂ := fun z => upperSlitExtension q z-z
  have hE : DiffContOnCl ℂ E rootUpperHalfPlane :=
    (diffContOnCl_upperSlitExtension (by omega : 0<n) hf hg hq hr).sub
      differentiable_id.diffContOnCl
  have hs' := Complex.ofReal_mem_slitPlane.mpr hs
  have hde := ((analyticOnNhd_upperSlitExtension hq (s : ℂ) hs').differentiableAt.hasDerivAt).sub
    (hasDerivAt_id (s : ℂ))
  have hx : (E s).im=0 := by
    simp [E, upperSlitExtension_eqOn q hs', hreal s hs]
  have hnon (z : ℂ) (hz : 0 ≤ z.im) : 0 ≤ (E z).im := by
    rcases hz.eq_or_lt with hz0 | hzpos
    · have hze : z=(z.re : ℂ) := Complex.ext (by simp) (by simpa using hz0.symm)
      rw [hze]
      dsimp [E]
      simp only [sub_zero]
      by_cases hx : 0<z.re
      · rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx), hreal z.re hx]
        simp
      · rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
        exact modulusBoundarySign_of_two_le hn f g q hf hg hq hr hreal z.re (le_of_not_gt hx)
    · exact (actual_modulus_excess_im_pos hn hθ hf hg hq hr hreal hlim hzpos).le
  have hpos : 0 < (E ((s : ℂ)+I)).im :=
    actual_modulus_excess_im_pos hn hθ hf hg hq hr hreal hlim (by simp)
  have hdpos := real_derivative_pos_of_upperHalfPlane hE hde hx hnon hpos
  have hrealderiv := hde.real_of_complex
  have hevent : (fun x : ℝ => (q x).re-x) =ᶠ[𝓝 s] (fun x : ℝ => (E x).re) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    simp [E, upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx)]
  rw [←(hrealderiv.congr_of_eventuallyEq hevent).deriv] at hdpos
  exact hdpos

/-- Every continuous choice of an actual root has strictly positive
modulus-excess derivative at every positive real parameter. -/
theorem deriv_root_modulus_excess_pos {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s))
    {s : ℝ} (hs : 0<s) : 0 < deriv (fun x : ℝ => ‖f x‖-x) s := by
  obtain ⟨w,g,h,q,_,hg,hh,hq,hbase,hroots,hreal,hlim,_⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics hs (hr s hs)
  have hθ : 0 < ((n : ℝ)-1)/3+w.im^2/6 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg w.im]
  have hpositive := deriv_actual_modulus_excess_pos hn hθ hg hh hq hroots hreal hlim hs
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0 : ℝ) → ℂ := fun x => (x.val : ℂ)
  have hp : Continuous p := Complex.continuous_ofReal.comp continuous_subtype_val
  have hmem (x : Ioi (0 : ℝ)) : p x ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr x.property
  have he := continuous_root_branch_unique (by omega : 0<n) hp
    (fun x => isRegularRootParameter_of_mem_slitPlane n (hmem x))
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (hg.continuousOn.comp_continuous hp hmem)
    (fun x => hr x.val x.property) (fun x => (hroots (p x) (hmem x)).1)
    (⟨s,hs⟩ : Ioi (0 : ℝ)) hbase.symm
  have hevent : (fun x : ℝ => ‖f x‖-x) =ᶠ[𝓝 s] (fun x : ℝ => (q x).re-x) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    have hfg : f x=g x := congr_fun he ⟨x,hx⟩
    rw [hfg,hreal x hx]
    rfl
  exact hevent.deriv_eq.symm ▸ hpositive

end Laguerre
