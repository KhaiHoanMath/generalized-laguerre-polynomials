import Laguerre.RootBoundaryFullSign
import Laguerre.RootGapBoundary
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Strict increase of the actual root-modulus excess

The proved boundary sign gives nondecreasing modulus excess. Analyticity
then makes it strictly increasing: equality at two positive parameters
would force constancy on an interval and hence on the positive axis.
The limit at zero is zero, whereas the Hermite limit at infinity is
positive in every degree at least two.

This proves the strict-increase consequence of Theorem 1.3 for every
actual root branch, without assuming a representing measure. It does
not construct the measure or assert its other derivative signs.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

private theorem analytic_strictMono_of_monotone {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (hm : MonotoneOn f (Ioi 0))
    (hn : ¬ ∃ c : ℝ, ∀ x : ℝ, 0 < x → f x = c) :
    StrictMonoOn f (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  apply lt_of_le_of_ne (hm hx hy hxy.le)
  intro heq
  have hloc : f =ᶠ[𝓝 ((x+y)/2)] fun _ => f x := by
    filter_upwards [Ioo_mem_nhds (by linarith : x < (x+y)/2)
      (by linarith : (x+y)/2 < y)] with t ht
    exact le_antisymm ((hm (lt_trans hx ht.1) hy ht.2.le).trans_eq heq.symm)
      (hm hx (lt_trans hx ht.1) ht.1.le)
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_Ioi (0 : ℝ)).isPreconnected (by change 0 < (x+y)/2; linarith) hloc
  exact hn ⟨f x, fun t ht => hall ht⟩

/-- Restriction of a holomorphic modulus excess to the positive axis is
real analytic, including where the underlying root is nonreal. -/
theorem analyticOnNhd_modulus_excess {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane) :
    AnalyticOnNhd ℝ (fun x : ℝ => (q x).re-x) (Ioi 0) := by
  intro x hx
  have hqR : AnalyticAt ℝ (fun t : ℝ => q t) x :=
    (hq x (Complex.ofReal_mem_slitPlane.mpr hx)).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt x)
  have hreal : AnalyticAt ℝ (fun t : ℝ => (q (t : ℂ)).re) x :=
    (Complex.reCLM.analyticAt (q (x : ℂ))).comp (f := fun t : ℝ => q (t : ℂ)) hqR
  exact hreal.sub analyticAt_id

private theorem real_axis_tendsto_slit_infty :
    Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ)
    simpa only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
      tendsto_abs_atTop_atTop
  · apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact Complex.ofReal_mem_slitPlane.mpr hx

private theorem root_upper_extension_zero {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s)) :
    upperRootExtension f 0 = 0 := by
  have hroot := (continuousOn_upperRootExtension hn
    (hf.continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    (fun s hs => hr s (rootUpperHalfPlane_subset_slitPlane hs))).2.2
      0 (by simp [rootClosedUpperHalfPlane])
  rw [H_param_zero, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X] at hroot
  exact eq_zero_of_pow_eq_zero hroot

/-- The excess of every actual holomorphic modulus tends to zero at the
origin along positive real parameters. This includes the singular fiber. -/
theorem modulus_excess_tendsto_zero {n : ℕ} (hn : 0 < n)
    {f g q : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s ≠ 0 ∧ (q s)^2 = f s*g s) :
    Tendsto (fun x : ℝ => (q x).re-x) (𝓝[>] 0) (𝓝 0) := by
  have hsub := rootUpperHalfPlane_subset_slitPlane
  obtain ⟨hcont, _, hsq⟩ := continuousOn_upperModulusExtension hn
    (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (hq.continuousOn.mono hsub) (fun s hs => (hr s (hsub hs)).1)
    (fun s hs => (hr s (hsub hs)).2.1) (fun s hs => (hr s (hsub hs)).2.2.2)
  have hf0 := root_upper_extension_zero hn hf (fun s hs => (hr s hs).1)
  have hq0 : upperRootExtension q 0 = 0 := by
    have hh := hsq 0 (by simp [rootClosedUpperHalfPlane])
    rw [hf0, zero_mul] at hh
    exact eq_zero_of_pow_eq_zero hh
  have hc : Continuous (fun x : ℝ => upperRootExtension q (x : ℂ)) :=
    hcont.comp_continuous Complex.continuous_ofReal (fun x => by simp [rootClosedUpperHalfPlane])
  have hec : Continuous (fun x : ℝ => (upperRootExtension q (x : ℂ)).re-x) :=
    (Complex.continuous_re.comp hc).sub continuous_id
  have hlim : Tendsto (fun x : ℝ => (upperRootExtension q (x : ℂ)).re-x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, hq0, Complex.zero_re, sub_zero] using
      (hec.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he : upperRootExtension q (x : ℂ) = q x :=
    (upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])).symm.trans
      (upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx))
  rw [he]

/-- Every normalized actual root modulus with positive Hermite limit has
strictly increasing excess. The boundary sign is proved internally. -/
theorem strictMonoOn_actual_modulus_excess {n : ℕ} (hn : 2 ≤ n)
    {f g q : ℂ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s ≠ 0 ∧ (q s)^2 = f s*g s)
    (hreal : ∀ x : ℝ, 0 < x → q x = (‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    StrictMonoOn (fun x : ℝ => (q x).re-x) (Ioi 0) := by
  have hn0 : 0 < n := by omega
  have hsub := rootUpperHalfPlane_subset_slitPlane
  obtain ⟨hcont, hext, _⟩ := continuousOn_upperModulusExtension hn0
    (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (hq.continuousOn.mono hsub) (fun s hs => (hr s (hsub hs)).1)
    (fun s hs => (hr s (hsub hs)).2.1) (fun s hs => (hr s (hsub hs)).2.2.2)
  have hboundary : HasNonnegativeUpperBoundary q := by
    refine ⟨upperRootExtension q, hcont, hext, ?_⟩
    intro x
    by_cases hx : 0 < x
    · have he : upperRootExtension q (x : ℂ) = q x :=
        (upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])).symm.trans
          (upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx))
      rw [he, hreal x hx]
      simp
    · exact modulusBoundarySign_of_two_le hn f g q hf hg hq hr hreal x (le_of_not_gt hx)
  have hm := monotone_modulus_excess_of_upper_boundary hq hboundary
    (fun x hx => by rw [hreal x hx]; rfl) hlim
  apply analytic_strictMono_of_monotone (analyticOnNhd_modulus_excess hq) hm
  rintro ⟨c, hc⟩
  have hz := modulus_excess_tendsto_zero hn0 hf hg hq hr
  have hzc : Tendsto (fun x : ℝ => (q x).re-x) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hc x hx).symm
  have hc0 : c = 0 := tendsto_nhds_unique hzc hz
  have hinfty : Tendsto (fun x : ℝ => (q x).re-x) atTop (𝓝 θ) := by
    simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (θ : ℂ)).comp
        (hlim.comp real_axis_tendsto_slit_infty)
  have hconst : Tendsto (fun x : ℝ => (q x).re-x) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hc x hx).symm
  have hcθ : c = θ := tendsto_nhds_unique hconst hinfty
  linarith

/-- Every prescribed root at a positive parameter lies on an actual global
analytic branch whose modulus excess is strictly increasing. This is an
unconditional assertion in every degree at least two. -/
theorem exists_root_branch_strictMono_excess {n : ℕ} (hn : 2 ≤ n)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ : ℂ} (hz₀ : (H n (s₀ : ℂ)).IsRoot z₀) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Complex.slitPlane ∧ f s₀ = z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s)) ∧
      StrictMonoOn (fun s : ℝ => ‖f s‖-s) (Ioi 0) := by
  obtain ⟨w,f,g,q,_,hf,hg,hq,hbase,hr,hreal,hlim,_⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics hs₀ hz₀
  have hθ : 0 < ((n : ℝ)-1)/3+w.im^2/6 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg w.im]
  have hstrict := strictMonoOn_actual_modulus_excess hn hθ hf hg hq hr hreal hlim
  refine ⟨f,hf,hbase,fun s hs => (hr s hs).1,?_⟩
  intro x hx y hy hxy
  have h := hstrict hx hy hxy
  simpa only [hreal x hx,hreal y hy,Complex.ofReal_re] using h

/-- Every continuous choice of an actual root on the positive real axis
has strictly increasing modulus excess. No analytic parametrization or
asymptotic data needs to be supplied by the caller. -/
theorem strictMonoOn_root_modulus_excess {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0 < s → (H n (s : ℂ)).IsRoot (f s)) :
    StrictMonoOn (fun s : ℝ => ‖f s‖-s) (Ioi 0) := by
  have hn0 : 0 < n := by omega
  obtain ⟨g,hg,hbase,hgr,hstrict⟩ :=
    exists_root_branch_strictMono_excess hn (by norm_num : (0 : ℝ) < 1)
      (hr 1 (by norm_num))
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0 : ℝ) → ℂ := fun s => (s.val : ℂ)
  have hp : Continuous p := Complex.continuous_ofReal.comp continuous_subtype_val
  have hmem (s : Ioi (0 : ℝ)) : p s ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr s.property
  have he := continuous_root_branch_unique hn0 hp
    (fun s => isRegularRootParameter_of_mem_slitPlane n (hmem s))
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (hg.continuousOn.comp_continuous hp hmem)
    (fun s => hr s.val s.property) (fun s => hgr (p s) (hmem s))
    (⟨1,by norm_num⟩ : Ioi (0 : ℝ)) hbase.symm
  intro x hx y hy hxy
  have hx' : f x = g x := congr_fun he ⟨x,hx⟩
  have hy' : f y = g y := congr_fun he ⟨y,hy⟩
  change ‖f x‖-x < ‖f y‖-y
  rw [hx',hy']
  exact hstrict hx hy hxy

end Laguerre
