import Laguerre.RootBoundaryLimits

/-!
# Boundary limits and analytic germs of root logarithms

A continuous logarithm has a finite boundary value whenever its exponential
has a nonzero limiting value. At a regular real parameter, simple-root
continuation then extends both the actual root branch and its logarithm
across the boundary.
-/

namespace Laguerre
open Set Filter Complex
open scoped Topology

/-- A continuous logarithm has a finite boundary value whenever its
exponential has a nonzero boundary value. The connected upper half-disc
fixes the logarithm sheet; no argument boundedness is assumed. -/
theorem exists_boundary_log_limit {F L : ℂ → ℂ} {t : ℝ} {w : ℂ}
    (hL : ContinuousOn L upperParameterPlane)
    (hExp : ∀ z ∈ upperParameterPlane, Complex.exp (L z) = F z)
    (hF : Tendsto F (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 w)) (hw : w ≠ 0) :
    ∃ ℓ : ℂ, Complex.exp ℓ = w ∧
      Tendsto L (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ℓ) := by
  have hFc : ContinuousOn F upperParameterPlane := by
    apply (Complex.continuous_exp.comp_continuousOn hL).congr
    intro z hz
    exact (hExp z hz).symm
  have hratio : Tendsto (fun z => F z / w)
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (1:ℂ)) := by
    simpa only [div_self hw] using hF.div_const w
  have hnear : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), F z / w ∈ Complex.slitPlane :=
    hratio.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let U : Set ℂ := Metric.ball (t:ℂ) ε ∩ upperParameterPlane
  let a : ℂ := (t:ℂ) + (ε/2:ℝ)*Complex.I
  have haim : a ∈ upperParameterPlane := by
    change 0 < a.im
    simp [a]
    linarith
  have haball : a ∈ Metric.ball (t:ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [a]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have ha : a ∈ U := ⟨haball,haim⟩
  have hUc : IsPreconnected U := ((convex_ball (t:ℂ) ε).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  let K : ℂ → ℂ := fun z => Complex.log (F z / w)
  let D : ℂ → ℂ := fun z => L z - K z
  have hKc : ContinuousOn K U :=
    ((hFc.mono inter_subset_right).div_const w).clog (fun z hz => hball hz)
  have hDc : ContinuousOn D U := (hL.mono inter_subset_right).sub hKc
  have hDe (z : ℂ) (hz : z ∈ U) : Complex.exp (D z) = w := by
    dsimp [D,K]
    rw [Complex.exp_sub, hExp z hz.2,
      Complex.exp_log (Complex.slitPlane_ne_zero (hball hz))]
    have hFz : F z ≠ 0 := by rw [← hExp z hz.2]; exact Complex.exp_ne_zero _
    field_simp
  have hconstant (z : ℂ) (hz : z ∈ U) : D z = D a := by
    exact Complex.isCoveringMap_exp.constOn_of_comp hUc hDc
      (fun z hz v hv => Subtype.ext ((hDe z hz).trans (hDe v hv).symm)) hz ha
  have hKlim : Tendsto K (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.log_one] using hratio.clog (by simp)
  refine ⟨D a,hDe a ha,?_⟩
  have hmodel : Tendsto (fun z => K z + D a)
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (D a)) := by
    simpa using hKlim.add_const (D a)
  apply hmodel.congr'
  filter_upwards [(show ∀ᶠ z in 𝓝 (t:ℂ), z ∈ Metric.ball (t:ℂ) ε from
      Metric.ball_mem_nhds (t:ℂ) hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hzb hzu
  have he := hconstant z ⟨hzb,hzu⟩
  dsimp [D] at he
  linear_combination -he

/-- Actual root logarithms extend continuously to every regular real
parameter from the upper half-plane. -/
theorem exists_regular_boundary_root_log_limit {n : ℕ} (hn : 0 < n)
    {F L : ℂ → ℂ} (hL : ContinuousOn L upperParameterPlane)
    (hExp : ∀ z ∈ upperParameterPlane, Complex.exp (L z) = F z)
    (hroot : ∀ z ∈ upperParameterPlane, (H n z).IsRoot (F z))
    {t : ℝ} (ht : IsRegularRootParameter n (t:ℂ)) :
    ∃ ℓ : ℂ, (H n (t:ℂ)).IsRoot (Complex.exp ℓ) ∧
      Tendsto L (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ℓ) := by
  have hFc : ContinuousOn F upperParameterPlane := by
    apply (Complex.continuous_exp.comp_continuousOn hL).congr
    intro z hz
    exact (hExp z hz).symm
  obtain ⟨w,hwr,hFw⟩ := exists_upper_boundary_root_limit hn hFc hroot t
  have hw := root_ne_zero_of_regular_parameter ht hwr
  obtain ⟨ℓ,hℓ,hLℓ⟩ := exists_boundary_log_limit hL hExp hFw hw
  exact ⟨ℓ,hℓ ▸ hwr,hLℓ⟩

/-- A continuous logarithm of a holomorphic germ with nonzero central value
extends holomorphically from an upper half-neighborhood. -/
theorem exists_boundary_analytic_log_germ {L g : ℂ → ℂ} {t : ℝ}
    (hL : ContinuousOn L upperParameterPlane) (hg : AnalyticAt ℂ g (t:ℂ))
    (hg0 : g (t:ℂ) ≠ 0)
    (hExp : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), Complex.exp (L z) = g z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (t:ℂ) ∧ Complex.exp (G (t:ℂ)) = g (t:ℂ) ∧
      (∀ᶠ z in 𝓝 (t:ℂ), Complex.exp (G z) = g z) ∧
      ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), L z = G z := by
  have hlim : Tendsto (fun z => Complex.exp (L z))
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (g (t:ℂ))) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hExp.mono (fun _ hz => hz.symm))
  obtain ⟨c,hc,hLc⟩ := exists_boundary_log_limit hL (fun _ _ => rfl) hlim hg0
  let G : ℂ → ℂ := fun z => c + Complex.log (g z / g (t:ℂ))
  have hGa : AnalyticAt ℂ G (t:ℂ) :=
    analyticAt_const.add (hg.div_const.clog (by simp [hg0]))
  have hGt : Complex.exp (G (t:ℂ)) = g (t:ℂ) := by
    simpa only [G,div_self hg0,Complex.log_one,add_zero] using hc
  have hGe : ∀ᶠ z in 𝓝 (t:ℂ), Complex.exp (G z) = g z := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with z hz
    dsimp [G]
    rw [Complex.exp_add,hc,Complex.exp_log (div_ne_zero hz hg0)]
    exact mul_div_cancel₀ _ hg0
  refine ⟨G,hGa,hGt,hGe,?_⟩
  have hdiff : Tendsto (fun z => L z-c)
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [sub_self] using hLc.sub_const c
  have him : Tendsto (fun z => (L z-c).im)
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp hdiff
  have hstrip : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ),
      -Real.pi < (L z-c).im ∧ (L z-c).im < Real.pi :=
    him.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  filter_upwards [hExp,hstrip] with z hz hzi
  have hratio : g z / g (t:ℂ) = Complex.exp (L z-c) := by
    rw [Complex.exp_sub,hz,hc]
  dsimp [G]
  rw [hratio,Complex.log_exp hzi.1 hzi.2.le]
  abel

/-- Actual root logarithms have holomorphic extensions at every regular
real parameter, with the root equation valid on a full complex neighborhood. -/
theorem exists_regular_boundary_root_log_germ {n : ℕ} (hn : 0 < n)
    {F L : ℂ → ℂ} (hL : ContinuousOn L upperParameterPlane)
    (hExp : ∀ z ∈ upperParameterPlane, Complex.exp (L z) = F z)
    (hroot : ∀ z ∈ upperParameterPlane, (H n z).IsRoot (F z))
    {t : ℝ} (ht : IsRegularRootParameter n (t:ℂ)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (t:ℂ) ∧
      (∀ᶠ z in 𝓝 (t:ℂ), (H n z).IsRoot (Complex.exp (G z))) ∧
      ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), L z = G z := by
  have hFc : ContinuousOn F upperParameterPlane := by
    apply (Complex.continuous_exp.comp_continuousOn hL).congr
    intro z hz
    exact (hExp z hz).symm
  obtain ⟨w,hwr,hFw⟩ := exists_upper_boundary_root_limit hn hFc hroot t
  have hw := root_ne_zero_of_regular_parameter ht hwr
  obtain ⟨g,hga,hgt,hgr,hgu⟩ := analytic_root_branch_of_simple hwr
    (derivative_ne_zero_at_nonzero_root n (t:ℂ) hw hwr)
  have hpair : Tendsto (fun z : ℂ => (z,F z))
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ((t:ℂ),w)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hFw
  have hE : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), Complex.exp (L z) = g z := by
    filter_upwards [hpair.eventually hgu,self_mem_nhdsWithin] with z hz hzu
    exact (hExp z hzu).trans (hz.mp (hroot z hzu))
  obtain ⟨G,hGa,_,hGe,hLG⟩ := exists_boundary_analytic_log_germ hL
    hga (hgt ▸ hw) hE
  refine ⟨G,hGa,?_,hLG⟩
  filter_upwards [hgr,hGe] with z hzr hze
  rwa [hze]

end Laguerre
