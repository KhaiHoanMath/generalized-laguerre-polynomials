import Laguerre.ResidualBoundaryPhases

/-!
# Actual positive residual germs through critical parameters

A nonzero positive limiting root determines analytic root and logarithm
germs even when other roots in the fiber collide. Conjugation and local
uniqueness prove positivity on both real sides, and the canonical
logarithm phase is constant through the crossing.
-/

namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- An analytic germ agreeing with a function in an upper half-neighborhood
provides that function's boundary limits at all nearby real parameters. -/
theorem boundary_limits_near_analytic_germ {A g : ℂ → ℂ} {t : ℝ}
    (hg : AnalyticAt ℂ g (t:ℂ))
    (he : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), A z = g z) :
    ∀ᶠ x : ℝ in 𝓝 t,
      Tendsto A (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 (g (x:ℂ))) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hxball : ∀ᶠ x : ℝ in 𝓝 t, (x:ℂ) ∈ Metric.ball (t:ℂ) ε :=
    (Complex.continuous_ofReal.tendsto t).eventually (Metric.ball_mem_nhds (t:ℂ) hε)
  have hxcont : ∀ᶠ x : ℝ in 𝓝 t, ContinuousAt g (x:ℂ) :=
    (Complex.continuous_ofReal.tendsto t).eventually hg.eventually_continuousAt
  filter_upwards [hxball,hxcont] with x hxb hxc
  apply (hxc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(show ∀ᶠ z in 𝓝 (x:ℂ), z ∈ Metric.ball (t:ℂ) ε from
      Metric.isOpen_ball.mem_nhds hxb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hzb hzu
  exact (hball ⟨hzb,hzu⟩).symm

/-- A positive nonzero boundary root has one actual analytic residual
branch across the parameter, even if the other roots vanish there. Its
canonical logarithm has the same endpoint phase on both neighboring
real sides. No regularity of the whole parameter fiber is assumed. -/
theorem exists_positive_residual_crossing_germ {n : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    {t r : ℝ} (hr : 0 < r) (hwr : (H n (t:ℂ)).IsRoot (r:ℂ))
    (hlim : Tendsto F (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r:ℂ))) :
    ∃ g B : ℂ → ℂ, AnalyticAt ℂ g (t:ℂ) ∧ AnalyticAt ℂ B (t:ℂ) ∧
      g (t:ℂ) = (r:ℂ) ∧ Complex.exp (B (t:ℂ)) = (r:ℂ) ∧
      (∀ᶠ z in 𝓝 (t:ℂ), (H n z).IsRoot (g z) ∧ Complex.exp (B z) = g z) ∧
      (∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), F z = g z ∧ upperStripRootLog F z = B z) ∧
      ((B (t:ℂ)).im = 0 ∨ (B (t:ℂ)).im = 2*Real.pi) ∧
      ∀ᶠ x : ℝ in 𝓝 t, (g (x:ℂ)).im = 0 ∧ 0 < (g (x:ℂ)).re ∧
        (B (x:ℂ)).im = (B (t:ℂ)).im ∧
        Tendsto F (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 (g (x:ℂ))) ∧
        Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 (B (x:ℂ))) := by
  have hr0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨g,hga,hgt,hgr,hgu⟩ := analytic_root_branch_of_simple hwr
    (derivative_ne_zero_at_nonzero_root n (t:ℂ) hr0 hwr)
  have hpair : Tendsto (fun z : ℂ => (z,F z))
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ((t:ℂ),(r:ℂ))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
  have hFg : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ), F z = g z := by
    filter_upwards [hpair.eventually hgu,self_mem_nhdsWithin] with z hz hzu
    exact hz.mp (hroot z hzu)
  obtain ⟨hLF,hLFe⟩ := upperStripRootLog_spec hF hroot
  have hLe : ∀ᶠ z in 𝓝[upperParameterPlane] (t:ℂ),
      Complex.exp (upperStripRootLog F z) = g z := by
    filter_upwards [hFg,self_mem_nhdsWithin] with z hz hzu
    exact (hLFe z hzu).1.trans hz
  obtain ⟨B,hBa,hBt,hBe,hLB⟩ := exists_boundary_analytic_log_germ
    hLF.continuousOn hga (hgt ▸ hr0) hLe
  have hBroot : Complex.exp (B (t:ℂ)) = (r:ℂ) := hBt.trans hgt
  have hBlim : Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (t:ℂ))
      (𝓝 (B (t:ℂ))) :=
    (hBa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hLB.mono (fun _ hz => hz.symm))
  have hBbounds := upperStripRootLog_boundary_im_bounds hF hroot hBlim
  have hBphase := im_eq_zero_or_two_pi_of_exp_positive hr hBroot hBbounds.1 hBbounds.2
  have hgc : ContinuousAt (fun x : ℝ => g (x:ℂ)) t :=
    hga.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hconj : Tendsto (fun x : ℝ => ((x:ℂ),starRingEnd ℂ (g (x:ℂ))))
      (𝓝 t) (𝓝 ((t:ℂ),(r:ℂ))) := by
    simpa only [Function.comp_def,hgt,Complex.conj_ofReal] using!
      (Complex.continuous_ofReal.continuousAt.prodMk
        (Complex.continuous_conj.continuousAt.comp hgc)).tendsto
  have hpositive : ∀ᶠ x : ℝ in 𝓝 t, 0 < (g (x:ℂ)).re :=
    (Complex.continuous_re.continuousAt.comp hgc).tendsto.eventually
      (Ioi_mem_nhds (by simpa only [Function.comp_def,hgt,Complex.ofReal_re] using hr))
  have hgpositive : ∀ᶠ x : ℝ in 𝓝 t, (g (x:ℂ)).im = 0 ∧ 0 < (g (x:ℂ)).re := by
    filter_upwards [(Complex.continuous_ofReal.tendsto t).eventually hgr,
      hconj.eventually hgu,hpositive] with x hxr hxu hxp
    refine ⟨Complex.conj_eq_iff_im.mp (hxu.mp (conjugate_root_of_real_parameter hxr)),hxp⟩
  have hFnear := boundary_limits_near_analytic_germ hga hFg
  have hLnear := boundary_limits_near_analytic_germ hBa hLB
  have hclose : ∀ᶠ x : ℝ in 𝓝 t,
      |(B (x:ℂ)).im-(B (t:ℂ)).im| < Real.pi := by
    have hc : ContinuousAt (fun x : ℝ => (B (x:ℂ)).im) t :=
      Complex.continuous_im.continuousAt.comp
        (hBa.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact hc.tendsto.eventually (Metric.ball_mem_nhds _ Real.pi_pos)
  refine ⟨g,B,hga,hBa,hgt,hBroot,?_,?_,hBphase,?_⟩
  · filter_upwards [hgr,hBe] with z hzr hze
    exact ⟨hzr,hze⟩
  · filter_upwards [hFg,hLB] with z hz hLz
    exact ⟨hz,hLz⟩
  · filter_upwards [hgpositive,hFnear,hLnear,hclose,
      (Complex.continuous_ofReal.tendsto t).eventually hBe] with x hxp hFx hLx hcx hBx
    refine ⟨hxp.1,hxp.2,?_,hFx,hLx⟩
    have hreal : g (x:ℂ) = ((g (x:ℂ)).re:ℂ) := by apply Complex.ext <;> simp [hxp.1]
    have hbounds := upperStripRootLog_boundary_im_bounds hF hroot hLx
    have hphase := im_eq_zero_or_two_pi_of_exp_positive hxp.2 (hBx.trans hreal)
      hbounds.1 hbounds.2
    rcases hphase with hz0 | hz2 <;> rcases hBphase with ht0 | ht2
    · rw [hz0,ht0]
    · rw [hz0,ht2] at hcx
      rw [zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hcx
      linarith [Real.pi_pos]
    · rw [hz2,ht0,sub_zero,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hcx
      linarith [Real.pi_pos]
    · rw [hz2,ht2]

end Laguerre
