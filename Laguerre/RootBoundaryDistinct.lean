import Laguerre.RootBoundaryAngleInduction

/-!
# Distinct branches retain distinct singular crossing angles

The resolved polynomial has simple roots. Two actual branches with the
same leading root quotient therefore agree near the singular parameter,
and uniqueness continues that equality through the upper half-plane.
Consequently distinct carried labels have distinct limiting angles in
the zero cluster. This prevents an order exchange at a singular fiber.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- Exponentiating the normalized logarithmic limit gives the limit of
the actual root divided by its principal ramified coordinate. -/
theorem tendsto_crossing_root_quotient {n m : ℕ}
    {F L : ℂ → ℂ} (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    Tendsto (fun s => F s/crossingParameterRoot n m s)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 (Complex.exp l)) := by
  apply hl.cexp.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [normalizedCrossingLog,Complex.exp_sub,he s hs,exp_crossing_log hs]

/-- A prescribed leading crossing root determines the actual upper
root branch uniquely. -/
theorem root_branches_eq_of_crossing_quotient_limit {n m : ℕ} (hm : m<n)
    {F G : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hG : ContinuousOn G rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (G s))
    {w : ℂ}
    (hFl : Tendsto (fun s => F s/crossingParameterRoot n m s)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 w))
    (hGl : Tendsto (fun s => G s/crossingParameterRoot n m s)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 w)) : EqOn F G rootUpperHalfPlane := by
  have hn : 0<n := by omega
  let D := 𝓝[rootUpperHalfPlane] (-(m:ℂ))
  have : NeBot D := by simpa using rootUpperHalfPlane_nhds_neBot (-(m:ℝ))
  let R := crossingParameterRoot n m
  have hR : Tendsto R D (𝓝 (0:ℂ)) := (tendsto_crossingParameterRoot hm).mono_left nhdsWithin_le_nhds
  have hscaled {f : ℂ → ℂ} (hfr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (f s))
      (s : ℂ) (hs : s∈rootUpperHalfPlane) :
      (crossingScaling n m (R s)).IsRoot (f s/R s) := by
    have he := (hfr s hs).eq_zero
    have hr0 := crossingParameterRoot_ne_zero hm hs
    have hmul : R s*(f s/R s)=f s := mul_div_cancel₀ _ hr0
    have he' : (H n ((R s)^(n-m)-(m:ℂ))).eval (R s*(f s/R s))=0 := by
      rw [hmul]
      simpa only [R,crossingParameterRoot_parameter hm] using he
    rw [←crossingScaling_eval] at he'
    exact (mul_eq_zero.mp he').resolve_left (pow_ne_zero _ hr0)
  have hpairF := hR.prodMk_nhds hFl
  have hpairG := hR.prodMk_nhds hGl
  have hcross : (crossingScaling n m 0).IsRoot w := by
    have ht := (analyticAt_crossingScaling_eval n m (0,w)).continuousAt.tendsto.comp hpairF
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hscaled hFr s hs).eq_zero.symm
  obtain ⟨g,hga,hg0,hgr,hgu⟩ := analytic_polynomial_root_branch
    (analyticAt_crossingScaling_eval n m (0,w)) hcross
    (crossingScaling_zero_root_simple hm hcross).2
  have hevent : ∀ᶠ s in D, s∈rootUpperHalfPlane ∧ F s=G s := by
    filter_upwards [hpairF.eventually hgu,hpairG.eventually hgu,self_mem_nhdsWithin]
      with s hFq hGq hs
    refine ⟨hs,?_⟩
    apply (div_left_inj' (crossingParameterRoot_ne_zero hm hs)).mp
    exact (hFq.mp (hscaled hFr s hs)).trans (hGq.mp (hscaled hGr s hs)).symm
  obtain ⟨a,ha,heq⟩ := hevent.exists
  have : PreconnectedSpace rootUpperHalfPlane :=
    Subtype.preconnectedSpace convex_rootUpperHalfPlane.isPreconnected
  have hbranch := continuous_root_branch_unique (A:=rootUpperHalfPlane) hn continuous_subtype_val
    (fun s => isRegularRootParameter_of_im_ne_zero n s.property.ne')
    (continuousOn_iff_continuous_domRestrict.mp hF)
    (continuousOn_iff_continuous_domRestrict.mp hG)
    (fun s => hFr s s.property) (fun s => hGr s s.property) (⟨a,ha⟩:rootUpperHalfPlane) heq
  exact fun s hs => congr_fun hbranch ⟨s,hs⟩

/-- Equal limiting logarithmic angles for crossing roots force equality
of the limiting logarithms: their moduli are fixed by the crossing
polynomial. -/
theorem crossing_logs_eq_of_im_eq {N : ℕ} (hN : 0<N) {c : ℂ} {l k : ℂ}
    (hl : (Complex.exp l)^N=c) (hk : (Complex.exp k)^N=c) (him : l.im=k.im) : l=k := by
  have he : Complex.exp ((N:ℂ)*l)=Complex.exp ((N:ℂ)*k) := by
    rw [Complex.exp_nat_mul,Complex.exp_nat_mul,hl,hk]
  have hre := Complex.re_eq_re_of_cexp_eq_cexp he
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hre
  exact Complex.ext (mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N:ℝ)≠0) hre) him

/-- Distinct actual branches in the zero cluster have distinct limiting
carried angles, so their angular ordering cannot collapse at the crossing. -/
theorem singular_boundary_angles_ne {n m : ℕ} (hm : m<n)
    {F G L M : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hG : ContinuousOn G rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (G s))
    (hLe : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hMe : ∀ s∈rootUpperHalfPlane, Complex.exp (M s)=G s)
    {l k : ℂ}
    (hlpow : (Complex.exp l)^(n-m)=-(crossingConstant n m:ℂ))
    (hkpow : (Complex.exp k)^(n-m)=-(crossingConstant n m:ℂ))
    (hl : Tendsto (normalizedCrossingLog L n m) (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l))
    (hk : Tendsto (normalizedCrossingLog M n m) (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 k))
    (hne : ∃ s∈rootUpperHalfPlane, F s≠G s) : l.im≠k.im := by
  intro him
  have hsame := crossing_logs_eq_of_im_eq (by omega) hlpow hkpow him
  have heq := root_branches_eq_of_crossing_quotient_limit hm hF hG hFr hGr
    (tendsto_crossing_root_quotient hLe hl)
    (by simpa only [hsame] using tendsto_crossing_root_quotient hMe hk)
  obtain ⟨s,hs,hne⟩ := hne
  exact hne (heq hs)

end Laguerre
