import Laguerre.RootBoundaryCrossing

/-!
# Matching prescribed branches with the singular germs

The complete local root system identifies every global branch approaching
zero at `-m` with one of the ramified implicit germs. The identification
holds on a whole upper half-disk, not just on a selected path. Residual
germs are excluded by their nonzero boundary limits.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology Classical

/-- The principal ramified coordinate at the singular parameter `-m`. -/
def crossingParameterRoot (n m : ℕ) (s : ℂ) : ℂ :=
  (s+(m:ℂ)) ^ ((n-m:ℕ):ℂ)⁻¹

/-- Undoing the principal ramified coordinate gives the original parameter. -/
theorem crossingParameterRoot_pow {n m : ℕ} (hm : m<n) (s : ℂ) :
    (crossingParameterRoot n m s)^(n-m)=s+(m:ℂ) :=
  Complex.cpow_nat_inv_pow _ (by omega)

theorem crossingParameterRoot_parameter {n m : ℕ} (hm : m<n) (s : ℂ) :
    (crossingParameterRoot n m s)^(n-m)-(m:ℂ)=s := by
  rw [crossingParameterRoot_pow hm]
  ring

/-- The ramified coordinate is continuous above the real parameter axis. -/
theorem continuousOn_crossingParameterRoot (n m : ℕ) :
    ContinuousOn (crossingParameterRoot n m) rootUpperHalfPlane := by
  intro s hs
  have hslit : s+(m:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa using hs.ne'
  exact ((continuousAt_id.add_const (m:ℂ)).cpow continuousAt_const hslit).continuousWithinAt

/-- The positive real exponent makes the ramified coordinate tend to
zero along every complex approach to the singular parameter. -/
theorem tendsto_crossingParameterRoot {n m : ℕ} (hm : m<n) :
    Tendsto (crossingParameterRoot n m) (𝓝 (-(m:ℂ))) (𝓝 0) := by
  have hN : n-m≠0 := by omega
  have hNreal : (0:ℝ)<((n-m:ℕ):ℝ) := by exact_mod_cast (show 0<n-m by omega)
  have hexp : 0<(((n-m:ℕ):ℂ)⁻¹).re := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.ofReal_re]
    positivity
  have hc := Complex.continuousAt_cpow_const_of_re_pos (z := (0:ℂ))
    (w := ((n-m:ℕ):ℂ)⁻¹) (Or.inl (by simp)) hexp
  have ht : Tendsto (fun s : ℂ => s+(m:ℂ)) (𝓝 (-(m:ℂ))) (𝓝 0) := by
    simpa using! (continuous_id.add_const (m:ℂ)).tendsto (-(m:ℂ))
  simpa only [crossingParameterRoot,Complex.zero_cpow
    (inv_ne_zero (Nat.cast_ne_zero.mpr hN))] using! hc.tendsto.comp ht

/-- The ramified coordinate does not vanish above the real axis. -/
theorem crossingParameterRoot_ne_zero {n m : ℕ} (hm : m<n) {s : ℂ}
    (hs : s∈rootUpperHalfPlane) : crossingParameterRoot n m s≠0 := by
  intro he
  have hp := crossingParameterRoot_pow hm s
  rw [he,zero_pow (by omega : n-m≠0)] at hp
  have him := congrArg Complex.im hp
  simp only [Complex.zero_im,Complex.add_im,Complex.natCast_im,add_zero] at him
  exact hs.ne' him.symm

/-- Every prescribed actual branch tending to the zero cluster matches
one of the analytic ramified germs on a full upper half-disk. -/
theorem exists_singular_root_branch_matching {n m : ℕ} (hm : m<n)
    {F : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hzero : Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 0)) :
    ∃ w : ℂ, ∃ f : ℂ → ℂ, ∃ ε : ℝ, 0<ε ∧
      w^(n-m)=-(crossingConstant n m:ℂ) ∧ AnalyticAt ℂ f 0 ∧ f 0=w ∧
      EqOn F (fun s => crossingParameterRoot n m s*f (crossingParameterRoot n m s))
        (Metric.ball (-(m:ℂ)) ε ∩ rootUpperHalfPlane) := by
  have hn : 0<n := by omega
  obtain ⟨w,f,z,g,hwi,hzi,hw,hg,hcomplete⟩ := exists_complete_singular_root_germs hm
  let R := crossingParameterRoot n m
  let L := 𝓝[rootUpperHalfPlane] (-(m:ℂ))
  have hRt : Tendsto R L (𝓝 (0:ℂ)) :=
    (tendsto_crossingParameterRoot hm).mono_left nhdsWithin_le_nhds
  have hRpunct : Tendsto R L (𝓝[≠] (0:ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hRt,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact crossingParameterRoot_ne_zero hm hs
  have hfa : ∀ᶠ ρ in 𝓝 (0:ℂ), ∀ i, AnalyticAt ℂ (f i) ρ :=
    Filter.eventually_all.mpr (fun i => (hw i).2.1.eventually_analyticAt)
  have hga : ∀ᶠ ρ in 𝓝 (0:ℂ), ∀ j, AnalyticAt ℂ (g j) ρ :=
    Filter.eventually_all.mpr (fun j => (hg j).1.eventually_analyticAt)
  have hall := (hRpunct.eventually hcomplete).and ((hRt.eventually hfa).and (hRt.eventually hga))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hall
  let V := Metric.ball (-(m:ℂ)) ε∩rootUpperHalfPlane
  have hV : IsPreconnected V := ((convex_ball (-(m:ℂ)) ε).inter
    convex_rootUpperHalfPlane).isPreconnected
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV
  have hRcont : ContinuousOn R V := (continuousOn_crossingParameterRoot n m).mono inter_subset_right
  have hfc (i : Fin (n-m)) : ContinuousOn (fun s => R s*f i (R s)) V := by
    apply hRcont.mul
    intro s hs
    exact (hball hs).2.1 i |>.continuousAt.comp_continuousWithinAt (hRcont s hs)
  have hgc (j : Fin m) : ContinuousOn (fun s => g j (R s)) V := by
    intro s hs
    exact (hball hs).2.2 j |>.continuousAt.comp_continuousWithinAt (hRcont s hs)
  have hfr (i : Fin (n-m)) (s : ℂ) (hs : s∈V) : (H n s).IsRoot (R s*f i (R s)) := by
    simpa only [R,crossingParameterRoot_parameter hm] using (hball hs).1.1 i
  have hgr (j : Fin m) (s : ℂ) (hs : s∈V) : (H n s).IsRoot (g j (R s)) := by
    simpa only [R,crossingParameterRoot_parameter hm] using (hball hs).1.2.1 j
  let a : ℂ := -(m:ℂ)+(ε/2:ℝ)*Complex.I
  have ha : a∈V := by
    constructor
    · change dist a (-(m:ℂ))<ε
      rw [dist_eq_norm]
      dsimp [a]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/2)]
      linarith
    · change 0<a.im
      simp [a]
      positivity
  have hmatch : (∃ i, F a=R a*f i (R a)) ∨ ∃ j, F a=g j (R a) := by
    apply ((hball ha).1.2.2.2 (F a)).mp
    simpa only [R,crossingParameterRoot_parameter hm] using hFr a ha.2
  have heqbranch (G : ℂ → ℂ) (hc : ContinuousOn G V)
      (hr : ∀ s∈V, (H n s).IsRoot (G s)) (he : F a=G a) : EqOn F G V := by
    have heq := continuous_root_branch_unique (A := V) hn continuous_subtype_val
      (fun s => isRegularRootParameter_of_im_ne_zero n s.property.2.ne')
      (continuousOn_iff_continuous_domRestrict.mp (hF.mono inter_subset_right))
      (continuousOn_iff_continuous_domRestrict.mp hc)
      (fun s => hFr s s.property.2) (fun s => hr s s.property) (⟨a,ha⟩ : V) he
    exact fun s hs => congr_fun heq ⟨s,hs⟩
  have hVevent : ∀ᶠ s in L, s∈V := by
    filter_upwards [(show ∀ᶠ s in 𝓝 (-(m:ℂ)), s∈Metric.ball (-(m:ℂ)) ε from
      Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s hb hu
    exact ⟨hb,hu⟩
  rcases hmatch with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact ⟨w i,f i,ε,hε,(hw i).1,(hw i).2.1,(hw i).2.2,
      heqbranch _ (hfc i) (hfr i) hi⟩
  · have heq := heqbranch _ (hgc j) (hgr j) hj
    have hglim : Tendsto (fun s => g j (R s)) L (𝓝 (z j)) := by
      simpa only [(hg j).2.1] using! (hg j).1.continuousAt.tendsto.comp hRt
    have hFlim : Tendsto F L (𝓝 (z j)) :=
      hglim.congr' (hVevent.mono fun s hs => (heq hs).symm)
    have : NeBot L := by
      simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using
        rootUpperHalfPlane_nhds_neBot (-(m:ℝ))
    have he : z j=0 := tendsto_nhds_unique hFlim hzero
    have hp := (hg j).2.2.2
    simp [he] at hp

end Laguerre
