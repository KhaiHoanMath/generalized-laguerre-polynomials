import Laguerre.RootBoundary
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.ExtendFrom

/-!
# Finite boundary limits, including the singular fibers

Every continuous Laguerre root branch on the open upper half-plane has a
finite limit at every real parameter. A nonzero cluster value is a simple
root, so its implicit germ agrees with the branch on a connected upper
half-disk. If there is no nonzero cluster value, the uniform Cauchy root
bound and compactness force convergence to zero. This covers the multiple
zero fibers without assuming an ordering of their ramified branches.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- The upper half-plane approaches every real boundary point. -/
theorem rootUpperHalfPlane_nhds_neBot (s : ℝ) :
    NeBot (𝓝[rootUpperHalfPlane] (s:ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [rootUpperHalfPlane,Complex.closure_setOfPred_lt_im]
  simp

/-- Every cluster value of an actual root branch solves the limiting
polynomial, whether or not that fiber is regular. -/
theorem upper_root_cluster_isRoot {n : ℕ} {f : ℂ → ℂ}
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s₀ : ℝ} {z : ℂ}
    (hz : MapClusterPt z (𝓝[rootUpperHalfPlane] (s₀:ℂ)) f) :
    (H n (s₀:ℂ)).IsRoot z := by
  obtain ⟨U,hU,hft⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have hst : Tendsto (fun s : ℂ => s) U (𝓝 (s₀:ℂ)) :=
    tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)
  have hpair := hst.prodMk_nhds hft
  have heval := ((continuous_rootValueMap n).tendsto ((s₀:ℂ),z)).comp hpair
  have heq : (fun s : ℂ => rootValueMap n (s,f s)) =ᶠ[U] (fun s => (s,(0:ℂ))) := by
    filter_upwards [hU self_mem_nhdsWithin] with s hs
    exact Prod.ext rfl (hfr s hs).eq_zero
  have hother : Tendsto (fun s : ℂ => rootValueMap n (s,f s)) U (𝓝 ((s₀:ℂ),0)) :=
    (hst.prodMk_nhds tendsto_const_nhds).congr' heq.symm
  have hh := congrArg Prod.snd (tendsto_nhds_unique heval hother)
  exact hh

/-- A nonzero cluster value gives an actual analytic extension across
that boundary parameter, even if other roots collide there. -/
theorem exists_boundary_extension_of_nonzero_cluster {n : ℕ} (hn : 0<n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s₀ : ℝ} {z : ℂ} (hz0 : z≠0)
    (hz : MapClusterPt z (𝓝[rootUpperHalfPlane] (s₀:ℂ)) f) :
    ∃ ε : ℝ, 0<ε ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (s₀:ℂ) ε) ∧ g s₀=z ∧
      (∀ s ∈ Metric.ball (s₀:ℂ) ε, (H n s).IsRoot (g s) ∧ g s≠0) ∧
      EqOn f g (Metric.ball (s₀:ℂ) ε ∩ rootUpperHalfPlane) := by
  have hroot := upper_root_cluster_isRoot hfr hz
  obtain ⟨g,hga,hg0,hgr,hgu⟩ := analytic_root_branch_of_simple hroot
    (derivative_ne_zero_at_nonzero_root n (s₀:ℂ) hz0 hroot)
  have hgnz : ∀ᶠ s in 𝓝 (s₀:ℂ), g s≠0 :=
    hga.continuousAt.eventually_ne (hg0 ▸ hz0)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (hga.eventually_analyticAt.and (hgr.and hgnz))
  let V := Metric.ball (s₀:ℂ) ε ∩ rootUpperHalfPlane
  have hV : IsPreconnected V := ((convex_ball (s₀:ℂ) ε).inter
    convex_rootUpperHalfPlane).isPreconnected
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV
  obtain ⟨U,hU,hft⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have hst : Tendsto (fun s : ℂ => s) U (𝓝 (s₀:ℂ)) :=
    tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)
  have hpair := hst.prodMk_nhds hft
  have hbase : ∀ᶠ a : ℂ in U, a ∈ V ∧ f a=g a := by
    filter_upwards [hst.eventually (Metric.ball_mem_nhds (s₀:ℂ) hε),
      hU self_mem_nhdsWithin,hpair.eventually hgu] with a ha hu he
    exact ⟨⟨ha,hu⟩,he.mp (hfr a hu)⟩
  obtain ⟨a,ha,he⟩ := hbase.exists
  have hge : AnalyticOnNhd ℂ g (Metric.ball (s₀:ℂ) ε) :=
    fun s hs => (hball hs).1
  have hroots : ∀ s ∈ Metric.ball (s₀:ℂ) ε, (H n s).IsRoot (g s) ∧ g s≠0 :=
    fun s hs => (hball hs).2
  have heq := continuous_root_branch_unique (A := V) hn continuous_subtype_val
    (fun s => isRegularRootParameter_of_im_ne_zero n s.property.2.ne')
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hge.continuousOn.mono inter_subset_left))
    (fun s => hfr s s.property.2) (fun s => (hroots s s.property.1).1)
    (⟨a,ha⟩ : V) he
  exact ⟨ε,hε,g,hge,hg0,hroots,fun s hs => congr_fun heq ⟨s,hs⟩⟩

/-- The roots are uniformly bounded near every finite boundary parameter. -/
theorem upper_root_eventually_bounded {n : ℕ} (hn : 0<n) {f : ℂ → ℂ}
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s)) (s₀ : ℝ) :
    ∃ R : ℝ, ∀ᶠ s in 𝓝[rootUpperHalfPlane] (s₀:ℂ), f s ∈ Metric.closedBall 0 R := by
  let B : ℂ → ℝ := fun s => rootFiberBound n (s,0)
  have hB : Continuous B :=
    NNReal.continuous_coe.comp ((continuous_rootFiberBound hn).comp
      (continuous_id.prodMk continuous_const))
  have hnear : ∀ᶠ s in 𝓝 (s₀:ℂ), B s < B s₀+1 :=
    hB.continuousAt.eventually (gt_mem_nhds (by linarith))
  refine ⟨B s₀+1,?_⟩
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hu
  have hroot := (hfr s hu).norm_lt_cauchyBound (monic_H n s).ne_zero
  have hbound : ‖f s‖<B s := by
    have hroot' : ‖f s‖ < ((H n s).cauchyBound:ℝ) := by exact_mod_cast hroot
    simpa [B,rootFiberBound] using hroot'
  simpa only [Metric.mem_closedBall,dist_zero_right] using (hbound.trans hs).le

/-- Every actual root branch has a finite boundary limit at every real
parameter, including every multiple-zero fiber `0,-1,...,1-n`. -/
theorem exists_upper_root_boundary_limit {n : ℕ} (hn : 0<n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s)) (s₀ : ℝ) :
    ∃ z : ℂ, (H n (s₀:ℂ)).IsRoot z ∧
      Tendsto f (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 z) := by
  have := rootUpperHalfPlane_nhds_neBot s₀
  by_cases hnonzero : ∃ z : ℂ, z≠0 ∧ MapClusterPt z (𝓝[rootUpperHalfPlane] (s₀:ℂ)) f
  · obtain ⟨z,hz0,hz⟩ := hnonzero
    obtain ⟨ε,hε,g,hga,hg0,hgr,heq⟩ :=
      exists_boundary_extension_of_nonzero_cluster hn hf hfr hz0 hz
    refine ⟨z,upper_root_cluster_isRoot hfr hz,?_⟩
    have hmem : (s₀:ℂ) ∈ Metric.ball (s₀:ℂ) ε := Metric.mem_ball_self hε
    have ht : Tendsto g (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 z) := by
      simpa only [hg0] using
        ((hga _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [(show ∀ᶠ s in 𝓝 (s₀:ℂ), s ∈ Metric.ball (s₀:ℂ) ε from
      Metric.ball_mem_nhds (s₀:ℂ) hε).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hb hu
    exact (heq ⟨hb,hu⟩).symm
  · obtain ⟨R,hR⟩ := upper_root_eventually_bounded hn hfr s₀
    have hlimit : Tendsto f (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 (0:ℂ)) := by
      apply (isCompact_closedBall (0:ℂ) R).tendsto_nhds_of_unique_mapClusterPt hR
      intro z hz hcluster
      by_contra hz0
      exact hnonzero ⟨z,hz0,hcluster⟩
    exact ⟨0,upper_root_cluster_isRoot hfr hlimit.mapClusterPt,hlimit⟩

end Laguerre

namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- The closed upper parameter half-plane. -/
def rootClosedUpperHalfPlane : Set ℂ := {s | 0 ≤ s.im}

theorem closure_rootUpperHalfPlane : closure rootUpperHalfPlane=rootClosedUpperHalfPlane :=
  Complex.closure_setOfPred_lt_im 0

/-- The canonical continuous boundary extension of a root branch. -/
def upperRootExtension (f : ℂ → ℂ) : ℂ → ℂ := extendFrom rootUpperHalfPlane f

/-- Boundary convergence at every point of the closed upper half-plane. -/
theorem upper_root_limit_on_closed_halfPlane {n : ℕ} (hn : 0<n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s : ℂ} (hs : s ∈ rootClosedUpperHalfPlane) :
    ∃ z : ℂ, (H n s).IsRoot z ∧ Tendsto f (𝓝[rootUpperHalfPlane] s) (𝓝 z) := by
  by_cases hpos : 0<s.im
  · exact ⟨f s,hfr s hpos,hf s hpos⟩
  · have him : s.im=0 := le_antisymm (le_of_not_gt hpos) hs
    have hsreal : s=(s.re:ℂ) := Complex.ext rfl him
    rw [hsreal]
    exact exists_upper_root_boundary_limit hn hf hfr s.re

/-- Every actual root branch extends continuously to the entire closed
upper half-plane, with the polynomial identity preserved at all singular
boundary parameters. -/
theorem continuousOn_upperRootExtension {n : ℕ} (hn : 0<n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s)) :
    ContinuousOn (upperRootExtension f) rootClosedUpperHalfPlane ∧
      EqOn (upperRootExtension f) f rootUpperHalfPlane ∧
      ∀ s ∈ rootClosedUpperHalfPlane, (H n s).IsRoot (upperRootExtension f s) := by
  have hclosure : rootClosedUpperHalfPlane ⊆ closure rootUpperHalfPlane := by
    rw [closure_rootUpperHalfPlane]
  refine ⟨continuousOn_extendFrom hclosure (fun s hs => ?_),
    extendFrom_extends hf,?_⟩
  · obtain ⟨z,_,hz⟩ := upper_root_limit_on_closed_halfPlane hn hf hfr hs
    exact ⟨z,hz⟩
  · intro s hs
    obtain ⟨z,hroot,hz⟩ := upper_root_limit_on_closed_halfPlane hn hf hfr hs
    have he := extendFrom_eq (hclosure hs) hz
    change (H n s).IsRoot (extendFrom rootUpperHalfPlane f s)
    rw [he]
    exact hroot

/-- At a regular boundary parameter the continuous extension is nonzero. -/
theorem upperRootExtension_ne_zero {n : ℕ} (hn : 0<n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s : ℂ} (hs : s ∈ rootClosedUpperHalfPlane) (hreg : IsRegularRootParameter n s) :
    upperRootExtension f s ≠ 0 :=
  root_ne_zero_of_regular_parameter hreg ((continuousOn_upperRootExtension hn hf hfr).2.2 s hs)

end Laguerre
