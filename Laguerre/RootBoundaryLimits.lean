import Laguerre.RootRepGlobal
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ExtendFrom

/-!
# Boundary limits of actual root branches

Properness of the monic root projection and finiteness of each fiber force
a continuous root branch to have a limit at every real boundary parameter.
Connected upper half-discs select one limiting point, even at singular
fibers. The same argument applies to a square root of a convergent product,
and supplies continuous canonical upper boundary extensions.
-/

noncomputable section
open Set Filter Complex Polynomial
open scoped Topology

namespace Laguerre

/-- A continuous lift through a proper map with finite limiting fiber has a
limit whenever the source filter has connected image neighborhoods. -/
theorem exists_tendsto_of_proper_finite_fiber
    {X Y Z ι : Type*} [MetricSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsProperMap p) {y : Y}
    (hfinite : (p ⁻¹' {y}).Finite) {l : Filter Z} [l.NeBot]
    {q : ι → Prop} {S : ι → Set Z} (hb : l.HasBasis q S)
    {f : Z → X} (hc : ∀ i, q i → IsPreconnected (f '' S i))
    (ht : Tendsto (p ∘ f) l (𝓝 y)) :
    ∃ x : X, p x = y ∧ Tendsto f l (𝓝 x) := by
  have hy : MapClusterPt y (Filter.map f l) p := by
    change ClusterPt y (Filter.map p (Filter.map f l))
    rw [Filter.map_map]
    exact ClusterPt.of_le_nhds ht
  obtain ⟨x,hxy,hx⟩ := hp.clusterPt_of_mapClusterPt hy
  refine ⟨x,hxy,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : Set X := p ⁻¹' {y} \ {x}
  have hK : IsClosed K := hfinite.sdiff.isClosed
  have hxK : x ∈ Kᶜ := by simp [K]
  have hnear : Kᶜ ∩ Metric.ball x ε ∈ 𝓝 x :=
    inter_mem (hK.isOpen_compl.mem_nhds hxK) (Metric.ball_mem_nhds x hε)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let U : Set X := Metric.ball x δ
  let V : Set X := (Metric.closedBall x δ)ᶜ
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := Metric.isClosed_closedBall.isOpen_compl
  have hUV : Disjoint U V := disjoint_compl_right.mono_left Metric.ball_subset_closedBall
  have hcover : ∀ w ∈ p ⁻¹' {y}, w ∈ U ∪ V := by
    intro w hw
    by_cases he : w = x
    · subst w; exact Or.inl (Metric.mem_ball_self hδ)
    · right
      intro hball
      exact (hδsub hball).1 ⟨hw,he⟩
  have hpred := hp.isClosedMap.eventually_nhds_fiber y
    (fun w hw => (hU.union hV).mem_nhds (hcover w hw))
  have hUnion : ∀ᶠ z in l, f z ∈ U ∪ V := by
    filter_upwards [ht.eventually hpred] with z hz
    exact hz (f z) rfl
  obtain ⟨i,hi,hSi⟩ := hb.mem_iff.mp hUnion
  have hfreq : ∃ᶠ z in l, f z ∈ U :=
    (mapClusterPt_iff_frequently.mp hx) U (hU.mem_nhds (Metric.mem_ball_self hδ))
  obtain ⟨z,hzU,hzS⟩ := (hfreq.and_eventually (hb.mem_of_mem hi)).exists
  have himage : f '' S i ⊆ U :=
    (hc i hi).subset_left_of_subset_union hU hV hUV
      (by rintro _ ⟨w,hw,rfl⟩; exact hSi hw) ⟨f z,⟨z,hzS,rfl⟩,hzU⟩
  filter_upwards [hb.mem_of_mem hi] with z hz
  exact (hδsub (Metric.ball_subset_closedBall (himage ⟨z,hz,rfl⟩))).2

def upperParameterPlane : Set ℂ := {s | 0 < s.im}

theorem real_mem_closure_upperParameterPlane (t : ℝ) :
    (t : ℂ) ∈ closure upperParameterPlane := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨(t : ℂ) + (ε/2 : ℝ)*Complex.I, ?_, ?_⟩
  · change 0 < ((t : ℂ) + (ε/2 : ℝ)*Complex.I).im
    simpa using (half_pos hε)
  · rw [dist_comm, dist_eq_norm]
    have he : (t : ℂ) + (ε/2 : ℝ)*Complex.I - t = (ε/2 : ℝ)*Complex.I := by ring
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith

/-- Every continuous actual root branch in the upper parameter half-plane
has a finite limiting root at every real parameter, including every
singular parameter. No boundary labeling is assumed. -/
theorem exists_upper_boundary_root_limit {n : ℕ} (hn : 0 < n)
    {F : ℂ → ℂ} (hF : ContinuousOn F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (Polynomial.IsRoot (H n s) (F s)))
    (t : ℝ) :
    ∃ z : ℂ, (H n (t : ℂ)).IsRoot z ∧
      Tendsto F (𝓝[upperParameterPlane] (t : ℂ)) (𝓝 z) := by
  let l : Filter ℂ := 𝓝[upperParameterPlane] (t : ℂ)
  have hl : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (real_mem_closure_upperParameterPlane t)
  let := hl
  let f : ℂ → ℂ × ℂ := fun s => (s,F s)
  have hfc : ContinuousOn f upperParameterPlane := continuousOn_id.prodMk hF
  have hconn (ε : ℝ) (_ : 0 < ε) :
      IsPreconnected (f '' (Metric.ball (t : ℂ) ε ∩ upperParameterPlane)) := by
    apply ((convex_ball (t : ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image
    exact hfc.mono inter_subset_right
  have ht : Tendsto (rootValueMap n ∘ f) l (𝓝 ((t : ℂ), (0 : ℂ))) := by
    have hbase : Tendsto (fun s : ℂ => (s,(0 : ℂ))) l (𝓝 ((t : ℂ),(0 : ℂ))) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    apply hbase.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Prod.ext rfl (hroot s hs).eq_zero.symm
  obtain ⟨w,hw,hwlim⟩ := exists_tendsto_of_proper_finite_fiber
    (isProperMap_rootValueMap hn) (finite_rootValueMap_fiber hn ((t : ℂ),0))
    Metric.nhdsWithin_basis_ball hconn ht
  have hs : w.1 = (t : ℂ) := congrArg Prod.fst hw
  have hz : (H n w.1).eval w.2 = 0 := congrArg Prod.snd hw
  refine ⟨w.2, by simpa [hs] using hz, ?_⟩
  simpa [f,l,Function.comp_def] using (continuous_snd.tendsto w).comp hwlim

def closedUpperParameterPlane : Set ℂ := {s | 0 ≤ s.im}

theorem closedUpperParameterPlane_subset_closure :
    closedUpperParameterPlane ⊆ closure upperParameterPlane := by
  intro s hs
  by_cases hp : 0 < s.im
  · exact subset_closure hp
  · have hi : s.im = 0 := le_antisymm (le_of_not_gt hp) hs
    have he : s = (s.re : ℂ) := Complex.ext rfl (by simp [hi])
    rw [he]
    exact real_mem_closure_upperParameterPlane s.re

/-- The canonical continuous upper boundary extension, when the corresponding
limits exist. Values outside the closed upper half-plane are immaterial. -/
def upperBoundaryExtension (F : ℂ → ℂ) : ℂ → ℂ :=
  extendFrom upperParameterPlane F

theorem upperBoundaryExtension_eq_on {F : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane) :
    EqOn (upperBoundaryExtension F) F upperParameterPlane :=
  extendFrom_extends hF

theorem upperBoundaryExtension_eq_of_continuousAt {F : ℂ → ℂ} {s : ℂ}
    (hs : s ∈ closedUpperParameterPlane) (hF : ContinuousAt F s) :
    upperBoundaryExtension F s = F s :=
  extendFrom_eq (closedUpperParameterPlane_subset_closure hs)
    (hF.tendsto.mono_left nhdsWithin_le_nhds)

/-- A local continuous model determines the canonical boundary value
whenever it agrees with the original function in an upper neighborhood. -/
theorem upperBoundaryExtension_eq_of_eventuallyEq {F f : ℂ → ℂ} {x : ℝ}
    (hf : ContinuousAt f (x:ℂ))
    (he : F =ᶠ[𝓝[upperParameterPlane] (x:ℂ)] f) :
    upperBoundaryExtension F (x:ℂ) = f (x:ℂ) :=
  extendFrom_eq (real_mem_closure_upperParameterPlane x)
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem continuousOn_upperBoundaryExtension {F : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane)
    (hlim : ∀ t : ℝ, ∃ z : ℂ,
      Tendsto F (𝓝[upperParameterPlane] (t : ℂ)) (𝓝 z)) :
    ContinuousOn (upperBoundaryExtension F) closedUpperParameterPlane := by
  apply continuousOn_extendFrom closedUpperParameterPlane_subset_closure
  intro s hs
  by_cases hp : 0 < s.im
  · exact ⟨F s,hF s hp⟩
  · have hi : s.im = 0 := le_antisymm (le_of_not_gt hp) hs
    have he : s = (s.re : ℂ) := Complex.ext rfl (by simp [hi])
    rw [he]
    exact hlim s.re

/-- The actual continuous root extension exists across all real critical
parameters, and remains a root in each limiting fiber. -/
theorem continuousOn_upperBoundaryExtension_root {n : ℕ} (hn : 0 < n)
    {F : ℂ → ℂ} (hF : ContinuousOn F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s)) :
    ContinuousOn (upperBoundaryExtension F) closedUpperParameterPlane ∧
      ∀ s ∈ closedUpperParameterPlane, (H n s).IsRoot (upperBoundaryExtension F s) := by
  have hlim := exists_upper_boundary_root_limit hn hF hroot
  refine ⟨continuousOn_upperBoundaryExtension hF
    (fun t => by obtain ⟨z,_,hz⟩ := hlim t; exact ⟨z,hz⟩),?_⟩
  intro s hs
  by_cases hp : 0 < s.im
  · rw [upperBoundaryExtension_eq_on hF hp]
    exact hroot s hp
  · have hi : s.im = 0 := le_antisymm (le_of_not_gt hp) hs
    have he : s = (s.re : ℂ) := Complex.ext rfl (by simp [hi])
    obtain ⟨z,hz,ht⟩ := hlim s.re
    rw [he,show upperBoundaryExtension F (s.re : ℂ)=z from
      extendFrom_eq (real_mem_closure_upperParameterPlane s.re) ht]
    exact hz

/-- A continuous square root on the upper half-plane has a finite upper
boundary limit whenever its square does. -/
theorem exists_upper_boundary_square_limit {Q : ℂ → ℂ}
    (hQ : ContinuousOn Q upperParameterPlane) (t : ℝ) {a : ℂ}
    (hsq : Tendsto (fun s => (Q s)^2) (𝓝[upperParameterPlane] (t : ℂ)) (𝓝 a)) :
    ∃ q : ℂ, q^2=a ∧ Tendsto Q (𝓝[upperParameterPlane] (t : ℂ)) (𝓝 q) := by
  have hp : IsProperMap (fun z : ℂ => z^2) := by
    convert! (Polynomial.isProperMap_eval (Polynomial.X^2 : ℂ[X]) (by simp)) using 1
    funext z
    simp
  have hfinite : ((fun z : ℂ => z^2) ⁻¹' {a}).Finite := by
    convert Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < (2:ℕ)) a) using 1
    ext z
    simp [Polynomial.IsRoot.def, sub_eq_zero]
  have hl : (𝓝[upperParameterPlane] (t : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upperParameterPlane t)
  let := hl
  have hconn (ε : ℝ) (_ : 0 < ε) :
      IsPreconnected (Q '' (Metric.ball (t : ℂ) ε ∩ upperParameterPlane)) := by
    exact ((convex_ball (t : ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image
      Q (hQ.mono inter_subset_right)
  exact exists_tendsto_of_proper_finite_fiber hp hfinite
    Metric.nhdsWithin_basis_ball hconn hsq

/-- The holomorphic root modulus constructed on the slit plane has a
continuous upper boundary extension. The sign of its imaginary boundary
values is not assumed or asserted here. -/
theorem continuousOn_upperBoundaryExtension_modulus {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane)
    (hG : ContinuousOn G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hroots : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsquare : ∀ s ∈ upperParameterPlane, (Q s)^2=F s*G s) :
    ContinuousOn (upperBoundaryExtension Q) closedUpperParameterPlane := by
  apply continuousOn_upperBoundaryExtension hQ
  intro t
  obtain ⟨f,_,hf⟩ := exists_upper_boundary_root_limit hn hF (fun s hs => (hroots s hs).1) t
  obtain ⟨g,_,hg⟩ := exists_upper_boundary_root_limit hn hG (fun s hs => (hroots s hs).2) t
  have hsqt : Tendsto (fun s => (Q s)^2) (𝓝[upperParameterPlane] (t : ℂ)) (𝓝 (f*g)) := by
    apply (hf.mul hg).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hsquare s hs).symm
  obtain ⟨q,_,hq⟩ := exists_upper_boundary_square_limit hQ t hsqt
  exact ⟨q,hq⟩

/-- The square identity for a root modulus survives at every upper boundary
point, including the singular real fibers. -/
theorem upperBoundaryExtension_modulus_sq {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane)
    (hG : ContinuousOn G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hroots : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsquare : ∀ s ∈ upperParameterPlane, (Q s)^2=F s*G s) :
    ∀ s ∈ closedUpperParameterPlane,
      (upperBoundaryExtension Q s)^2=upperBoundaryExtension F s*upperBoundaryExtension G s := by
  have hFc := (continuousOn_upperBoundaryExtension_root hn hF
    (fun s hs => (hroots s hs).1)).1
  have hGc := (continuousOn_upperBoundaryExtension_root hn hG
    (fun s hs => (hroots s hs).2)).1
  have hQc := continuousOn_upperBoundaryExtension_modulus hn hF hG hQ hroots hsquare
  have he : EqOn (fun s => (upperBoundaryExtension Q s)^2)
      (fun s => upperBoundaryExtension F s*upperBoundaryExtension G s) upperParameterPlane := by
    intro s hs
    change (upperBoundaryExtension Q s)^2 = upperBoundaryExtension F s*upperBoundaryExtension G s
    rw [upperBoundaryExtension_eq_on hQ hs, upperBoundaryExtension_eq_on hF hs,
      upperBoundaryExtension_eq_on hG hs]
    exact hsquare s hs
  exact he.of_subset_closure (hQc.pow 2) (hFc.mul hGc)
    (fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le)
    closedUpperParameterPlane_subset_closure

end Laguerre
