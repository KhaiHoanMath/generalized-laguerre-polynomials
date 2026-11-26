import Laguerre.RootRepRealContinuation
import Laguerre.RootModulusContinuation

/-!
# Boundary continuation of the actual Laguerre root branches

A branch already defined above the real axis extends holomorphically across
every regular real parameter. The proof constructs a branch on a full disk
and identifies it with the given branch on the connected upper half-disk.
Thus the boundary values are obtained from actual root continuation, rather
than supplied as an additional assumption.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- The upper parameter half-plane. -/
def rootUpperHalfPlane : Set ℂ := {s | 0 < s.im}

theorem rootUpperHalfPlane_subset_slitPlane : rootUpperHalfPlane ⊆ Complex.slitPlane :=
  fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')

theorem isOpen_rootUpperHalfPlane : IsOpen rootUpperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

theorem convex_rootUpperHalfPlane : Convex ℝ rootUpperHalfPlane :=
  convex_halfSpace_im_gt 0

/-- Regularity persists on a full complex disk about a regular parameter. -/
theorem exists_regular_parameter_ball {n : ℕ} {s : ℂ}
    (hs : IsRegularRootParameter n s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Metric.ball s ε, IsRegularRootParameter n t := by
  have hne (j : Fin n) : ∀ᶠ t : ℂ in 𝓝 s, t + (j.val : ℂ) ≠ 0 :=
    (continuousAt_id.add_const (j.val : ℂ)).eventually_ne (hs j.val j.isLt)
  have hnear : ∀ᶠ t : ℂ in 𝓝 s, IsRegularRootParameter n t := by
    filter_upwards [Filter.eventually_all.mpr hne] with t ht j hj
    exact ht ⟨j,hj⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨ε,hε,fun t ht => hball ht⟩

/-- Every continuous actual root branch in the upper half-plane extends
holomorphically across each regular real boundary parameter. -/
theorem exists_regular_boundary_root_extension {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : IsRegularRootParameter n (s₀ : ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (s₀ : ℂ) ε) ∧
      (∀ s ∈ Metric.ball (s₀ : ℂ) ε, (H n s).IsRoot (g s) ∧ g s ≠ 0) ∧
      EqOn f g (Metric.ball (s₀ : ℂ) ε ∩ rootUpperHalfPlane) := by
  obtain ⟨ε,hε,hregular⟩ := exists_regular_parameter_ball hs₀
  let U := Metric.ball (s₀ : ℂ) ε
  let a : ℂ := (s₀ : ℂ) + (ε/2 : ℝ) * Complex.I
  have haim : 0 < a.im := by simp [a]; linarith
  have haball : a ∈ U := by
    change dist a (s₀ : ℂ) < ε
    rw [dist_eq_norm]
    dsimp [a]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hUc : IsSimplyConnected U := by
    have := (convex_ball (s₀ : ℂ) ε).contractibleSpace ⟨a,haball⟩
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨g,hga,hgbase,hgr⟩ := exists_global_analytic_root_branch hn
    Metric.isOpen_ball hUc hregular haball (hfr a haim)
  refine ⟨ε,hε,g,hga,hgr,?_⟩
  let V := U ∩ rootUpperHalfPlane
  have hV : IsPreconnected V := ((convex_ball (s₀ : ℂ) ε).inter
    convex_rootUpperHalfPlane).isPreconnected
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV
  have he := continuous_root_branch_unique (A := V) hn continuous_subtype_val
    (fun s => hregular s s.property.1)
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hga.continuousOn.mono inter_subset_left))
    (fun s => hfr s s.property.2) (fun s => (hgr s s.property.1).1)
    (⟨a,haball,haim⟩ : V) hgbase.symm
  intro s hs
  exact congr_fun he ⟨s,hs⟩

/-- At every regular real parameter, an actual upper-half-plane root branch
has a finite nonzero boundary limit which is a root of the limiting fiber. -/
theorem exists_regular_boundary_root_limit {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : IsRegularRootParameter n (s₀ : ℂ)) :
    ∃ z : ℂ, (H n (s₀ : ℂ)).IsRoot z ∧ z ≠ 0 ∧
      Tendsto f (𝓝[rootUpperHalfPlane] (s₀ : ℂ)) (𝓝 z) := by
  obtain ⟨ε,hε,g,hga,hgr,heq⟩ := exists_regular_boundary_root_extension hn hf hfr hs₀
  have hmem : (s₀ : ℂ) ∈ Metric.ball (s₀ : ℂ) ε := Metric.mem_ball_self hε
  refine ⟨g s₀,(hgr s₀ hmem).1,(hgr s₀ hmem).2,?_⟩
  apply ((hga _ hmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(show ∀ᶠ s in 𝓝 (s₀ : ℂ), s ∈ Metric.ball (s₀ : ℂ) ε from
      Metric.ball_mem_nhds (s₀ : ℂ) hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hb hu
  exact (heq ⟨hb,hu⟩).symm

end Laguerre

namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- Continuous logarithms agreeing at one point agree on a connected
space whenever their exponentials agree. -/
theorem continuous_log_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {L M : A → ℂ} (hL : Continuous L) (hM : Continuous M)
    (he : ∀ a, Complex.exp (L a) = Complex.exp (M a))
    (a₀ : A) (h₀ : L a₀=M a₀) : L=M := by
  apply Complex.isCoveringMap_exp.eq_of_comp_eq hL hM _ a₀ h₀
  funext a
  exact Subtype.ext (he a)

/-- The logarithm carried by an actual upper-half-plane branch extends
across each regular real boundary point with its normalization preserved. -/
theorem exists_regular_boundary_root_log_extension {n : ℕ} (hn : 0 < n)
    {f L : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hexp : ∀ s ∈ rootUpperHalfPlane, Complex.exp (L s)=f s)
    {s₀ : ℝ} (hs₀ : IsRegularRootParameter n (s₀ : ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g M : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (s₀ : ℂ) ε) ∧
      AnalyticOnNhd ℂ M (Metric.ball (s₀ : ℂ) ε) ∧
      (∀ s ∈ Metric.ball (s₀ : ℂ) ε,
        (H n s).IsRoot (g s) ∧ g s ≠ 0 ∧ Complex.exp (M s)=g s) ∧
      EqOn f g (Metric.ball (s₀ : ℂ) ε ∩ rootUpperHalfPlane) ∧
      EqOn L M (Metric.ball (s₀ : ℂ) ε ∩ rootUpperHalfPlane) := by
  obtain ⟨ε,hε,hregular⟩ := exists_regular_parameter_ball hs₀
  let U := Metric.ball (s₀ : ℂ) ε
  let a : ℂ := (s₀ : ℂ) + (ε/2 : ℝ) * Complex.I
  have haim : 0 < a.im := by simp [a]; linarith
  have haball : a ∈ U := by
    change dist a (s₀ : ℂ) < ε
    rw [dist_eq_norm]
    dsimp [a]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hUc : IsSimplyConnected U := by
    have := (convex_ball (s₀ : ℂ) ε).contractibleSpace ⟨a,haball⟩
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨g,M,hga,hMa,hgbase,hMbase,hgr⟩ := exists_global_analytic_root_log hn
    Metric.isOpen_ball hUc hregular haball (hfr a haim) (hexp a haim)
  let V := U ∩ rootUpperHalfPlane
  have hV : IsPreconnected V := ((convex_ball (s₀ : ℂ) ε).inter
    convex_rootUpperHalfPlane).isPreconnected
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV
  have he := continuous_root_branch_unique (A := V) hn continuous_subtype_val
    (fun s => hregular s s.property.1)
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hga.continuousOn.mono inter_subset_left))
    (fun s => hfr s s.property.2) (fun s => (hgr s s.property.1).1)
    (⟨a,haball,haim⟩ : V) hgbase.symm
  have hle := continuous_log_unique (A := V)
    (continuousOn_iff_continuous_domRestrict.mp (hL.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hMa.continuousOn.mono inter_subset_left))
    (fun s => (hexp s s.property.2).trans
      ((congr_fun he s).trans (hgr s s.property.1).2.2.symm))
    (⟨a,haball,haim⟩ : V) hMbase.symm
  exact ⟨ε,hε,g,M,hga,hMa,hgr,fun s hs => congr_fun he ⟨s,hs⟩,
    fun s hs => congr_fun hle ⟨s,hs⟩⟩

end Laguerre
