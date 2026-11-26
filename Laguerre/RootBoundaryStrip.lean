import Laguerre.RootBoundaryOrder
import Laguerre.RootBoundaryRootLimits
import Laguerre.NegativeIntervals

/-!
# Actual boundary branches on the regular parameter strips

Every global upper-half-plane root branch and its normalized logarithm
extend together through each open interval between consecutive singular
parameters. The extension is defined on the entire vertical strip. Its
values on the real interval equal the canonical continuous boundary values.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- An actual upper-half-plane root and its normalized logarithm extend
uniquely to any convex open domain of regular parameters meeting that
half-plane. -/
theorem exists_root_log_extension_to_convex {n : ℕ} (hn : 0<n)
    {f L : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hfr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hexp : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=f s)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hregular : ∀ s∈U, IsRegularRootParameter n s)
    {a : ℂ} (ha : a∈U∩rootUpperHalfPlane) :
    ∃ g M : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ AnalyticOnNhd ℂ M U ∧
      (∀ s∈U, (H n s).IsRoot (g s) ∧ g s≠0 ∧ Complex.exp (M s)=g s) ∧
      EqOn f g (U∩rootUpperHalfPlane) ∧ EqOn L M (U∩rootUpperHalfPlane) := by
  have hUsc : IsSimplyConnected U := by
    have := hUc.contractibleSpace ⟨a,ha.1⟩
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨g,M,hga,hMa,hg0,hM0,hgr⟩ := exists_global_analytic_root_log hn hUo hUsc
    hregular ha.1 (hfr a ha.2) (hexp a ha.2)
  let V := U∩rootUpperHalfPlane
  have : PreconnectedSpace V :=
    Subtype.preconnectedSpace (hUc.inter convex_rootUpperHalfPlane).isPreconnected
  have he := continuous_root_branch_unique (A := V) hn continuous_subtype_val
    (fun s => hregular s s.property.1)
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hga.continuousOn.mono inter_subset_left))
    (fun s => hfr s s.property.2) (fun s => (hgr s s.property.1).1)
    (⟨a,ha⟩ : V) hg0.symm
  have hle := continuous_log_unique (A := V)
    (continuousOn_iff_continuous_domRestrict.mp (hL.mono inter_subset_right))
    (continuousOn_iff_continuous_domRestrict.mp (hMa.continuousOn.mono inter_subset_left))
    (fun s => (hexp s s.property.2).trans
      ((congr_fun he s).trans (hgr s s.property.1).2.2.symm))
    (⟨a,ha⟩ : V) hM0.symm
  exact ⟨g,M,hga,hMa,hgr,fun s hs => congr_fun he ⟨s,hs⟩,
    fun s hs => congr_fun hle ⟨s,hs⟩⟩

/-- A holomorphic extension agreeing above the axis necessarily equals
the canonical upper boundary value at every real point of its domain. -/
theorem upperRootExtension_eq_of_local_extension {f g : ℂ → ℂ}
    {U : Set ℂ} (hUo : IsOpen U) (hg : ContinuousOn g U)
    (heq : EqOn f g (U∩rootUpperHalfPlane))
    {s : ℝ} (hs : (s:ℂ)∈U) : upperRootExtension f s=g s := by
  have hclosure : (s:ℂ)∈closure rootUpperHalfPlane := by
    rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  apply extendFrom_eq hclosure
  apply ((hg.continuousAt (hUo.mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(show ∀ᶠ t in 𝓝 (s:ℂ), t∈U from hUo.mem_nhds hs).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hu
  exact (heq ⟨ht,hu⟩).symm

/-- The regular strip immediately to the right of the singular fiber `-m`. -/
def rootRegularStrip (m : ℕ) : Set ℂ :=
  {s | -(m:ℝ)<s.re ∧ s.re<1-(m:ℝ)}

theorem regular_parameter_of_mem_rootRegularStrip (n m : ℕ) {s : ℂ}
    (hs : s∈rootRegularStrip m) : IsRegularRootParameter n s := by
  intro j hj he
  have hre : s.re+(j:ℝ)=0 := by simpa using congrArg Complex.re he
  have hreal := isRegularRootParameter_of_negative_interval n m hs.1 hs.2 j hj
  exact hreal (by
    apply Complex.ext
    · simpa using hre
    · simp)

/-- On every interval `-m<s<1-m`, the actual boundary branch and its
logarithm are restrictions of analytic functions on the full vertical strip. -/
theorem exists_root_log_extension_on_negative_interval {n : ℕ} (hn : 0<n)
    {f L : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hfr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hexp : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=f s) (m : ℕ) :
    ∃ g M : ℂ → ℂ,
      AnalyticOnNhd ℂ g (rootRegularStrip m) ∧
      AnalyticOnNhd ℂ M (rootRegularStrip m) ∧
      (∀ s∈rootRegularStrip m, (H n s).IsRoot (g s) ∧ g s≠0 ∧ Complex.exp (M s)=g s) ∧
      EqOn f g (rootRegularStrip m∩rootUpperHalfPlane) ∧
      EqOn L M (rootRegularStrip m∩rootUpperHalfPlane) ∧
      ∀ s : ℝ, s∈Ioo (-(m:ℝ)) (1-(m:ℝ)) → upperRootExtension f s=g s := by
  have hUo : IsOpen (rootRegularStrip m) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : Convex ℝ (rootRegularStrip m) :=
    (convex_halfSpace_re_gt (-(m:ℝ))).inter (convex_halfSpace_re_lt (1-(m:ℝ)))
  let a : ℂ := ((1/2-(m:ℝ)):ℝ)+Complex.I
  have ha : a∈rootRegularStrip m∩rootUpperHalfPlane := by
    norm_num [a,rootRegularStrip,rootUpperHalfPlane]
  obtain ⟨g,M,hga,hMa,hgr,heq,hLeq⟩ := exists_root_log_extension_to_convex hn hf hL hfr hexp
    hUo hUc (fun s hs => regular_parameter_of_mem_rootRegularStrip n m hs) ha
  refine ⟨g,M,hga,hMa,hgr,heq,hLeq,?_⟩
  intro s hs
  exact upperRootExtension_eq_of_local_extension hUo hga.continuousOn heq hs

end Laguerre
