import Laguerre.HalfPlaneStieltjesReal
import Laguerre.RootModulusStrict
import Laguerre.RootBoundarySupport

/-!
# Stieltjes measure for every actual Laguerre modulus branch

The generic compact-boundary construction is applied to the actual
modulus excess. Its analytic continuation, finite boundary values,
boundary sign, sharp tail, and Hermite limit are all supplied by the
existing family-specific proofs. No representing measure is an input.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter Metric MeasureTheory
open scoped Topology

/-- The actual modulus excess supplies all the analytic boundary data
needed by the Stieltjes construction. -/
def actualRootModulusBoundaryData {n : ℕ} (hn : 2≤n)
    {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) : UpperBoundaryData ((n : ℝ)-1) := by
  let E : ℂ → ℂ := fun z => upperSlitExtension q z-z
  have hE : DiffContOnCl ℂ E rootUpperHalfPlane :=
    (diffContOnCl_upperSlitExtension (by omega : 0<n) hf hg hq hr).sub
      differentiable_id.diffContOnCl
  have hEp (x : ℝ) (hx : 0<x) : (E x).im=0 := by
    simp [E,upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx),hreal x hx]
  have hE0 : (E 0).im=0 := by
    have hc : ContinuousOn E rootClosedUpperHalfPlane := by
      simpa only [closure_rootUpperHalfPlane] using hE.continuousOn
    have haxis : Continuous (fun x : ℝ => (E x).im) :=
      Complex.continuous_im.comp (hc.comp_continuous Complex.continuous_ofReal
        (fun _ => by simp [rootClosedUpperHalfPlane]))
    have hleft : Tendsto (fun x : ℝ => (E x).im) (𝓝[>] (0 : ℝ)) (𝓝 (E 0).im) := by
      simpa only [Complex.ofReal_zero] using
        (haxis.tendsto 0).mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun x : ℝ => (E x).im) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hEp x hx).symm
    exact tendsto_nhds_unique hleft hright
  refine {
    radius_pos := by
      have hn' : (2 : ℝ)≤n := by exact_mod_cast hn
      linarith
    f := E
    limit := θ
    holomorphic := hE
    infinity := ?_
    nonneg := ?_
    positive_real := ?_
    tail_real := ?_
  }
  · apply (hlim.mono_left (inf_le_inf_left _
      (Filter.principal_mono.mpr rootUpperHalfPlane_subset_slitPlane))).congr'
    have hm : ∀ᶠ t in cocompact ℂ ⊓ 𝓟 rootUpperHalfPlane, t∈rootUpperHalfPlane :=
      eventually_inf_principal.mpr (Eventually.of_forall (fun _ ht => ht))
    filter_upwards [hm] with t ht
    exact congrArg (fun w : ℂ => w-t)
      (upperSlitExtension_eqOn q (rootUpperHalfPlane_subset_slitPlane ht)).symm
  · intro x
    by_cases hx : 0<x
    · exact le_of_eq (hEp x hx).symm
    · dsimp [E]
      simp only [sub_zero]
      rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
      exact modulusBoundarySign_of_two_le hn f g q hf hg hq hr hreal x (le_of_not_gt hx)
  · intro x hx
    rcases hx.eq_or_lt with he | hp
    · simpa [←he] using hE0
    · exact hEp x hp
  · intro x hx
    dsimp [E]
    simp only [sub_zero]
    rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
    exact upper_modulus_im_eq_zero_on_sharp_tail (by omega : 0<n)
      (hf.continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (hg.continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (hq.continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (fun s hs => (hr s (rootUpperHalfPlane_subset_slitPlane hs)).1)
      (fun s hs => (hr s (rootUpperHalfPlane_subset_slitPlane hs)).2.1)
      (fun s hs => (hr s (rootUpperHalfPlane_subset_slitPlane hs)).2.2.2)
      (by linarith)

/-- The actual normalized root-modulus excess has a finite positive
Stieltjes measure supported on the required interval, with no atom at zero. -/
theorem exists_actual_rootModulus_stieltjes_measure {n : ℕ} (hn : 2≤n)
    {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    ∃ ν : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure ν ∧
      ν {t | (t : ℝ)=0}=0 ∧
      ∀ s : ℝ, 0<s → (q s).re-s=θ-∫ t, 1/(s+(t : ℝ)) ∂ν := by
  let D := actualRootModulusBoundaryData hn hf hg hq hr hreal hlim
  refine ⟨D.measure,D.measure_isFinite,D.measure_zero_atom,?_⟩
  intro s hs
  have hh := D.stieltjes_positive hs
  change (upperSlitExtension q (s : ℂ)-(s : ℂ)).re =
    θ-∫ t, 1/(s+(t : ℝ)) ∂D.measure at hh
  rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hs)] at hh
  simpa only [sub_re,ofReal_re] using hh

end Laguerre
