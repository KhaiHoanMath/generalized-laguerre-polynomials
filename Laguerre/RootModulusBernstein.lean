import Laguerre.RootModulusStieltjes
import Laguerre.HalfPlaneBernstein
import Laguerre.BernsteinAnalysis

/-!
# The root-modulus Bernstein representation in every degree

For every actual normalized modulus branch, the positive measure is
constructed from its own upper boundary values. Its total mass is the
Hermite asymptotic constant. Existence, normalization, and uniqueness
are conclusions; no representability hypothesis is assumed.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter MeasureTheory
open scoped Topology

/-- Every actual normalized root-modulus branch has a finite positive
Bernstein representing measure of the prescribed Hermite mass. -/
theorem exists_actual_rootModulus_bernstein_measure {n : ℕ} (hn : 2≤n)
    {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure μ ∧
      μ {t | (t : ℝ)=0}=0 ∧ μ univ=ENNReal.ofReal θ ∧
      ∀ s : ℝ, 0<s → (q s).re-s=bernsteinExcess μ s := by
  let D := actualRootModulusBoundaryData hn hf hg hq hr hreal hlim
  have he (s : ℝ) (hs : 0<s) : (D.f s).re=(q s).re-s := by
    change (upperSlitExtension q (s : ℂ)-(s : ℂ)).re=_
    rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hs)]
    rfl
  have hz : Tendsto (fun s : ℝ => (D.f s).re) (𝓝[>] 0) (𝓝 0) := by
    apply (modulus_excess_tendsto_zero (by omega : 0<n) hf hg hq hr).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s hs).symm
  obtain ⟨hfinite,hmass,hform⟩ := D.bernsteinMeasure_spec hz
  refine ⟨D.bernsteinMeasure,hfinite,D.bernsteinMeasure_zero_atom,hmass,?_⟩
  intro s hs
  rw [←he s hs]
  exact hform s hs

/-- Every root at a positive parameter lies on an analytic branch with a
unique finite positive Bernstein measure. Its total mass is the exact
Hermite constant attached to that branch. -/
theorem exists_root_branch_bernstein_measure {n : ℕ} (hn : 2≤n)
    {s₀ : ℝ} (hs₀ : 0<s₀) {z₀ : ℂ} (hz₀ : (H n (s₀ : ℂ)).IsRoot z₀) :
    ∃ w : ℂ, ∃ f : ℂ → ℂ,
      aeval w (Hermite.hermite n)=0 ∧
      AnalyticOnNhd ℂ f Complex.slitPlane ∧ f s₀=z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s)) ∧
      ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure μ ∧
        μ {t | (t : ℝ)=0}=0 ∧
        μ univ=ENNReal.ofReal (((n : ℝ)-1)/3+w.im^2/6) ∧
        (∀ s : ℝ, 0<s → ‖f s‖-s=bernsteinExcess μ s) ∧
        (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure ν →
          (∀ s : ℝ, 0<s → ‖f s‖-s=bernsteinExcess ν s) → ν=μ) := by
  obtain ⟨w,f,g,q,hw,hf,hg,hq,hbase,hr,hreal,hlim,_⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics hs₀ hz₀
  obtain ⟨μ,hfinite,hzero,hmass,hform⟩ :=
    exists_actual_rootModulus_bernstein_measure hn hf hg hq hr hreal hlim
  have := hfinite
  have hform' (s : ℝ) (hs : 0<s) : ‖f s‖-s=bernsteinExcess μ s := by
    simpa only [hreal s hs,Complex.ofReal_re] using hform s hs
  refine ⟨w,f,hw,hf,hbase,fun s hs => (hr s hs).1,μ,hfinite,hzero,hmass,hform',?_⟩
  intro ν hν hrep
  have := hν
  apply measure_eq_of_bernsteinExcess_eq
  intro s hs
  exact (hrep s hs).symm.trans (hform' s hs)

end Laguerre
