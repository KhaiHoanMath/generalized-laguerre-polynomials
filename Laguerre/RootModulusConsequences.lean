import Laguerre.BernsteinAnalysis
import Laguerre.RootRepRealContinuation

/-!
# Consequences and branch transfer for the root-modulus representation

A finite positive Bernstein measure with positive mass away from zero
supplies smoothness, all strict alternating derivative signs, strict
increase, and strict concavity. Equality on the positive axis suffices:
no regularity is assumed for an arbitrary extension to negative inputs.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter MeasureTheory
open scoped Topology ContDiff

/-- Positive total mass and no atom at zero imply positive mass on the
strictly positive part of a compact nonnegative interval. -/
theorem positive_mass_away_from_zero_of_zero_atom {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) (hmass : 0<μ univ)
    (hzero : μ {t | (t : ℝ)=0}=0) :
    0<μ {t | 0<(t : ℝ)} := by
  have hunion : {t : Icc (0 : ℝ) L | 0<(t : ℝ)} ∪ {t | (t : ℝ)=0}=univ := by
    ext t
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    simpa only [eq_comm] using lt_or_eq_of_le t.prop.1
  apply hmass.trans_le
  calc
    μ univ = μ ({t | 0<(t : ℝ)} ∪ {t | (t : ℝ)=0}) := congrArg μ hunion.symm
    _ ≤ μ {t | 0<(t : ℝ)}+μ {t | (t : ℝ)=0} := measure_union_le _ _
    _ = μ {t | 0<(t : ℝ)} := by rw [hzero,add_zero]

/-- All differentiability and strict sign conclusions follow from the
actual transform identity and positive mass. -/
theorem strict_bernstein_consequences_of_representation {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ]
    {E : ℝ → ℝ} (hrep : ∀ s : ℝ, 0<s → E s=bernsteinExcess μ s)
    (hmass : 0<μ {t | 0<(t : ℝ)}) :
    ContDiffOn ℝ ∞ E (Ioi 0) ∧
      (∀ s : ℝ, 0<s → ∀ r : ℕ, 0<(-1 : ℝ)^r*iteratedDeriv (r+1) E s) ∧
      StrictMonoOn E (Ioi 0) ∧ StrictConcaveOn ℝ (Ioi 0) E := by
  refine ⟨(contDiffOn_bernsteinExcess μ).congr hrep, ?_, ?_, ?_⟩
  · intro s hs r
    have he : E =ᶠ[𝓝 s] bernsteinExcess μ := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact hrep x hx
    rw [he.iteratedDeriv_eq (r+1)]
    exact strict_derivative_signs_bernsteinExcess μ hs hmass r
  · intro x hx y hy hxy
    rw [hrep x hx,hrep y hy]
    exact strictMonoOn_bernsteinExcess μ hmass hx hy hxy
  · exact (strictConcaveOn_bernsteinExcess μ hmass).congr (fun s hs => (hrep s hs).symm)

/-- A continuous positive-axis choice of roots agrees with the analytic
branch passing through its value at one positive parameter. -/
theorem continuous_root_eq_analytic_branch {n : ℕ} (hn : 0<n)
    {f : ℝ → ℂ} {g : ℂ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s))
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hgr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (g s))
    {s₀ : ℝ} (hs₀ : 0<s₀) (hbase : g s₀=f s₀) :
    ∀ s : ℝ, 0<s → f s=g s := by
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0 : ℝ) → ℂ := fun x => (x.val : ℂ)
  have hp : Continuous p := Complex.continuous_ofReal.comp continuous_subtype_val
  have hmem (x : Ioi (0 : ℝ)) : p x ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr x.property
  have he := continuous_root_branch_unique hn hp
    (fun x => isRegularRootParameter_of_mem_slitPlane n (hmem x))
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (hg.continuousOn.comp_continuous hp hmem)
    (fun x => hr x.val x.property) (fun x => hgr (p x) (hmem x))
    (⟨s₀,hs₀⟩ : Ioi (0 : ℝ)) hbase.symm
  intro s hs
  exact congr_fun he ⟨s,hs⟩

end Laguerre
