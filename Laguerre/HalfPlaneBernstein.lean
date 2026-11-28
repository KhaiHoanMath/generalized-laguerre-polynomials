import Laguerre.HalfPlaneStieltjesReal
import Laguerre.StieltjesNormalization

/-!
# Bernstein measure from actual half-plane boundary data

The finite Stieltjes measure obtained by Schwarz reconstruction has no
atom at zero. If the original function tends to zero along the positive
axis, Fatou's lemma and dominated convergence normalize its inverse
weighted measure. This proves the Bernstein representation, its exact
total mass, and uniqueness without assuming any representing measure.
-/

noncomputable section
namespace Laguerre.UpperBoundaryData
open Complex Set Filter Metric Real MeasureTheory
open scoped Topology
variable {L : ℝ} (D : Laguerre.UpperBoundaryData L)

theorem coordinate_pos_ae : ∀ᵐ (t : Icc (0 : ℝ) L) ∂D.measure, 0<(t : ℝ) := by
  rw [ae_iff]
  convert D.measure_zero_atom using 1
  congr 1
  ext t
  simp only [mem_ofPred_eq,not_lt]
  exact ⟨fun h => le_antisymm h t.property.1,fun h => h.le⟩

/-- The measure supplied by the boundary reconstruction and inverse
weight normalization. -/
def bernsteinMeasure : Measure (Icc (0 : ℝ) L) :=
  inverseWeightedMeasure D.measure

theorem resolvent_limit_at_zero
    (hzero : Tendsto (fun s : ℝ => (D.f s).re) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ => ∫ t, 1/(s+(t : ℝ)) ∂D.measure)
      (𝓝[>] 0) (𝓝 D.limit) := by
  have hh := (tendsto_const_nhds (x:=D.limit)).sub hzero
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he := D.stieltjes_positive hs
  linarith

/-- Exact representation and total mass. The singular inverse weight is
proved integrable by the normalization theorem. -/
theorem bernsteinMeasure_spec
    (hzero : Tendsto (fun s : ℝ => (D.f s).re) (𝓝[>] 0) (𝓝 0)) :
    IsFiniteMeasure D.bernsteinMeasure ∧
      D.bernsteinMeasure univ=ENNReal.ofReal D.limit ∧
      ∀ s : ℝ, 0<s → (D.f s).re=bernsteinExcess D.bernsteinMeasure s := by
  obtain ⟨hfin,hmass,hform⟩ := bernstein_measure_of_stieltjes_limit D.measure
    D.coordinate_pos_ae (D.resolvent_limit_at_zero hzero)
  refine ⟨hfin,hmass,?_⟩
  intro s hs
  rw [D.stieltjes_positive hs]
  exact (hform s hs).symm

theorem bernsteinMeasure_zero_atom : D.bernsteinMeasure {t | (t : ℝ)=0}=0 := by
  exact withDensity_absolutelyContinuous _ _ D.measure_zero_atom

/-- Every finite Bernstein representing measure equals the constructed
measure. -/
theorem bernsteinMeasure_unique
    (hzero : Tendsto (fun s : ℝ => (D.f s).re) (𝓝[>] 0) (𝓝 0))
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ]
    (hμ : ∀ s : ℝ, 0<s → (D.f s).re=bernsteinExcess μ s) :
    μ=D.bernsteinMeasure := by
  have hspec := D.bernsteinMeasure_spec hzero
  have := hspec.1
  apply measure_eq_of_bernsteinExcess_eq
  intro s hs
  exact (hμ s hs).symm.trans (hspec.2.2 s hs)

end Laguerre.UpperBoundaryData
