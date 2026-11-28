import Laguerre.HalfPlaneBernstein
import Laguerre.BoundaryCayleyJacobian

/-!
# Absolute continuity of the constructed boundary measures

The angular Cayley coordinate has nonzero Jacobian on one open turn.
Consequently a Lebesgue null set has zero preimage mass wherever the
boundary datum is nonzero. Clipping only affects points where the datum
vanishes, so both the Stieltjes measure and its inverse-weighted
Bernstein measure are absolutely continuous.
-/

noncomputable section
namespace Laguerre.UpperBoundaryData
open Complex Set Filter Metric Real MeasureTheory
open scoped Topology
attribute [local instance] Measure.Subtype.measureSpace
variable {L : ℝ} (D : Laguerre.UpperBoundaryData L)

/-- The finite Stieltjes measure is absolutely continuous on its compact
support interval. -/
theorem measure_absolutelyContinuous : D.measure ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  have hrealzero : volume ((Subtype.val : Icc (0 : ℝ) L → ℝ) '' A)=0 := by
    change (volume.comap (Subtype.val : Icc (0 : ℝ) L → ℝ)) A=0 at hzero
    exact Measure.measure_image_eq_zero_of_comap_eq_zero _ volume Subtype.val_injective
      (fun S hS => ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        hS).nullMeasurableSet) hzero
  let B : Set BoundaryCircle := D.coordinate ⁻¹' A ∩ {ζ | D.datum ζ≠0}
  have hB : MeasurableSet B :=
    (D.measurable_coordinate hA).inter
      (measurableSet_eq_fun D.continuous_datum.measurable measurable_const).compl
  have hpar : volume (boundaryCirclePoint ⁻¹' B ∩ Ioc 0 (2*π))=0 := by
    apply measure_mono_null (t:=(Ioo 0 (2*π) ∩ angularCayleyCoordinate ⁻¹'
      ((Subtype.val : Icc (0 : ℝ) L → ℝ) '' A)) ∪ {2*π})
    · intro θ hθ
      by_cases he : θ=2*π
      · exact Or.inr he
      · apply Or.inl
        refine ⟨⟨hθ.2.1,lt_of_le_of_ne hθ.2.2 he⟩,?_⟩
        have hpoint : D.coordinate (boundaryCirclePoint θ)∈A ∧
            D.datum (boundaryCirclePoint θ)≠0 := hθ.1
        have hc := (D.coordinate_spec_of_datum_ne_zero hpoint.2).2.1
        change (D.coordinate (boundaryCirclePoint θ) : ℝ)=angularCayleyCoordinate θ at hc
        rw [mem_preimage,←hc]
        exact ⟨D.coordinate (boundaryCirclePoint θ),hpoint.1,rfl⟩
    · exact measure_union_null (volume_preimage_angularCayleyCoordinate hrealzero)
        (measure_singleton _)
  have hBzero : boundaryCircleMeasure B=0 := by
    rw [boundaryCircleMeasure,Measure.smul_apply,
      Measure.map_apply continuous_boundaryCirclePoint.measurable hB,
      Measure.restrict_apply (continuous_boundaryCirclePoint.measurable hB),hpar]
    simp
  have hae : ∀ᵐ ζ ∂boundaryCircleMeasure, D.coordinate ζ∈A → D.datum ζ=0 := by
    rw [ae_iff]
    convert hBzero using 1
    congr 1
    ext ζ
    simp only [B,mem_ofPred_eq,Classical.not_imp,mem_inter_iff,mem_preimage]
  change boundaryCayleyMeasure L D.radius_pos.le D.datum A=0
  rw [boundaryCayleyMeasure,
    Measure.map_apply (measurable_boundaryCayleyCoordinate L D.radius_pos.le) hA,
    withDensity_apply _ ((measurable_boundaryCayleyCoordinate L D.radius_pos.le) hA)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_mem ((measurable_boundaryCayleyCoordinate L D.radius_pos.le) hA)] with ζ hζ hm
  have hz : D.datum ζ=0 := hζ hm
  simp [boundaryCayleyWeight,hz]

/-- Inverse weighting preserves absolute continuity, including at the
singular endpoint where the weighted measure has no atom. -/
theorem bernsteinMeasure_absolutelyContinuous : D.bernsteinMeasure ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans D.measure_absolutelyContinuous

end Laguerre.UpperBoundaryData
