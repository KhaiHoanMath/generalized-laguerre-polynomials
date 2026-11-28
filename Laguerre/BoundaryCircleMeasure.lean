import Laguerre.HalfPlaneCompactification
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.ProjIcc

/-!
# Positive measures transported from a circle boundary

The normalized angular measure is defined explicitly. A nonnegative
continuous boundary datum gives a finite positive measure on a compact
real interval by weighted Cayley transport. The clipping of the Cayley
coordinate makes the map globally defined; applications prove that the
datum vanishes wherever clipping changes the actual coordinate.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Metric Real MeasureTheory
open scoped Topology

abbrev BoundaryCircle := sphere (0 : ℂ) 1

def boundaryCirclePoint (θ : ℝ) : BoundaryCircle :=
  ⟨circleMap 0 1 θ, by simp⟩

theorem continuous_boundaryCirclePoint : Continuous boundaryCirclePoint := by
  apply Continuous.subtype_mk
  exact continuous_circleMap 0 1

/-- Normalized angular measure, with total angular interval `2π`. -/
def boundaryCircleMeasure : Measure BoundaryCircle :=
  ENNReal.ofReal ((2*π)⁻¹) •
    Measure.map boundaryCirclePoint (volume.restrict (Ioc 0 (2*π)))

instance boundaryCircleMeasure_isFinite : IsFiniteMeasure boundaryCircleMeasure := by
  unfold boundaryCircleMeasure
  apply Measure.smul_finite
  exact ENNReal.ofReal_ne_top

/-- Integrating against normalized angular measure is the circle average. -/
theorem integral_boundaryCircleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℂ → E}
    (hF : StronglyMeasurable (fun ζ : BoundaryCircle => F ζ)) :
    (∫ ζ : BoundaryCircle, F ζ ∂boundaryCircleMeasure) = circleAverage F 0 1 := by
  rw [boundaryCircleMeasure,integral_smul_measure,
    integral_map_of_stronglyMeasurable continuous_boundaryCirclePoint.measurable hF,
    ENNReal.toReal_ofReal (by positivity : 0≤(2*π)⁻¹)]
  rw [circleAverage,intervalIntegral.integral_of_le (by positivity : (0 : ℝ)≤2*π)]
  rfl

/-- The compactified negative real boundary coordinate. -/
def boundaryCayleyCoordinate (L : ℝ) (hL : 0≤L) (ζ : BoundaryCircle) : Icc (0 : ℝ) L :=
  projIcc 0 L hL (-(upperCayley ζ).re)

theorem measurable_boundaryCayleyCoordinate (L : ℝ) (hL : 0≤L) :
    Measurable (boundaryCayleyCoordinate L hL) := by
  unfold boundaryCayleyCoordinate upperCayley
  exact continuous_projIcc.measurable.comp
    (Complex.measurable_re.comp
      ((measurable_const.mul (measurable_const.add measurable_subtype_coe)).div
        (measurable_const.sub measurable_subtype_coe))).neg

def boundaryCayleyWeight (L : ℝ) (hL : 0≤L) (u : BoundaryCircle → ℝ)
    (ζ : BoundaryCircle) : ℝ :=
  (1+(boundaryCayleyCoordinate L hL ζ : ℝ)^2)*u ζ

theorem integrable_boundaryCayleyWeight {L : ℝ} (hL : 0≤L)
    {u : BoundaryCircle → ℝ} (hu : Continuous u) :
    Integrable (boundaryCayleyWeight L hL u) boundaryCircleMeasure := by
  have hi := hu.integrable_of_hasCompactSupport
    (μ:=boundaryCircleMeasure) (HasCompactSupport.of_compactSpace _)
  have hc := (measurable_subtype_coe.comp (measurable_boundaryCayleyCoordinate L hL))
  apply hi.bdd_mul ((measurable_const.add (hc.pow_const 2)).aestronglyMeasurable)
  apply ae_of_all
  intro ζ
  have hp := (boundaryCayleyCoordinate L hL ζ).property
  change ‖1+(boundaryCayleyCoordinate L hL ζ : ℝ)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (show 1+(boundaryCayleyCoordinate L hL ζ : ℝ)^2≤1+L^2 by nlinarith [hp.1,hp.2])

/-- Positive Cayley transport of the circle boundary datum. -/
def boundaryCayleyMeasure (L : ℝ) (hL : 0≤L) (u : BoundaryCircle → ℝ) :
    Measure (Icc (0 : ℝ) L) :=
  Measure.map (boundaryCayleyCoordinate L hL)
    (boundaryCircleMeasure.withDensity (fun ζ => ENNReal.ofReal (boundaryCayleyWeight L hL u ζ)))

theorem boundaryCayleyMeasure_isFinite {L : ℝ} (hL : 0≤L)
    {u : BoundaryCircle → ℝ} (hu : Continuous u) (hu0 : ∀ ζ, 0≤u ζ) :
    IsFiniteMeasure (boundaryCayleyMeasure L hL u) := by
  have hi := integrable_boundaryCayleyWeight hL hu
  have hw : ∀ ζ, 0≤boundaryCayleyWeight L hL u ζ := by
    intro ζ
    exact mul_nonneg (by positivity) (hu0 ζ)
  have : IsFiniteMeasure (boundaryCircleMeasure.withDensity
      (fun ζ => ENNReal.ofReal (boundaryCayleyWeight L hL u ζ))) :=
    isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (ae_of_all _ hw)).mpr hi)
  unfold boundaryCayleyMeasure
  infer_instance

/-- The integral identity for the weighted pushforward. -/
theorem integral_boundaryCayleyMeasure {L : ℝ} (hL : 0≤L)
    {u : BoundaryCircle → ℝ} (hu : Measurable u) (hu0 : ∀ ζ, 0≤u ζ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Icc (0 : ℝ) L → E} (hF : StronglyMeasurable F) :
    (∫ t, F t ∂boundaryCayleyMeasure L hL u) =
      ∫ ζ, boundaryCayleyWeight L hL u ζ • F (boundaryCayleyCoordinate L hL ζ)
        ∂boundaryCircleMeasure := by
  rw [boundaryCayleyMeasure,
    integral_map_of_stronglyMeasurable (measurable_boundaryCayleyCoordinate L hL) hF,
    integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    apply ae_of_all
    intro ζ
    dsimp only
    rw [ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (hu0 ζ)
  · apply Measurable.ennreal_ofReal
    unfold boundaryCayleyWeight
    exact (measurable_const.add
      ((measurable_subtype_coe.comp (measurable_boundaryCayleyCoordinate L hL)).pow_const 2)).mul hu
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

/-- If the datum vanishes over the zero coordinate, the pushforward has
no atom at zero. No non-atomicity premise on the source measure is needed. -/
theorem boundaryCayleyMeasure_zero_atom {L : ℝ} (hL : 0≤L)
    {u : BoundaryCircle → ℝ}
    (hzero : ∀ ζ, (boundaryCayleyCoordinate L hL ζ : ℝ)=0 → u ζ=0) :
    boundaryCayleyMeasure L hL u {t | (t : ℝ)=0}=0 := by
  have hm : MeasurableSet {t : Icc (0 : ℝ) L | (t : ℝ)=0} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  rw [boundaryCayleyMeasure,Measure.map_apply (measurable_boundaryCayleyCoordinate L hL) hm,
    withDensity_apply _ ((measurable_boundaryCayleyCoordinate L hL) hm)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem ((measurable_boundaryCayleyCoordinate L hL) hm)] with ζ hζ
  have hz : (boundaryCayleyCoordinate L hL ζ : ℝ)=0 := hζ
  simp [boundaryCayleyWeight,hzero ζ hz]

end Laguerre
