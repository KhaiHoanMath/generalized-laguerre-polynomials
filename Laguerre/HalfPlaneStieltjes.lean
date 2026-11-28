import Laguerre.HalfPlaneSchwarz
import Laguerre.BoundaryCircleMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stieltjes measure from compact imaginary boundary support

A holomorphic upper-half-plane function with a real limit at infinity,
nonnegative boundary imaginary part, and that imaginary part supported
on a compact negative interval is represented by a finite positive
Stieltjes measure. The measure is built by Cayley transport of the
continuous circle boundary datum. No existence-of-measure hypothesis
is part of the input.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Metric Real MeasureTheory
open scoped Topology

/-- Analytic and boundary data, with no representing measure supplied. -/
structure UpperBoundaryData (L : ℝ) where
  radius_pos : 0<L
  f : ℂ → ℂ
  limit : ℝ
  holomorphic : DiffContOnCl ℂ f {z : ℂ | 0<z.im}
  infinity : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0<z.im}) (𝓝 (limit : ℂ))
  nonneg : ∀ x : ℝ, 0≤(f x).im
  positive_real : ∀ x : ℝ, 0≤x → (f x).im=0
  tail_real : ∀ x : ℝ, x≤-L → (f x).im=0

namespace UpperBoundaryData
variable {L : ℝ} (D : UpperBoundaryData L)

def datum (ζ : BoundaryCircle) : ℝ :=
  (upperCayleyExtension D.f (D.limit : ℂ) ζ).im

def coordinate (ζ : BoundaryCircle) : Icc (0 : ℝ) L :=
  boundaryCayleyCoordinate L D.radius_pos.le ζ

def measure : Measure (Icc (0 : ℝ) L) :=
  boundaryCayleyMeasure L D.radius_pos.le D.datum

theorem continuous_datum : Continuous D.datum := by
  have hc := (diffContOnCl_upperCayleyExtension D.holomorphic D.infinity).continuousOn
  rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ)≠0)] at hc
  exact Complex.continuous_im.comp
    (hc.comp_continuous continuous_subtype_val (fun ζ => sphere_subset_closedBall ζ.property))

theorem upperCayley_circle_im (ζ : BoundaryCircle) : (upperCayley ζ).im=0 := by
  have hn : ‖(ζ : ℂ)‖=1 := by simpa only [mem_sphere,dist_zero_right] using ζ.property
  rw [upperCayley_im,Complex.normSq_eq_norm_sq,hn]
  norm_num

theorem upperCayley_circle_real (ζ : BoundaryCircle) :
    upperCayley ζ=((upperCayley ζ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using upperCayley_circle_im ζ

theorem datum_nonneg (ζ : BoundaryCircle) : 0≤D.datum ζ := by
  by_cases he : (ζ : ℂ)=1
  · simp [datum,he]
  · rw [datum,upperCayleyExtension,if_neg he,upperCayley_circle_real ζ]
    exact D.nonneg _

/-- Nonzero boundary datum lies strictly inside the negative support
interval, so the clipping of the Cayley coordinate does not change it. -/
theorem coordinate_spec_of_datum_ne_zero {ζ : BoundaryCircle} (hu : D.datum ζ≠0) :
    (ζ : ℂ)≠1 ∧
    (D.coordinate ζ : ℝ)=-(upperCayley ζ).re ∧
    0<(D.coordinate ζ : ℝ) ∧ (D.coordinate ζ : ℝ)<L := by
  have he : (ζ : ℂ)≠1 := by
    intro h
    apply hu
    simp [datum,h]
  have hu' : (D.f ((upperCayley ζ).re : ℂ)).im≠0 := by
    rw [datum,upperCayleyExtension,if_neg he] at hu
    rw [upperCayley_circle_real ζ] at hu
    exact hu
  have hx : (upperCayley ζ).re<0 := by
    by_contra h
    exact hu' (D.positive_real _ (le_of_not_gt h))
  have hl : -L<(upperCayley ζ).re := by
    by_contra h
    exact hu' (D.tail_real _ (le_of_not_gt h))
  have ht : -(upperCayley ζ).re∈Icc (0 : ℝ) L := ⟨by linarith,by linarith⟩
  have hc : (D.coordinate ζ : ℝ)=-(upperCayley ζ).re := by
    simp only [coordinate,boundaryCayleyCoordinate,projIcc_of_mem D.radius_pos.le ht]
  exact ⟨he,hc,by rw [hc]; linarith,by rw [hc]; linarith⟩

instance measure_isFinite : IsFiniteMeasure D.measure :=
  boundaryCayleyMeasure_isFinite D.radius_pos.le D.continuous_datum D.datum_nonneg

theorem measure_zero_atom : D.measure {t | (t : ℝ)=0}=0 := by
  apply boundaryCayleyMeasure_zero_atom
  intro ζ hz
  by_contra hu
  have hp := (D.coordinate_spec_of_datum_ne_zero hu).2.2.1
  change (D.coordinate ζ : ℝ)=0 at hz
  linarith

theorem measurable_coordinate : Measurable D.coordinate :=
  measurable_boundaryCayleyCoordinate L D.radius_pos.le

theorem integrable_coordinate_datum :
    Integrable (fun ζ : BoundaryCircle => (D.coordinate ζ : ℝ)*D.datum ζ)
      boundaryCircleMeasure := by
  apply (D.continuous_datum.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).bdd_mul
      ((measurable_subtype_coe.comp D.measurable_coordinate).aestronglyMeasurable)
  exact ae_of_all _ fun ζ => by
    change ‖(D.coordinate ζ : ℝ)‖≤L
    rw [Real.norm_eq_abs,abs_of_nonneg (D.coordinate ζ).property.1]
    exact (D.coordinate ζ).property.2

/-- The real additive constant before its identification by the infinity
limit. -/
def constant : ℝ := (D.f I).re +
  ∫ ζ : BoundaryCircle, (D.coordinate ζ : ℝ)*D.datum ζ ∂boundaryCircleMeasure

theorem schwarz_kernel_identity {w : ℂ} (hw : 0<w.im) (ζ : BoundaryCircle) :
    I*(herglotzRieszKernel 0 (diskCayley w) ζ * (D.datum ζ : ℂ)) =
      (((D.coordinate ζ : ℝ)*D.datum ζ : ℝ) : ℂ) -
      boundaryCayleyWeight L D.radius_pos.le D.datum ζ •
        (1/(w+(D.coordinate ζ : ℝ))) := by
  by_cases hu : D.datum ζ=0
  · simp [hu,boundaryCayleyWeight]
  obtain ⟨he,hcoord,_,_⟩ := D.coordinate_spec_of_datum_ne_zero hu
  have hC : upperCayley ζ=-((D.coordinate ζ : ℝ) : ℂ) := by
    rw [upperCayley_circle_real ζ,hcoord]
    simp
  have hζ : diskCayley (-((D.coordinate ζ : ℝ) : ℂ))=(ζ : ℂ) := by
    rw [←hC]
    exact diskCayley_upperCayley he
  have hwi : w+I≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [add_im,I_im,zero_im] at hh
    linarith
  have hwt : w+((D.coordinate ζ : ℝ) : ℂ)≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [add_im,ofReal_im,zero_im,add_zero] at hh
    linarith
  have hker : I*herglotzRieszKernel 0 (diskCayley w) ζ =
      ((D.coordinate ζ : ℝ) : ℂ)-(1+((D.coordinate ζ : ℝ) : ℂ)^2)/
        (w+((D.coordinate ζ : ℝ) : ℂ)) := by
    rw [←hζ]
    exact cayley_schwarz_kernel hwi hwt
  rw [←mul_assoc,hker]
  simp only [boundaryCayleyWeight,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  change _ = _-((1+((D.coordinate ζ : ℝ) : ℂ)^2)*(D.datum ζ : ℂ))*
    (1/(w+((D.coordinate ζ : ℝ) : ℂ)))
  ring

theorem continuous_resolvent {w : ℂ} (hw : 0<w.im) :
    Continuous (fun t : Icc (0 : ℝ) L => 1/(w+(t : ℝ))) := by
  apply continuous_const.div (continuous_const.add
    (Complex.continuous_ofReal.comp continuous_subtype_val))
  intro t
  change w+((t : ℝ) : ℂ)≠0
  intro he
  have hh := congrArg Complex.im he
  simp only [add_im,ofReal_im,zero_im,add_zero] at hh
  linarith

theorem integrable_weighted_resolvent {w : ℂ} (hw : 0<w.im) :
    Integrable (fun ζ : BoundaryCircle =>
      boundaryCayleyWeight L D.radius_pos.le D.datum ζ •
        (1/(w+(D.coordinate ζ : ℝ)))) boundaryCircleMeasure := by
  have hm : AEStronglyMeasurable (fun ζ : BoundaryCircle => 1/(w+(D.coordinate ζ : ℝ)))
      boundaryCircleMeasure :=
    ((continuous_resolvent hw).measurable.comp D.measurable_coordinate).aestronglyMeasurable
  apply (integrable_boundaryCayleyWeight D.radius_pos.le D.continuous_datum).smul_bdd
    (1/w.im) hm
  apply ae_of_all
  intro ζ
  have hl : w.im≤‖w+((D.coordinate ζ : ℝ) : ℂ)‖ := by
    have hh := Complex.abs_im_le_norm (w+((D.coordinate ζ : ℝ) : ℂ))
    simpa only [add_im,ofReal_im,add_zero,abs_of_pos hw] using hh
  rw [norm_div,norm_one]
  exact one_div_le_one_div_of_le hw hl

/-- The constructed finite measure gives the full complex Stieltjes
identity in the open upper half-plane. -/
theorem stieltjes_upper {w : ℂ} (hw : 0<w.im) :
    D.f w = (D.constant : ℂ) - ∫ t, 1/(w+(t : ℝ)) ∂D.measure := by
  have hform := upperHalfPlane_schwarz_formula D.holomorphic D.infinity hw
  have hc : ContinuousOn (fun ζ => herglotzRieszKernel 0 (diskCayley w) ζ *
      ((upperCayleyExtension D.f (D.limit : ℂ) ζ).im : ℂ)) (sphere (0 : ℂ) 1) := by
    have hk : ContinuousOn (herglotzRieszKernel 0 (diskCayley w)) (sphere (0 : ℂ) 1) := by
      simpa using continuousOn_herglotzRieszKernel_sphere (diskCayley_mem_ball hw)
    apply hk.mul
    have hf := (diffContOnCl_upperCayleyExtension D.holomorphic D.infinity).continuousOn
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ)≠0)] at hf
    exact Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn (hf.mono sphere_subset_closedBall))
  rw [←integral_boundaryCircleMeasure hc.domRestrict.stronglyMeasurable] at hform
  rw [←integral_const_mul] at hform
  have hint : (∫ ζ : BoundaryCircle,
      I*(herglotzRieszKernel 0 (diskCayley w) ζ * (D.datum ζ : ℂ))
        ∂boundaryCircleMeasure) =
      ((∫ ζ : BoundaryCircle, (D.coordinate ζ : ℝ)*D.datum ζ
          ∂boundaryCircleMeasure : ℝ) : ℂ) -
        ∫ t, 1/(w+(t : ℝ)) ∂D.measure := by
    rw [integral_congr_ae (ae_of_all _ (D.schwarz_kernel_identity hw))]
    calc
      _ = (∫ ζ : BoundaryCircle, (((D.coordinate ζ : ℝ)*D.datum ζ : ℝ) : ℂ)
          ∂boundaryCircleMeasure) -
          ∫ ζ : BoundaryCircle, boundaryCayleyWeight L D.radius_pos.le D.datum ζ •
            (1/(w+(D.coordinate ζ : ℝ))) ∂boundaryCircleMeasure :=
        integral_sub D.integrable_coordinate_datum.ofReal (D.integrable_weighted_resolvent hw)
      _ = _ := by
        rw [integral_complex_ofReal]
        congr 1
        symm
        exact integral_boundaryCayleyMeasure D.radius_pos.le D.continuous_datum.measurable
          D.datum_nonneg (continuous_resolvent hw).stronglyMeasurable
  change D.f w = (D.f I).re + (∫ ζ : BoundaryCircle,
    I*(herglotzRieszKernel 0 (diskCayley w) ζ * (D.datum ζ : ℂ))
      ∂boundaryCircleMeasure) at hform
  rw [hint] at hform
  rw [hform]
  simp only [constant,Complex.ofReal_add]
  ring

end UpperBoundaryData
end Laguerre
