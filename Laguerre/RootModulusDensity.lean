import Laguerre.BoundaryCayleyJacobian
import Laguerre.HalfPlaneSchwarz
import Laguerre.HalfPlaneBernstein
import Laguerre.RootModulusStieltjes
import Laguerre.RootBoundaryDensity

/-!
# The exact boundary density of the root-modulus measure

The angular Cayley coordinate maps one open turn bijectively onto the
real axis and has absolute Jacobian `(1+T^2)/2`. Changing variables in
the weighted circle measure identifies the Stieltjes density as
`Im(F(-t))/π`, and the Bernstein density as `Im(F(-t))/(π*t)`.

For the actual normalized Laguerre modulus this identifies the
constructed measure with `rootBoundaryCandidateMeasure`. The explicit
candidate therefore has the proved transform and exact Hermite mass.
The branch-specific exact support is proved subsequently in
`RootModulusExactSupport`, using the exact boundary-label count.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Real MeasureTheory Metric
open scoped Topology ENNReal

lemma diskCayley_real_mem_sphere (x : ℝ) : diskCayley (x : ℂ) ∈ sphere (0 : ℂ) 1 := by
  have hden : (x : ℂ)+I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  rw [mem_sphere, dist_zero_right, diskCayley, norm_div]
  apply (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)).mpr
  have hsq : ‖(x : ℂ)-I‖^2 = ‖(x : ℂ)+I‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  nlinarith [norm_nonneg ((x : ℂ)-I), norm_nonneg ((x : ℂ)+I)]

lemma image_angularCayleyCoordinate_Ioo :
    angularCayleyCoordinate '' Ioo 0 (2*π) = univ := by
  apply Set.eq_univ_of_forall
  intro t
  have hden : -(t : ℂ)+I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hmem : diskCayley (-(t : ℂ)) ∈ circleMap 0 1 '' Ioc 0 (2*π) := by
    rw [image_circleMap_Ioc]
    simpa using diskCayley_real_mem_sphere (-t)
  obtain ⟨θ,hθ,hθeq⟩ := hmem
  have hne : θ ≠ 2*π := by
    intro he
    subst θ
    have hc : circleMap 0 1 (2*π)=1 := by
      simp [circleMap, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
    exact diskCayley_ne_one hden (hθeq.symm.trans hc)
  refine ⟨θ,⟨hθ.1,lt_of_le_of_ne hθ.2 hne⟩,?_⟩
  simp only [angularCayleyCoordinate,hθeq,upperCayley_diskCayley hden,neg_re,ofReal_re,
    neg_neg]

lemma angularCayley_abs_jacobian {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    |-1/(1-Real.cos θ)| = (1+angularCayleyCoordinate θ^2)/2 := by
  have hd := angularCayley_den_pos hθ
  rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hd),angularCayleyCoordinate_eq]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma lintegral_angularCayley_density (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t = ∫⁻ θ in Ioo 0 (2*π),
      ENNReal.ofReal ((1+angularCayleyCoordinate θ^2)/2) * g (angularCayleyCoordinate θ) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_angularCayleyCoordinate hθ).hasDerivWithinAt)
    strictAntiOn_angularCayleyCoordinate.injOn g
  rw [image_angularCayleyCoordinate_Ioo,Measure.restrict_univ] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [angularCayley_abs_jacobian hθ]


namespace UpperBoundaryData
variable {L : ℝ} (D : UpperBoundaryData L)
local instance : MeasureSpace (Icc (0 : ℝ) L) := Measure.Subtype.measureSpace

lemma datum_circlePoint (θ : ℝ) :
    D.datum (boundaryCirclePoint θ) = (D.f (-(angularCayleyCoordinate θ : ℂ))).im := by
  by_cases he : circleMap 0 1 θ=1
  · have hz := D.positive_real 0 (le_refl 0)
    simpa [datum,boundaryCirclePoint,upperCayleyExtension,he,angularCayleyCoordinate,
      upperCayley] using hz.symm
  · have he' : (boundaryCirclePoint θ : ℂ)≠1 := he
    rw [datum,upperCayleyExtension,if_neg he',upperCayley_circle_real]
    congr 2
    simp [angularCayleyCoordinate,boundaryCirclePoint]

lemma continuous_boundary_imaginary : Continuous (fun t : ℝ => (D.f (-(t : ℂ))).im) := by
  have hc : ContinuousOn D.f {z : ℂ | 0≤z.im} := by
    simpa only [Complex.closure_setOfPred_lt_im] using D.holomorphic.continuousOn
  exact Complex.continuous_im.comp (hc.comp_continuous Complex.continuous_ofReal.neg
    (fun _ => by simp))

lemma measure_eq_boundary_density :
    D.measure = volume.withDensity
      (fun t : Icc (0 : ℝ) L => ENNReal.ofReal ((D.f (-(t : ℂ))).im / π)) := by
  let P := projIcc 0 L D.radius_pos.le
  let v := fun t : ℝ => (D.f (-(t : ℂ))).im
  have hv : Measurable v := D.continuous_boundary_imaginary.measurable
  have hv0 (t : ℝ) : 0≤v t := by simpa [v] using D.nonneg (-t)
  have hw : Measurable (fun ζ : BoundaryCircle =>
      ENNReal.ofReal (boundaryCayleyWeight L D.radius_pos.le D.datum ζ)) :=
    ((measurable_const.add ((measurable_subtype_coe.comp D.measurable_coordinate).pow_const 2)).mul
      D.continuous_datum.measurable).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro g hg
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (v t/π)*g (P t)
  have hpoint (θ : ℝ) :
      ENNReal.ofReal ((2*π)⁻¹) *
        (ENNReal.ofReal (boundaryCayleyWeight L D.radius_pos.le D.datum (boundaryCirclePoint θ)) *
          g (D.coordinate (boundaryCirclePoint θ))) =
        ENNReal.ofReal ((1+angularCayleyCoordinate θ^2)/2) * F (angularCayleyCoordinate θ) := by
    have hc : D.coordinate (boundaryCirclePoint θ)=P (angularCayleyCoordinate θ) := rfl
    have hu : D.datum (boundaryCirclePoint θ)=v (angularCayleyCoordinate θ) := D.datum_circlePoint θ
    by_cases hz : v (angularCayleyCoordinate θ)=0
    · simp [boundaryCayleyWeight,hu,hz,F]
    · have hval := (D.coordinate_spec_of_datum_ne_zero (hu.trans_ne hz)).2.1
      change (D.coordinate (boundaryCirclePoint θ) : ℝ)=angularCayleyCoordinate θ at hval
      have hr : (2*π)⁻¹ * ((1+(D.coordinate (boundaryCirclePoint θ):ℝ)^2)*v (angularCayleyCoordinate θ)) =
          ((1+angularCayleyCoordinate θ^2)/2)*(v (angularCayleyCoordinate θ)/π) := by
        rw [hval]
        field_simp
      have he : ENNReal.ofReal ((2*π)⁻¹) *
          ENNReal.ofReal ((1+(D.coordinate (boundaryCirclePoint θ):ℝ)^2)*v (angularCayleyCoordinate θ)) =
          ENNReal.ofReal ((1+angularCayleyCoordinate θ^2)/2) *
            ENNReal.ofReal (v (angularCayleyCoordinate θ)/π) := by
        calc
          _ = ENNReal.ofReal ((2*π)⁻¹ *
              ((1+(D.coordinate (boundaryCirclePoint θ):ℝ)^2)*v (angularCayleyCoordinate θ))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
          _ = _ := congrArg ENNReal.ofReal hr
          _ = _ := ENNReal.ofReal_mul (by positivity)
      change ENNReal.ofReal ((2*π)⁻¹) *
        (ENNReal.ofReal ((1+(D.coordinate (boundaryCirclePoint θ):ℝ)^2)*D.datum (boundaryCirclePoint θ))*
          g (D.coordinate (boundaryCirclePoint θ))) = _
      rw [hu,←mul_assoc,he,hc,mul_assoc]
  have hstart : (∫⁻ t, g t ∂D.measure) = ∫⁻ t, F t := by
    calc
      (∫⁻ t, g t ∂D.measure) = ∫⁻ ζ : BoundaryCircle,
          ENNReal.ofReal (boundaryCayleyWeight L D.radius_pos.le D.datum ζ)*g (D.coordinate ζ)
            ∂boundaryCircleMeasure := by
        rw [measure,boundaryCayleyMeasure,lintegral_map hg (measurable_boundaryCayleyCoordinate ..)]
        exact lintegral_withDensity_eq_lintegral_mul _ hw (hg.comp D.measurable_coordinate)
      _ = ENNReal.ofReal ((2*π)⁻¹) * ∫⁻ θ in Ioc 0 (2*π),
          ENNReal.ofReal (boundaryCayleyWeight L D.radius_pos.le D.datum (boundaryCirclePoint θ))*
            g (D.coordinate (boundaryCirclePoint θ)) := by
        rw [boundaryCircleMeasure,lintegral_smul_measure,smul_eq_mul]
        congr 1
        exact lintegral_map (hw.mul (hg.comp D.measurable_coordinate))
          continuous_boundaryCirclePoint.measurable
      _ = ∫⁻ θ in Ioo 0 (2*π),
          ENNReal.ofReal ((1+angularCayleyCoordinate θ^2)/2)*F (angularCayleyCoordinate θ) := by
        rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hmeas : Measurable (fun θ =>
            ENNReal.ofReal (boundaryCayleyWeight L D.radius_pos.le D.datum (boundaryCirclePoint θ))*
              g (D.coordinate (boundaryCirclePoint θ))) :=
          (hw.mul (hg.comp D.measurable_coordinate)).comp continuous_boundaryCirclePoint.measurable
        rw [←lintegral_const_mul _ hmeas]
        exact lintegral_congr hpoint
      _ = ∫⁻ t, F t := (lintegral_angularCayley_density F).symm
  rw [hstart]
  change (∫⁻ t, F t) = ∫⁻ t, g t ∂volume.withDensity
    (fun t : Icc (0 : ℝ) L => ENNReal.ofReal (v t/π))
  have hd : Measurable (fun t : Icc (0 : ℝ) L => ENNReal.ofReal (v t/π)) :=
    ((hv.comp measurable_subtype_coe).div_const π).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
  have hrestrict : (∫⁻ t, F t) = ∫⁻ t in Icc 0 L, F t := by
    rw [←lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro t
    by_cases ht : t∈Icc 0 L
    · simp [ht]
    · have hz : v t=0 := by
        rcases not_and_or.mp ht with hl | hu
        · simpa [v] using D.positive_real (-t) (by linarith)
        · simpa [v] using D.tail_real (-t) (by linarith)
      simp [F,hz,ht]
  rw [hrestrict,←lintegral_subtype_comap measurableSet_Icc]
  apply lintegral_congr
  intro t
  dsimp [F,P]
  rw [projIcc_of_mem D.radius_pos.le t.property]

lemma bernsteinMeasure_eq_boundary_density :
    D.bernsteinMeasure = volume.withDensity
      (fun t : Icc (0 : ℝ) L => ENNReal.ofReal ((D.f (-(t : ℂ))).im / (π*(t : ℝ)))) := by
  have hd : Measurable (fun t : Icc (0 : ℝ) L => ENNReal.ofReal ((D.f (-(t : ℂ))).im/π)) :=
    ((D.continuous_boundary_imaginary.measurable.comp measurable_subtype_coe).div_const π).ennreal_ofReal
  have hi : Measurable (fun t : Icc (0 : ℝ) L => ENNReal.ofReal (1/(t : ℝ))) :=
    (measurable_const.div measurable_subtype_coe).ennreal_ofReal
  rw [bernsteinMeasure,inverseWeightedMeasure,D.measure_eq_boundary_density,←withDensity_mul _ hd hi]
  congr 1
  funext t
  dsimp only [Pi.mul_apply]
  rw [←ENNReal.ofReal_mul (div_nonneg (by simpa using D.nonneg (-(t : ℝ))) Real.pi_pos.le)]
  congr 1
  rw [div_mul_div_comm,mul_one]

end UpperBoundaryData

local instance {L : ℝ} : MeasureSpace (Icc (0 : ℝ) L) := Measure.Subtype.measureSpace

/-- The positive Bernstein measure constructed by Schwarz reconstruction is
exactly the manuscript's boundary-density candidate. This identifies its
Radon--Nikodym density but does not assert a branch-specific exact support. -/
theorem actualRootModulus_bernsteinMeasure_eq_candidate {n : ℕ} (hn : 2≤n)
    {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    (actualRootModulusBoundaryData hn hf hg hq hr hreal hlim).bernsteinMeasure =
      rootBoundaryCandidateMeasure n q := by
  rw [UpperBoundaryData.bernsteinMeasure_eq_boundary_density]
  unfold rootBoundaryCandidateMeasure
  congr 1
  funext t
  congr 1
  change (upperSlitExtension q (-(t : ℂ)) - (-(t : ℂ))).im / (π*(t : ℝ)) = _
  simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero]
  rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
  rfl

/-- The explicit boundary-density measure has the exact Hermite mass
and represents the actual positive-axis modulus excess. -/
theorem actualRootModulus_candidate_spec {n : ℕ} (hn : 2≤n)
    {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    IsFiniteMeasure (rootBoundaryCandidateMeasure n q) ∧
      rootBoundaryCandidateMeasure n q univ = ENNReal.ofReal θ ∧
      ∀ s : ℝ, 0<s → (q s).re-s=bernsteinExcess (rootBoundaryCandidateMeasure n q) s := by
  let D := actualRootModulusBoundaryData hn hf hg hq hr hreal hlim
  have he (s : ℝ) (hs : 0<s) : (D.f s).re=(q s).re-s := by
    change (upperSlitExtension q (s : ℂ)-(s : ℂ)).re=_
    rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hs)]
    rfl
  have hz : Tendsto (fun s : ℝ => (D.f s).re) (𝓝[>] 0) (𝓝 0) := by
    apply (modulus_excess_tendsto_zero (by omega : 0<n) hf hg hq hr).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s hs).symm
  have hspec := D.bernsteinMeasure_spec hz
  have hident : D.bernsteinMeasure=rootBoundaryCandidateMeasure n q :=
    actualRootModulus_bernsteinMeasure_eq_candidate hn hf hg hq hr hreal hlim
  rw [hident] at hspec
  refine ⟨hspec.1,hspec.2.1,fun s hs => ?_⟩
  rw [←he s hs]
  exact hspec.2.2 s hs

end Laguerre
