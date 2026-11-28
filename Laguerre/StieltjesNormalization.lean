import Laguerre.RootRepresentation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Normalizing a positive Stieltjes measure

If the positive resolvent integral of a finite measure on `[0,L]`
has a finite limit `c` at zero, and the measure gives no mass to zero,
then weighting by `1/t` produces a finite Bernstein measure of mass `c`.
The proof derives integrability from Fatou's lemma before using dominated
convergence. Thus integrability of the singular weight is a conclusion,
not a hidden premise of the representation argument.
-/

noncomputable section
namespace Laguerre
open MeasureTheory Set Filter Real
open scoped Topology

private abbrev StieltjesCut (L : ℝ) := Icc (0 : ℝ) L

/-- Resolvent kernels are integrable for positive real arguments. -/
theorem integrable_stieltjes_kernel {L s : ℝ} (ν : Measure (StieltjesCut L))
    [IsFiniteMeasure ν] (hs : 0 < s) :
    Integrable (fun t : StieltjesCut L => 1/(s+(t : ℝ))) ν := by
  have hc : Continuous (fun t : StieltjesCut L => 1/(s+(t : ℝ))) :=
    continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.prop.1).ne')
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A finite positive-axis resolvent limit forces integrability of `1/t`
and identifies its integral. Positivity holds almost everywhere, so
there is no unaccounted atom at zero. -/
theorem inverse_integrable_of_stieltjes_limit {L c : ℝ}
    (ν : Measure (StieltjesCut L)) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ (t : StieltjesCut L) ∂ν, 0 < (t : ℝ))
    (hlim : Tendsto (fun s : ℝ => ∫ t : StieltjesCut L, 1/(s+(t : ℝ)) ∂ν) (𝓝[>] 0) (𝓝 c)) :
    Integrable (fun t : StieltjesCut L => 1/(t : ℝ)) ν ∧
      (∫ t : StieltjesCut L, 1/(t : ℝ) ∂ν) = c := by
  let r : ℕ → ℝ := fun k => (1/2 : ℝ)^k
  let f : ℕ → StieltjesCut L → ℝ := fun k t => 1/(r k+(t : ℝ))
  let F : StieltjesCut L → ℝ := fun t => 1/(t : ℝ)
  have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrwithin : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hrpos⟩
  have hfi (k : ℕ) : Integrable (f k) ν := integrable_stieltjes_kernel ν (hrpos k)
  have hfnn (k : ℕ) : 0 ≤ᵐ[ν] f k := Eventually.of_forall fun t => by
    dsimp [f]
    exact div_nonneg zero_le_one (add_pos_of_pos_of_nonneg (hrpos k) t.prop.1).le
  have hFnn : 0 ≤ᵐ[ν] F := Eventually.of_forall fun t =>
    div_nonneg zero_le_one t.prop.1
  have hFm : AEStronglyMeasurable F ν :=
    (measurable_const.div measurable_subtype_coe).aestronglyMeasurable
  have hpoint : ∀ᵐ t ∂ν, Tendsto (fun k => f k t) atTop (𝓝 (F t)) := by
    filter_upwards [hpos] with t ht
    convert (tendsto_const_nhds (x := (1 : ℝ))).div (hr.add_const (t : ℝ))
        (by simpa only [zero_add] using ht.ne') using 1 <;>
      simp only [f, F, zero_add]
    funext k
    rfl
  have hpointE : ∀ᵐ t ∂ν,
      Tendsto (fun k => ENNReal.ofReal (f k t)) atTop (𝓝 (ENNReal.ofReal (F t))) :=
    hpoint.mono fun t ht => ENNReal.continuous_ofReal.tendsto _ |>.comp ht
  have hIntegral : Tendsto (fun k => ∫ t, f k t ∂ν) atTop (𝓝 c) := hlim.comp hrwithin
  have hIntegralE : Tendsto (fun k => ∫⁻ t, ENNReal.ofReal (f k t) ∂ν)
      atTop (𝓝 (ENNReal.ofReal c)) := by
    have hh := (ENNReal.continuous_ofReal.tendsto c).comp hIntegral
    simpa only [Function.comp_def, ofReal_integral_eq_lintegral_ofReal (hfi _) (hfnn _)] using hh
  have hfatou : (∫⁻ t, ENNReal.ofReal (F t) ∂ν) ≤ ENNReal.ofReal c := by
    calc
      _ = ∫⁻ t, liminf (fun k => ENNReal.ofReal (f k t)) atTop ∂ν :=
        lintegral_congr_ae (hpointE.mono fun t ht => ht.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ t, ENNReal.ofReal (f k t) ∂ν) atTop :=
        lintegral_liminf_le' (fun k => (hfi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = _ := hIntegralE.liminf_eq
  have hFint : Integrable F ν :=
    (lintegral_ofReal_ne_top_iff_integrable hFm hFnn).mp
      (ne_of_lt (hfatou.trans_lt ENNReal.ofReal_lt_top))
  have hdom (k : ℕ) : ∀ᵐ t ∂ν, ‖f k t‖ ≤ F t := by
    filter_upwards [hpos] with t ht
    have hnon : 0 ≤ f k t := div_nonneg zero_le_one
      (add_pos_of_pos_of_nonneg (hrpos k) t.prop.1).le
    rw [Real.norm_of_nonneg hnon]
    exact one_div_le_one_div_of_le ht (le_add_of_nonneg_left (hrpos k).le)
  have hDCT : Tendsto (fun k => ∫ t, f k t ∂ν) atTop (𝓝 (∫ t, F t ∂ν)) :=
    tendsto_integral_of_dominated_convergence F
      (fun k => (hfi k).aestronglyMeasurable) hFint hdom hpoint
  exact ⟨hFint, tendsto_nhds_unique hDCT hIntegral⟩

/-- The positive inverse-weighted measure used in Bernstein normalization. -/
def inverseWeightedMeasure {L : ℝ} (ν : Measure (StieltjesCut L)) :
    Measure (StieltjesCut L) :=
  ν.withDensity (fun t => ENNReal.ofReal (1/(t : ℝ)))

/-- The inverse-weighted measure is finite whenever its singular weight
is integrable. -/
theorem inverseWeightedMeasure_isFinite {L : ℝ} (ν : Measure (StieltjesCut L))
    (hfi : Integrable (fun t : StieltjesCut L => 1/(t : ℝ)) ν) :
    IsFiniteMeasure (inverseWeightedMeasure ν) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hfi.aestronglyMeasurable
    (Eventually.of_forall fun t => div_nonneg zero_le_one t.prop.1)).mpr hfi

/-- Its total mass is exactly the integral of the singular weight. -/
theorem inverseWeightedMeasure_mass {L : ℝ} (ν : Measure (StieltjesCut L))
    (hfi : Integrable (fun t : StieltjesCut L => 1/(t : ℝ)) ν) :
    inverseWeightedMeasure ν univ =
      ENNReal.ofReal (∫ t : StieltjesCut L, 1/(t : ℝ) ∂ν) := by
  rw [inverseWeightedMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun t => div_nonneg zero_le_one t.prop.1)).symm

/-- The exact conversion from the Stieltjes kernel to the Bernstein
kernel. The zero-atom condition is used in the pointwise cancellation. -/
theorem bernsteinExcess_inverseWeightedMeasure {L s : ℝ}
    (ν : Measure (StieltjesCut L)) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ (t : StieltjesCut L) ∂ν, 0 < (t : ℝ))
    (hfi : Integrable (fun t : StieltjesCut L => 1/(t : ℝ)) ν) (hs : 0 < s) :
    bernsteinExcess (inverseWeightedMeasure ν) s =
      (∫ t : StieltjesCut L, 1/(t : ℝ) ∂ν) -
        ∫ t : StieltjesCut L, 1/(s+(t : ℝ)) ∂ν := by
  unfold bernsteinExcess inverseWeightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun t : StieltjesCut L => ENNReal.ofReal (1/(t : ℝ))) from
      (measurable_const.div measurable_subtype_coe).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_sub hfi (integrable_stieltjes_kernel ν hs)]
  apply integral_congr_ae
  filter_upwards [hpos] with t ht
  rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one ht.le), smul_eq_mul]
  have hden : s+(t : ℝ) ≠ 0 := (add_pos hs ht).ne'
  field_simp
  ring

/-- A finite resolvent limit supplies a finite positive Bernstein measure,
its exact mass, and its transform. No integrability premise remains. -/
theorem bernstein_measure_of_stieltjes_limit {L c : ℝ}
    (ν : Measure (StieltjesCut L)) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ (t : StieltjesCut L) ∂ν, 0 < (t : ℝ))
    (hlim : Tendsto (fun s : ℝ => ∫ t : StieltjesCut L, 1/(s+(t : ℝ)) ∂ν)
      (𝓝[>] 0) (𝓝 c)) :
    IsFiniteMeasure (inverseWeightedMeasure ν) ∧
      inverseWeightedMeasure ν univ = ENNReal.ofReal c ∧
      ∀ s : ℝ, 0 < s → bernsteinExcess (inverseWeightedMeasure ν) s =
        c - ∫ t : StieltjesCut L, 1/(s+(t : ℝ)) ∂ν := by
  obtain ⟨hfi, hmass⟩ := inverse_integrable_of_stieltjes_limit ν hpos hlim
  refine ⟨inverseWeightedMeasure_isFinite ν hfi, ?_, ?_⟩
  · rw [inverseWeightedMeasure_mass ν hfi, hmass]
  · intro s hs
    rw [bernsteinExcess_inverseWeightedMeasure ν hpos hfi hs, hmass]

end Laguerre
