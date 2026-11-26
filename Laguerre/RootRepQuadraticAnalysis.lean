import Laguerre.RootRepQuadratic
import Laguerre.BernsteinAnalysis
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The quadratic root-modulus theorem, including its analytic consequences

The explicit absolutely continuous representing measure has total mass `1/2`.
It is the unique finite measure representing the quadratic root modulus.
Its excess is smooth, strictly increasing and strictly concave, and every
positive-order derivative has the strict sign prescribed by the Bernstein
representation. The same positive-mass argument applies to any nonzero
absolutely continuous measure on a compact nonnegative interval.
-/

namespace Laguerre

open MeasureTheory Set Filter Polynomial Real
open scoped Topology ContDiff

attribute [local instance] Measure.Subtype.measureSpace

/-- An absolutely continuous nonzero measure on a nonnegative interval has
positive mass away from zero. No positivity assumption on a density is needed. -/
theorem positive_mass_away_from_zero_of_ac {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) (hμ : μ ≠ 0) (hac : μ ≪ volume) :
    0 < μ {t | 0 < (t : ℝ)} := by
  have hzero : μ {t | (t : ℝ) = 0} = 0 := by
    apply hac
    rw [← volume_image_subtype_coe measurableSet_Icc]
    apply measure_mono_null (t := ({0} : Set ℝ))
    · rintro _ ⟨t, ht, rfl⟩
      exact ht
    · exact measure_singleton 0
  have hunion : {t : Icc (0 : ℝ) L | 0 < (t : ℝ)} ∪ {t | (t : ℝ) = 0} = univ := by
    ext t
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    simpa only [eq_comm] using lt_or_eq_of_le t.prop.1
  have hle : μ univ ≤ μ {t | 0 < (t : ℝ)} := by
    calc
      _ = μ ({t | 0 < (t : ℝ)} ∪ {t | (t : ℝ) = 0}) := congrArg μ hunion.symm
      _ ≤ μ {t | 0 < (t : ℝ)} + μ {t | (t : ℝ) = 0} := measure_union_le _ _
      _ = μ {t | 0 < (t : ℝ)} := by rw [hzero, add_zero]
  exact (Measure.measure_univ_pos.mpr hμ).trans_le hle

private theorem quadratic_excess_rationalized {s : ℝ} (hs : 0 < s) :
    √(s*(s+1))-s = 1/(√(1+1/s)+1) := by
  have hs0 : s ≠ 0 := hs.ne'
  have harg : 0 ≤ 1+1/s := by positivity
  have hpoly : s*(s+1) = s^2*(1+1/s) := by field_simp
  rw [hpoly, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hsq : s*(√(1+1/s))^2 = s+1 := by
    rw [Real.sq_sqrt harg]
    field_simp
  apply (eq_div_iff (show √(1+1/s)+1 ≠ 0 by positivity)).mpr
  nlinarith

/-- The quadratic excess tends to `1/2`, with no subtraction of diverging
limits: the proof uses its rationalized formula. -/
theorem tendsto_quadratic_excess_atTop :
    Tendsto (fun s : ℝ => √(s*(s+1))-s) atTop (𝓝 (1/2 : ℝ)) := by
  have hin : Tendsto (fun s : ℝ => 1+1/s) atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_div, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hden : Tendsto (fun s : ℝ => √(1+1/s)+1) atTop (𝓝 (2 : ℝ)) := by
    simpa only [Real.sqrt_one, show (1 : ℝ)+1=2 by norm_num] using hin.sqrt.add_const 1
  have hquot := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (quadratic_excess_rationalized hs).symm

/-- The exact total mass in the degree-two root-modulus representation. -/
theorem quadraticRootMeasure_mass :
    (quadraticRootMeasure univ).toReal = (1/2 : ℝ) := by
  apply tendsto_nhds_unique (tendsto_bernsteinExcess_atTop quadraticRootMeasure)
  apply tendsto_quadratic_excess_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (bernsteinExcess_quadraticRootMeasure hs).symm

theorem quadraticRootMeasure_ne_zero : quadraticRootMeasure ≠ 0 := by
  intro h
  have hm := quadraticRootMeasure_mass
  simp [h] at hm

theorem quadraticRootMeasure_positive_mass :
    0 < quadraticRootMeasure {t | 0 < (t : ℝ)} :=
  positive_mass_away_from_zero_of_ac quadraticRootMeasure
    quadraticRootMeasure_ne_zero quadraticRootMeasure_ac

/-- Uniqueness includes all finite measures; absolute continuity need not be
assumed for the competing representing measure. -/
theorem quadraticRootMeasure_unique (μ : Measure (Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ]
    (h : ∀ s > 0, bernsteinExcess μ s = √(s*(s+1))-s) :
    μ = quadraticRootMeasure := by
  apply measure_eq_of_bernsteinExcess_eq μ quadraticRootMeasure
  intro s hs
  exact (h s hs).trans (bernsteinExcess_quadraticRootMeasure hs).symm

/-- The same uniqueness statement formulated directly in terms of the roots
of the actual quadratic Laguerre polynomial. -/
theorem quadratic_root_modulus_measure_unique (μ : Measure (Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ]
    (h : ∀ (s : ℝ), 0 < s → ∀ z : ℂ, (H 2 (s : ℂ)).IsRoot z →
      ‖z‖ = s + bernsteinExcess μ s) : μ = quadraticRootMeasure := by
  apply quadraticRootMeasure_unique μ
  intro s hs
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H 2 (s : ℂ)) (by
    rw [degree_eq_natDegree (monic_H _ _).ne_zero, natDegree_H]
    norm_num)
  have he := h s hs z hz
  rw [norm_H_two_root hs hz] at he
  linarith

theorem quadratic_excess_smooth :
    ContDiffOn ℝ ∞ (fun s : ℝ => √(s*(s+1))-s) (Ioi 0) := by
  apply (contDiffOn_bernsteinExcess quadraticRootMeasure).congr
  intro s hs
  exact (bernsteinExcess_quadraticRootMeasure hs).symm

theorem quadratic_excess_strict_derivative_signs {s : ℝ} (hs : 0 < s) (r : ℕ) :
    0 < (-1 : ℝ)^r * iteratedDeriv (r+1) (fun s : ℝ => √(s*(s+1))-s) s := by
  have hloc : (fun s : ℝ => √(s*(s+1))-s) =ᶠ[𝓝 s] bernsteinExcess quadraticRootMeasure := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (bernsteinExcess_quadraticRootMeasure ht).symm
  have he := (hloc.iteratedFDeriv ℝ (r+1)).self_of_nhds
  unfold iteratedDeriv
  rw [he]
  exact strict_derivative_signs_bernsteinExcess quadraticRootMeasure hs
    quadraticRootMeasure_positive_mass r

theorem quadratic_excess_strictMonoOn :
    StrictMonoOn (fun s : ℝ => √(s*(s+1))-s) (Ioi 0) := by
  intro a ha b hb hab
  change √(a*(a+1))-a < √(b*(b+1))-b
  rw [← bernsteinExcess_quadraticRootMeasure ha, ← bernsteinExcess_quadraticRootMeasure hb]
  exact strictMonoOn_bernsteinExcess quadraticRootMeasure quadraticRootMeasure_positive_mass ha hb hab

theorem quadratic_excess_strictConcaveOn :
    StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => √(s*(s+1))-s) := by
  apply (strictConcaveOn_bernsteinExcess quadraticRootMeasure
    quadraticRootMeasure_positive_mass).congr
  intro s hs
  exact bernsteinExcess_quadraticRootMeasure hs

end Laguerre
