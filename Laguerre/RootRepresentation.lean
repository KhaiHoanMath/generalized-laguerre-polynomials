import Laguerre.RootGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness in the root-modulus representation

On a compact nonnegative interval, the values of the Bernstein excess at
positive parameters determine every moment. We use the resolvent identity
and dominated convergence before applying polynomial approximation.
-/

namespace Laguerre

open MeasureTheory Set Filter Polynomial
open scoped Topology

private abbrev Cut (L : ℝ) := Icc (0 : ℝ) L

private noncomputable def weightedKernel {L : ℝ} (μ : Measure (Cut L)) (k : ℕ) (u : ℝ) :=
  ∫ t, (t : ℝ)^k / (1 + u*(t : ℝ)) ∂μ

private theorem continuous_weightedKernel {L u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    Continuous (fun t : Cut L => (t : ℝ)^k / (1 + u*(t : ℝ))) :=
  (continuous_subtype_val.pow k).div (continuous_const.add
    (continuous_const.mul continuous_subtype_val)) fun t =>
      (by nlinarith [mul_nonneg hu t.prop.1] : (1 : ℝ) + u * t ≠ 0)

private theorem weightedKernel_at_zero {L : ℝ} (μ : Measure (Cut L)) [IsFiniteMeasure μ]
    (k : ℕ) :
    Tendsto (fun n : ℕ => weightedKernel μ k ((1/2 : ℝ)^n)) atTop
      (𝓝 (weightedKernel μ k 0)) := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)
  apply tendsto_integral_of_dominated_convergence (fun t : Cut L => (t : ℝ)^k)
  · intro n
    exact (continuous_weightedKernel (by positivity) k).aestronglyMeasurable
  · exact (continuous_subtype_val.pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro n
    apply ae_of_all
    intro t
    have hpow := pow_nonneg t.prop.1 k
    have hpos : 0 ≤ (1/2 : ℝ)^n * (t : ℝ) := mul_nonneg (by positivity) t.prop.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpow (by linarith))]
    exact div_le_self hpow (by linarith)
  · apply ae_of_all
    intro t
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.add (hlim.mul_const (t : ℝ))) (by simp)

private theorem weightedKernel_step {L : ℝ} (μ : Measure (Cut L)) [IsFiniteMeasure μ]
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    weightedKernel μ k 0 =
      weightedKernel μ k u + u * weightedKernel μ (k+1) u := by
  unfold weightedKernel
  have hI (j : ℕ) := (continuous_weightedKernel (L := L) hu j).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_add (hI k) ((hI (k+1)).const_mul u)]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  have ht : 1 + u * (t : ℝ) ≠ 0 := by nlinarith [mul_nonneg hu t.prop.1]
  simp only [zero_mul, add_zero, div_one]
  field_simp
  ring

/-- Equality of the positive-axis Bernstein transforms implies equality of all moments. -/
theorem moments_eq_of_bernsteinExcess_eq {L : ℝ} (μ ν : Measure (Set.Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s > 0, bernsteinExcess μ s = bernsteinExcess ν s) (k : ℕ) :
    (∫ t, (t : ℝ)^k ∂μ) = ∫ t, (t : ℝ)^k ∂ν := by
  have extend (j : ℕ) (hpos : ∀ u > 0, weightedKernel μ j u = weightedKernel ν j u) :
      weightedKernel μ j 0 = weightedKernel ν j 0 := by
    apply tendsto_nhds_unique (weightedKernel_at_zero μ j)
    exact (weightedKernel_at_zero ν j).congr (fun n => (hpos _ (by positivity)).symm)
  have hzero (u : ℝ) (hu : 0 < u) (m : Measure (Cut L)) :
      weightedKernel m 0 u = bernsteinExcess m (1/u) := by
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    have hd : 1 + u * (t : ℝ) ≠ 0 := by nlinarith [mul_nonneg hu.le t.prop.1]
    have he : 1/u + (t : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg (by positivity) t.prop.1).ne'
    simp only [pow_zero]
    field_simp
  have hpos : ∀ j : ℕ, ∀ u > 0, weightedKernel μ j u = weightedKernel ν j u := by
    intro j
    induction j with
    | zero =>
      intro u hu
      rw [hzero u hu μ, hzero u hu ν]
      exact h _ (by positivity)
    | succ j ih =>
      intro u hu
      have hz := extend j ih
      have hμ := weightedKernel_step μ j hu.le
      have hν := weightedKernel_step ν j hu.le
      have hh := ih u hu
      exact (mul_left_cancel₀ hu.ne' (by linarith))
  simpa [weightedKernel] using extend k (hpos k)

/-- Uniqueness of the finite Borel measure in the root-modulus representation. -/
theorem measure_eq_of_bernsteinExcess_eq {L : ℝ} (μ ν : Measure (Set.Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s > 0, bernsteinExcess μ s = bernsteinExcess ν s) : μ = ν := by
  have hpoly (p : ℝ[X]) :
      (∫ t, p.eval (t : ℝ) ∂μ) = ∫ t, p.eval (t : ℝ) ∂ν := by
    have hi (m : Measure (Cut L)) [IsFiniteMeasure m] (r : ℝ[X]) :
        Integrable (fun t : Cut L => r.eval (t : ℝ)) m :=
      (r.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add, integral_add (hi _ p) (hi _ q), hp, hq]
    | monomial j a =>
      simp only [eval_monomial, integral_const_mul, moments_eq_of_bernsteinExcess_eq μ ν h]
  let mμ : FiniteMeasure (Cut L) := ⟨μ, inferInstance⟩
  let mν : FiniteMeasure (Cut L) := ⟨ν, inferInstance⟩
  suffices he : mμ = mν from congrArg FiniteMeasure.toMeasure he
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let g : C(Cut L, ℝ) := ⟨f, f.continuous⟩
  have heps (n : ℕ) : (0 : ℝ) < (1/2 : ℝ)^n := by positivity
  choose P hP using fun n : ℕ => exists_polynomial_near_continuousMap 0 L g _ (heps n)
  have hpoint (n : ℕ) (t : Cut L) :
      |(P n).eval (t : ℝ) - g t| < (1/2 : ℝ)^n := by
    exact (ContinuousMap.norm_lt_iff _ (heps n)).mp (hP n) t
  have hconv (m : Measure (Cut L)) [IsFiniteMeasure m] :
      Tendsto (fun n => ∫ t, (P n).eval (t : ℝ) ∂m) atTop (𝓝 (∫ t, f t ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖+1)
    · intro n
      exact ((P n).continuous.comp continuous_subtype_val).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_of_all
      intro t
      have hnorm := g.norm_coe_le_norm t
      have hpow : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hh := abs_lt.mp (hpoint n t)
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact abs_le.mpr ⟨by linarith [neg_abs_le (g t)], by linarith [le_abs_self (g t)]⟩
    · apply ae_of_all
      intro t
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => (hpoint n t).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  apply tendsto_nhds_unique (hconv μ)
  exact (hconv ν).congr (fun n => (hpoly (P n)).symm)

end Laguerre
