import Laguerre.PolynomialRootContinuation
import Laguerre.HermitePositiveBranches

/-!
# A common explicit disk for the actual Hermite branches

The scaled polynomial has simple fibers on `‖v‖ < 1/(n+1)`. Away from
zero this follows from the exact Laguerre discriminant, and at zero from
the simplicity of the Hermite roots. A proper polynomial covering then
continues each actual Hermite root throughout this common disk. This
argument supplies the radius without a matrix perturbation assumption.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Filter Complex
open scoped Topology

theorem hermiteScaling_monic_degree (n : ℕ) (v : ℂ) :
    (hermiteScaling n v).IsMonicOfDegree n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact isMonicOfDegree_X ℂ
  | more n ih ih' =>
    rw [hermiteScaling_add_two]
    have hfirst : ((X + C ((n+1:ℕ)*v)) * hermiteScaling (n+1) v).IsMonicOfDegree (n+2) := by
      simpa only [Nat.add_comm 1 (n+1)] using
        (isMonicOfDegree_X_add_one ((n+1:ℕ)*v)).mul ih'
    apply hfirst.add_right
    have hlin : (C ((n+1:ℕ):ℂ) * (1-C v*X)).natDegree ≤ 1 := by
      apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hh := (natDegree_mul_le (p :=
      C ((n+1:ℕ):ℂ) * (1-C v*X)) (q := hermiteScaling n v)).trans
        (Nat.add_le_add hlin (le_of_eq ih.natDegree_eq))
    omega

theorem continuous_hermiteScaling_coeff (n k : ℕ) :
    Continuous (fun v : ℂ => (hermiteScaling n v).coeff k) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp; exact continuous_const
  | one => exact continuous_const
  | more n ih ih' =>
    have he (v : ℂ) : hermiteScaling (n+2) v =
        X * hermiteScaling (n+1) v + C ((n+1:ℕ)*v) * hermiteScaling (n+1) v +
        C ((n+1:ℕ):ℂ) * hermiteScaling n v -
        C ((n+1:ℕ):ℂ) * (C v * (X * hermiteScaling n v)) := by
      rw [hermiteScaling_add_two]
      ring
    simp_rw [he, coeff_sub, coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, sub_zero, zero_add]
      exact ((continuous_const.mul continuous_id).mul (ih' 0)).add
        (continuous_const.mul (ih 0))
    | succ k =>
      simp only [coeff_X_mul]
      exact ((ih' k).add ((continuous_const.mul continuous_id).mul (ih' (k+1)))).add
        (continuous_const.mul (ih (k+1))) |>.sub
          (continuous_const.mul (continuous_id.mul (ih k)))

/-- The actual scaled family, with all hypotheses of the covering
construction proved from its recurrence. -/
def hermiteAnalyticFamily (n : ℕ) : AnalyticMonicPolynomialFamily n where
  polynomial := hermiteScaling n
  monic_degree := hermiteScaling_monic_degree n
  continuous_coeff := continuous_hermiteScaling_coeff n
  analytic_eval := analyticAt_hermiteScaling_eval n

/-- A sufficiently small nonzero inverse-square parameter avoids every
possibly singular Laguerre fiber. -/
theorem regular_inverse_square_of_norm_lt {n : ℕ} {v : ℂ}
    (hv : v ≠ 0) (hsmall : ‖v‖ < 1/((n:ℝ)+1)) :
    IsRegularRootParameter n ((v⁻¹)^2) := by
  intro j hj he
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hmul : ‖v‖*((n:ℝ)+1) < 1 := (lt_div_iff₀ hn).mp hsmall
  have hj' : (j:ℝ) < (n:ℝ)+1 := by exact_mod_cast (show j<n+1 by omega)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv1 : ‖v‖ < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsj : (v⁻¹)^2 = -(j:ℂ) := eq_neg_of_add_eq_zero_left he
  have hnrm := congrArg norm hsj
  simp only [norm_pow, norm_inv, norm_neg, Complex.norm_natCast] at hnrm
  have heq : (j:ℝ)*‖v‖^2 = 1 := by
    rw [← hnrm]
    field_simp
  have hjbound : (j:ℝ)*‖v‖ < 1 := by nlinarith
  nlinarith [mul_nonneg (show (0:ℝ) ≤ j by positivity)
    (mul_nonneg hv0.le (sub_nonneg.mpr hv1.le))]

/-- Derivative transport under the exact Hermite change of variables. -/
theorem derivative_hermiteScaling_eval {n : ℕ} {v : ℂ} (hv : v ≠ 0) (z : ℂ) :
    (derivative (hermiteScaling n v)).eval z =
      v^n * ((derivative (H n ((v⁻¹)^2))).eval (z/v-(v⁻¹)^2) / v) := by
  have h₁ := (hermiteScaling n v).hasDerivAt z
  have h₂ := (((H n ((v⁻¹)^2)).hasDerivAt (z/v-(v⁻¹)^2)).comp z
    (((hasDerivAt_id z).div_const v).sub_const ((v⁻¹)^2))).const_mul (v^n)
  have he : (fun w => (hermiteScaling n v).eval w) =
      (fun w => v^n * (H n ((v⁻¹)^2)).eval (w/v-(v⁻¹)^2)) :=
    funext (hermiteScaling_eval n hv)
  rw [he] at h₁
  have hd := h₁.unique h₂
  simpa only [one_div, one_mul, mul_one, div_eq_mul_inv] using hd

theorem hermiteAnalyticFamily_regular {n : ℕ} {v : ℂ}
    (hsmall : ‖v‖ < 1/((n:ℝ)+1)) : (hermiteAnalyticFamily n).IsRegular v := by
  intro z hz
  change (derivative (hermiteScaling n v)).eval z ≠ 0
  change (hermiteScaling n v).IsRoot z at hz
  by_cases hv : v = 0
  · subst v
    have hz' : aeval z (Hermite.hermite n) = 0 := by
      simpa only [IsRoot.def, hermiteScaling_zero, ← algebraMap_int_eq,
        eval_map_algebraMap] using hz
    simpa only [hermiteScaling_zero, derivative_map, ← algebraMap_int_eq,
      eval_map_algebraMap] using Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz'
  · have hroot : (H n ((v⁻¹)^2)).IsRoot (z/v-(v⁻¹)^2) := by
      have h := hz.eq_zero
      rw [hermiteScaling_eval n hv] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hv)
    have hd := (separable_H_of_regular_parameter
      (regular_inverse_square_of_norm_lt hv hsmall)).eval₂_derivative_ne_zero
        (RingHom.id ℂ) (by simpa using hroot.eq_zero)
    rw [derivative_hermiteScaling_eval hv]
    exact mul_ne_zero (pow_ne_zero n hv) (div_ne_zero (by simpa using hd) hv)

/-- Every actual Hermite root continues analytically on the same explicit
disk, with no branch or radius supplied by the caller. -/
theorem exists_hermite_root_on_explicit_disk {n : ℕ} (hn : 0<n) {z : ℂ}
    (hz : Hermite.hermiteValue z n = 0) :
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (Metric.ball 0 (1/((n:ℝ)+1))) ∧ f 0 = z ∧
      ∀ v ∈ Metric.ball (0:ℂ) (1/((n:ℝ)+1)),
        (hermiteScaling n v).IsRoot (f v) := by
  have hpos : 0 < 1/((n:ℝ)+1) := by positivity
  have hsc : IsSimplyConnected (Metric.ball (0:ℂ) (1/((n:ℝ)+1))) := by
    have := (convex_ball (0:ℂ) (1/((n:ℝ)+1))).contractibleSpace
      (show (Metric.ball (0:ℂ) (1/((n:ℝ)+1))).Nonempty from
        ⟨0, Metric.mem_ball_self hpos⟩)
    exact SimplyConnectedSpace.ofContractible _
  apply (hermiteAnalyticFamily n).exists_analytic_root hn Metric.isOpen_ball
    hsc
      (fun v hv => hermiteAnalyticFamily_regular (by simpa using hv))
        (Metric.mem_ball_self hpos)
  simpa only [hermiteAnalyticFamily, IsRoot.def, hermiteScaling_zero,
    ← algebraMap_int_eq, eval_map_algebraMap, Hermite.hermiteValue] using hz

end Laguerre
