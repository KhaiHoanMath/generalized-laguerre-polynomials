import Laguerre.SlabAuxiliaryDerivatives

/-!
# Projecting the slab exponential curve onto its logarithmic hyperplane

Only one logarithm coordinate is changed. The projected phase is an exact
linear combination of integral Euler eigenvalues, while its difference from
the original phase is controlled by the small scalar logarithmic form. The
integral pivot has norm at least one, so the direction coefficients do not
increase the total logarithm norm.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

/-- The scalar logarithmic form defining the projection hyperplane. -/
def scalarLogForm {r : ℕ} (b : Fin r → ℤ) (ℓ : Fin r → ℂ) : ℂ :=
  ∑ i,(b i : ℂ)*ℓ i

/-- Correct only the selected pivot coordinate to annihilate the scalar form. -/
def projectedLogarithms {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (ℓ : Fin r → ℂ) : Fin r → ℂ :=
  fun i => ℓ i-(if i=k then scalarLogForm b ℓ/(b k : ℂ) else 0)

/-- Coordinates of the projected curve in the integral hyperplane directions. -/
def projectionCoefficients {n : ℕ} (b : Fin (n+1) → ℤ) (k : Fin (n+1))
    (ℓ : Fin (n+1) → ℂ) : Fin n → ℂ :=
  fun j => ℓ (k.succAbove j)/(b k : ℂ)

theorem projectedLogarithms_pivot {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (ℓ : Fin r → ℂ) :
    projectedLogarithms b k ℓ k=ℓ k-scalarLogForm b ℓ/(b k : ℂ) := by
  simp only [projectedLogarithms,if_true]

theorem projectedLogarithms_of_ne {r : ℕ} (b : Fin r → ℤ) (k i : Fin r)
    (ℓ : Fin r → ℂ) (hi : i≠k) : projectedLogarithms b k ℓ i=ℓ i := by
  simp only [projectedLogarithms,hi,if_false,sub_zero]

theorem phase_projectedLogarithms {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (ℓ : Fin r → ℂ) (v : Fin r → ℤ) :
    (∑ i,(v i : ℂ)*projectedLogarithms b k ℓ i)=
      (∑ i,(v i : ℂ)*ℓ i)-(v k : ℂ)*scalarLogForm b ℓ/(b k : ℂ) := by
  simp only [projectedLogarithms,mul_sub,sum_sub_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,if_true]
  ring

theorem scalarLogForm_projectedLogarithms {r : ℕ} (b : Fin r → ℤ)
    (k : Fin r) (hb : b k≠0) (ℓ : Fin r → ℂ) :
    scalarLogForm b (projectedLogarithms b k ℓ)=0 := by
  rw [scalarLogForm,phase_projectedLogarithms]
  change scalarLogForm b ℓ-(b k : ℂ)*scalarLogForm b ℓ/(b k : ℂ)=0
  have hbC : (b k : ℂ)≠0 := Int.cast_ne_zero.mpr hb
  field_simp
  ring

/-- The projected phase is exactly in the span of the integer hyperplane
Euler eigenvalues; the coefficients involve only the unmodified free logs. -/
theorem phase_projection_span {n : ℕ} (b : Fin (n+1) → ℤ)
    (k : Fin (n+1)) (hb : b k≠0) (ℓ : Fin (n+1) → ℂ)
    (v : Fin (n+1) → ℤ) :
    (∑ i,(v i : ℂ)*projectedLogarithms b k ℓ i)=
      ∑ j,projectionCoefficients b k ℓ j*
        (integerEulerValue (hyperplaneDirection b k (k.succAbove j)) v : ℂ) := by
  have hbC : (b k : ℂ)≠0 := Int.cast_ne_zero.mpr hb
  rw [phase_projectedLogarithms]
  have hterm (j : Fin n) :
      projectionCoefficients b k ℓ j*
          (integerEulerValue (hyperplaneDirection b k (k.succAbove j)) v : ℂ)=
        (v (k.succAbove j) : ℂ)*ℓ (k.succAbove j)-
          ((v k : ℂ)/(b k : ℂ))*((b (k.succAbove j) : ℂ)*ℓ (k.succAbove j)) := by
    rw [integerEulerValue_hyperplaneDirection]
    simp only [projectionCoefficients,orthogonalMoment,Int.cast_sub,Int.cast_mul]
    field_simp
  simp_rw [hterm]
  rw [sum_sub_distrib,←mul_sum]
  rw [Fin.sum_univ_succAbove (fun i => (v i : ℂ)*ℓ i) k]
  unfold scalarLogForm
  rw [Fin.sum_univ_succAbove (fun i => (b i : ℂ)*ℓ i) k]
  field_simp
  ring

/-- The full phase perturbation is concentrated in the pivot exponent. -/
theorem phase_projection_difference {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (ℓ : Fin r → ℂ) (v : Fin r → ℤ) :
    (∑ i,(v i : ℂ)*(projectedLogarithms b k ℓ i-ℓ i))=
      -(v k : ℂ)*scalarLogForm b ℓ/(b k : ℂ) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [phase_projectedLogarithms]
  ring

/-- A nonzero integral pivot has complex norm at least one. -/
theorem one_le_norm_integer_pivot {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (hb : b k≠0) : 1≤‖(b k : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hb

/-- Phase perturbation retains the useful division by the pivot coefficient. -/
theorem norm_phase_projection_difference_le {r : ℕ} (b : Fin r → ℤ) (k : Fin r)
    (ℓ : Fin r → ℂ) (v : Fin r → ℤ) {V : ℝ}
    (hv : |(v k : ℝ)|≤V) :
    ‖∑ i,(v i : ℂ)*(projectedLogarithms b k ℓ i-ℓ i)‖≤
      V*‖scalarLogForm b ℓ‖/|(b k : ℝ)| := by
  rw [phase_projection_difference,norm_div,norm_mul,norm_neg,
    Complex.norm_intCast,Complex.norm_intCast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) (abs_nonneg _)

/-- The projected-curve coefficients have no larger total norm than the
original logarithm vector. Integer pivot division creates no growth. -/
theorem sum_norm_projectionCoefficients_le {n : ℕ} (b : Fin (n+1) → ℤ)
    (k : Fin (n+1)) (hb : b k≠0) (ℓ : Fin (n+1) → ℂ) :
    (∑ j,‖projectionCoefficients b k ℓ j‖)≤∑ i,‖ℓ i‖ := by
  have hterm (j : Fin n) : ‖projectionCoefficients b k ℓ j‖≤‖ℓ (k.succAbove j)‖ := by
    rw [projectionCoefficients,norm_div]
    exact div_le_self (norm_nonneg _) (one_le_norm_integer_pivot b k hb)
  apply (sum_le_sum (fun j _ => hterm j)).trans
  rw [Fin.sum_univ_succAbove (fun i => ‖ℓ i‖) k]
  have hk := norm_nonneg (ℓ k)
  linarith

theorem one_add_sum_norm_projectionCoefficients_le {n : ℕ} (b : Fin (n+1) → ℤ)
    (k : Fin (n+1)) (hb : b k≠0) (ℓ : Fin (n+1) → ℂ) :
    1+(∑ j,‖projectionCoefficients b k ℓ j‖)≤1+∑ i,‖ℓ i‖ :=
  by
    have hh := sum_norm_projectionCoefficients_le b k hb ℓ
    linarith

end Laguerre.Slab
