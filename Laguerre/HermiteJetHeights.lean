import Laguerre.HermiteJetDenominator
import Laguerre.HermiteInterpolationBounds

/-!
# Actual integral Hermite jet representatives with coefficient heights

The common denominator is constructed from the implicit polynomial
equation. Cauchy bounds control the values at every Hermite root, and
Vandermonde interpolation controls the coefficients in the quotient
basis. Thus the integer representatives below have a proved uniform
height, simultaneously for every power and every required Taylor order.
Surjectivity of the different odd-Laurent jet map remains separate.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex

/-- Simultaneous actual Taylor representatives with one common integral
denominator and an explicit coefficient bound. -/
theorem exists_bounded_integral_hermite_jet_representatives {n : ℕ}
    (hn : 4 ≤ n) (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, Hermite.hermiteValue (z i) n = 0)
    (f : (i : Fin n) → HermiteDiskBranch n (z i)) :
    ∃ P : Fin n → Fin (2*n^2+2) → ℤ[X],
      (∀ j k, (P j k).natDegree < n) ∧
      (∀ j k i, aeval (z i) (P j k) =
        (hermiteJetDenominator n : ℂ)*(f i).powerCoefficient j.val k.val) ∧
      (∀ j k ℓ, |((P j k).coeff ℓ : ℝ)| ≤
        Real.exp (8*(n : ℝ)^3*Real.log n)) := by
  obtain ⟨P, hdegree, heval⟩ :=
    exists_integral_hermite_jet_representatives (by omega : 0 < n) hz f
  refine ⟨P, hdegree, heval, ?_⟩
  intro j k ℓ
  by_cases hℓ : ℓ < n
  · let Q : ℂ[X] := (P j k).map (Int.castRingHom ℂ)
    have hQdegree : Q.natDegree < n :=
      (Polynomial.natDegree_map_le).trans_lt (hdegree j k)
    have hq0 : (0 : ℝ) ≤ hermiteJetDenominator n := by positivity
    have hvalues (i : Fin n) :
        ‖Q.eval (z i)‖ ≤ (hermiteJetDenominator n : ℝ)*
          Real.exp (8*(n : ℝ)^2*Real.log n) := by
      have he : Q.eval (z i) = (hermiteJetDenominator n : ℂ)*
          (f i).powerCoefficient j.val k.val := by
        simpa only [Q, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
          using heval j k i
      rw [he, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        ((f i).norm_powerCoefficient_le_exp hn j.isLt (by have := k.isLt; omega)) hq0
    have hb := Interpolation.coefficient_bound_of_hermite_values_exp hn z hinj hz
      Q hQdegree (mul_nonneg hq0 (Real.exp_pos _).le) hvalues (⟨ℓ, hℓ⟩ : Fin n)
    have hbound : |((P j k).coeff ℓ : ℝ)| ≤
        Real.exp (4*(n : ℝ)^2*Real.log n)*
          ((hermiteJetDenominator n : ℝ)*Real.exp (8*(n : ℝ)^2*Real.log n)) := by
      simpa [Q, Polynomial.coeff_map] using hb
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hpoly : 5*(n : ℝ)^3+12*(n : ℝ)^2 ≤ 8*(n : ℝ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hnR)]
    calc
      _ ≤ Real.exp (4*(n : ℝ)^2*Real.log n)*
          ((hermiteJetDenominator n : ℝ)*Real.exp (8*(n : ℝ)^2*Real.log n)) := hbound
      _ ≤ Real.exp (4*(n : ℝ)^2*Real.log n)*
          (Real.exp (5*(n : ℝ)^3*Real.log n)*
            Real.exp (8*(n : ℝ)^2*Real.log n)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hermiteJetDenominator_le_exp (by omega))
            (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((5*(n : ℝ)^3+12*(n : ℝ)^2)*Real.log n) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpoly hlog)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdegree j k).trans_le (by omega))]
    simpa using (Real.exp_pos (8*(n : ℝ)^3*Real.log n)).le

end Laguerre
