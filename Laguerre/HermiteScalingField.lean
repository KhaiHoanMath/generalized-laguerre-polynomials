import Laguerre.HermiteFormalPolynomial

/-!
# Algebraic Hermite scaling over arbitrary fields

The regular scaled recurrence equals the original Laguerre polynomial
under the substitutions s=v⁻² and X=t/v−v⁻², over every field and away
from v=0. Its polynomial derivative is an Appell derivative over every
commutative ring. Together these give the derivative scaling used for
formal Laurent-series specializations, without an analytic argument or
an embedding into the complex numbers.
-/

noncomputable section
namespace Laguerre
open Polynomial

/-- Simultaneous reflection of the root and parameter coordinates has
the expected parity, over every commutative ring. -/
theorem scaledHermiteValue_neg_neg {R : Type*} [CommRing R]
    (n : ℕ) (t v : R) :
    scaledHermiteValue n (-t) (-v) = (-1:R)^n * scaledHermiteValue n t v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteValue]
  | one => simp [scaledHermiteValue]
  | more n ih ih' =>
    simp only [scaledHermiteValue,ih,ih',pow_succ]
    ring

/-- Algebraic scaling of the regular recurrence, valid in every field. -/
theorem scaledHermiteValue_eq_scaled_H {R : Type*} [Field R]
    (n : ℕ) {v : R} (hv : v ≠ 0) (t : R) :
    scaledHermiteValue n t v =
      v^n * (H n ((v⁻¹)^2)).eval (t/v-(v⁻¹)^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteValue]
  | one =>
    simp [scaledHermiteValue,H_one]
    field_simp
  | more n ih ih' =>
    rw [scaledHermiteValue,recurrence_H]
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C]
    rw [ih,ih']
    simp only [pow_succ]
    field_simp
    push_cast
    ring

/-- Evaluation commutes with the polynomial form of the scaled recurrence. -/
theorem eval_scaledHermitePolynomial {R : Type*} [CommRing R]
    (n : ℕ) (v t : R) :
    (scaledHermitePolynomial n v).eval t = scaledHermiteValue n t v := by
  change (Polynomial.evalRingHom t) (scaledHermiteValue n Polynomial.X (Polynomial.C v)) = _
  rw [map_scaledHermiteValue]
  simp

/-- The scaled polynomials form an Appell family in every characteristic. -/
theorem derivative_scaledHermitePolynomial {R : Type*} [CommRing R]
    (n : ℕ) (v : R) :
    (scaledHermitePolynomial (n+1) v).derivative =
      C ((n+1:ℕ):R) * scaledHermitePolynomial n v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermitePolynomial,scaledHermiteValue]
  | one =>
    simp [scaledHermitePolynomial,scaledHermiteValue]
    simp only [C_ofNat]
    ring
  | more n ih ih' =>
    change (scaledHermitePolynomial ((n+1)+2) v).derivative = _
    rw [scaledHermitePolynomial_add_two]
    simp only [derivative_add,derivative_mul,derivative_sub,derivative_X,
      derivative_C,derivative_one,zero_mul,one_mul,mul_one,add_zero,zero_add,
      zero_sub,ih,ih']
    rw [scaledHermitePolynomial_add_two]
    simp only [map_mul,map_natCast]
    push_cast
    ring

/-- Reflection of the derivative in degree n+1 has sign (-1)^n. -/
theorem eval_derivative_scaledHermitePolynomial_neg_neg
    {R : Type*} [CommRing R] (n : ℕ) (v t : R) :
    (scaledHermitePolynomial (n+1) (-v)).derivative.eval (-t) =
      (-1:R)^n * (scaledHermitePolynomial (n+1) v).derivative.eval t := by
  rw [derivative_scaledHermitePolynomial,derivative_scaledHermitePolynomial]
  simp only [eval_mul,eval_C,eval_scaledHermitePolynomial]
  rw [scaledHermiteValue_neg_neg]
  ring

/-- Exact scaling of the formal polynomial derivative away from zero. -/
theorem eval_derivative_scaledHermitePolynomial {R : Type*} [Field R]
    {n : ℕ} (hn : 1 ≤ n) {v : R} (hv : v ≠ 0) (t : R) :
    (scaledHermitePolynomial n v).derivative.eval t =
      v^(n-1) * (H n ((v⁻¹)^2)).derivative.eval (t/v-(v⁻¹)^2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1+k=k+1 by omega,derivative_scaledHermitePolynomial,derivative_H]
  simp only [eval_mul,eval_C,Nat.add_sub_cancel]
  rw [eval_scaledHermitePolynomial,scaledHermiteValue_eq_scaled_H k hv t]
  push_cast
  ring

end Laguerre
