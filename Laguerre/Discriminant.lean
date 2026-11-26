import Laguerre.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Consecutive resultants and Schur's discriminant

Reducing the three-term recurrence modulo the middle polynomial gives a
recursion for the resultant. All resultant degrees are supplied explicitly,
so the identities also specialize correctly in positive characteristic.
-/

namespace Laguerre

open Polynomial Finset

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
private theorem consecutive_sign (n : ℕ) : (-1 : R)^((n+1)*n) = 1 :=
  Even.neg_one_pow (even_iff_two_dvd.mpr (by simpa [mul_comm] using Nat.two_dvd_mul_add_one n))

/-- Recurrence for consecutive resultants at a fixed parameter. -/
theorem resultant_H_step (s : R) (k : ℕ) :
    (H (k+2) s).resultant (H (k+1) s) (k+2) (k+1) =
      (k+1 : R)^(k+1) * rising s (k+1) *
        (H (k+1) s).resultant (H k s) (k+1) k := by
  have hrec : H (k+2) s = C (-(k+1 : R)) * (X * H k s) +
      H (k+1) s * (X + C (s+(k+1))) := by
    rw [recurrence_H, Nat.cast_add_one, map_neg]
    ring
  rw [resultant_comm, consecutive_sign (k+1), one_mul, hrec,
    resultant_add_mul_right, resultant_C_mul_right]
  · have hd : (X * H k s).natDegree ≤ k+1 := by
      exact (natDegree_mul_le ..).trans (by simp [add_comm])
    rw [resultant_add_right_deg _ _ (k+1) (k+1) 1 hd, coeff_H_self, one_pow, one_mul]
    have hmul := resultant_mul_right (H (k+1) s) X (H k s) (k+1) (by simp)
    simp only [natDegree_X, natDegree_H, Nat.add_comm 1 k] at hmul
    rw [hmul]
    have hx := resultant_X_pow_right (H (k+1) s) (k+1) 1 (by simp)
    simp only [pow_one, Nat.mul_one, coeff_H, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.sub_zero] at hx
    rw [pow_one (X : R[X])] at hx
    rw [hx]
    rw [show -(k+1 : R) = (-1)*(k+1) by ring, mul_pow]
    have hsign : (-1 : R)^(k+1) * (-1)^(k+1) = 1 := by
      rw [← mul_pow]; simp
    linear_combination ((k+1 : R)^(k+1) * rising s (k+1) *
      (H (k+1) s).resultant (H k s) (k+1) k) * hsign
  · have h := natDegree_X_add_C (s+(k+1))
    omega
  · simp


omit [Nontrivial R] in
private theorem prod_rising_factors (s : R) (n : ℕ) :
    ∏ i ∈ range n, (s+i) = rising s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, rising_succ]

omit [Nontrivial R] in
private theorem triangular_product_step (s : R) (n : ℕ) :
    (∏ i ∈ range (n+1), (s+i)^(n+1-i)) =
    (∏ i ∈ range n, (s+i)^(n-i)) * rising s (n+1) := by
  rw [prod_range_succ, show n+1-n=1 by omega, pow_one, rising_succ,
    ← prod_rising_factors, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i hi
  have h : n+1-i = (n-i)+1 := by simp only [mem_range] at hi; omega
  rw [h, pow_succ]

/-- Closed formula for the resultant of consecutive polynomials. -/
theorem resultant_H_consecutive (s : R) (n : ℕ) :
    (H (n+1) s).resultant (H n s) (n+1) n =
      (∏ j ∈ range n, (j+1 : R)^(j+1)) *
      (∏ i ∈ range n, (s+i)^(n-i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [resultant_H_step, ih, triangular_product_step, prod_range_succ]
    ring

/-- Schur's discriminant in degree `n+1`, valid after specialization to
any nontrivial commutative ring. The parameter product is indexed by
`i=0,…,n−1`, starting with the factor `s^n`. -/
theorem discr_H (s : R) (n : ℕ) :
    (H (n+1) s).discr = (-1 : R)^((n+1)*n/2) *
      (∏ j ∈ range (n+1), (j+1 : R)^(j+1)) *
      (∏ i ∈ range n, (s+i)^(n-i)) := by
  have h := resultant_deriv (f := H (n+1) s)
    (natDegree_pos_iff_degree_pos.mp (by simp))
  rw [natDegree_H, Nat.add_sub_cancel, (monic_H ..).leadingCoeff, mul_one,
    derivative_H, resultant_C_mul_right, resultant_H_consecutive] at h
  have hsign : (-1 : R)^((n+1)*n/2) * (-1)^((n+1)*n/2) = 1 := by
    rw [← mul_pow]; simp
  rw [prod_range_succ]
  linear_combination -((-1 : R)^((n+1)*n/2)) * h -
    (H (n+1) s).discr * hsign

end Laguerre
