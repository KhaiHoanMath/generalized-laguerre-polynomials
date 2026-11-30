import Laguerre.AppellFamily
import Laguerre.AppellConvolution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Algebraic identities for the two-scale Appell family

The multinomial definition is rewritten as a finite sum of Laguerre
polynomials.  This makes its leading coefficient, degree, and Appell
derivative identity explicit without division by the scale.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem H_descending (n : ℕ) (s : R) :
    H n s = ∑ k ∈ range (n+1),
      C ((n.choose k : R) * rising s k) * X^(n-k) := by
  rw [H, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn,
    Nat.choose_symm hkn, C_mul_X_pow_eq_monomial]

private theorem choose_split_comm (n i j : ℕ) :
    n.choose i * (n-i).choose j = n.choose j * (n-j).choose i := by
  have hi := Nat.choose_mul (n := n) (k := i+j) (s := i) (by omega)
  have hj := Nat.choose_mul (n := n) (k := i+j) (s := j) (by omega)
  have hc : (i+j).choose i = (i+j).choose j := by
    simpa using (Nat.choose_symm (show i ≤ i+j by omega)).symm
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hi hj
  rw [hc] at hi
  exact hi.symm.trans hj

/-- A division-free decomposition by the contribution of the second scale. -/
theorem family_eq_sum_H (n : ℕ) (s c : R) :
    family n s c = ∑ j ∈ range (n+1),
      C ((n.choose j : R) * rising s j * c^j) * H (n-j) s := by
  rw [family, sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [H_descending, mul_sum]
  have hterm (i : ℕ) :
      C ((n.choose i : R) * ((n-i).choose j : R) * rising s i * rising s j * c^j) *
          X^(n-(i+j)) =
        C ((n.choose j : R) * rising s j * c^j) *
          (C (((n-j).choose i : R) * rising s i) * X^((n-j)-i)) := by
    have hc := congrArg (fun a : ℕ => (a : R)) (choose_split_comm n i j)
    push_cast at hc
    rw [Nat.sub_sub, Nat.add_comm j i, ← mul_assoc, ← C_mul]
    congr 2
    linear_combination rising s i * rising s j * c^j * hc
  simp_rw [hterm]
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hni
  have hilt : n-j < i := by simpa using hni
  simp [Nat.choose_eq_zero_of_lt hilt]

/-- Specialization commutes with every homomorphism of coefficient rings. -/
@[simp] theorem map_family (φ : R →+* S) (n : ℕ) (s c : R) :
    (family n s c).map φ = family n (φ s) (φ c) := by
  simp only [family, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul φ, map_pow φ, map_rising φ, map_natCast φ]

/-- Coefficients can be read from the Laguerre decomposition. -/
theorem coeff_family (n k : ℕ) (s c : R) :
    (family n s c).coeff k = ∑ j ∈ range (n+1),
      (n.choose j : R) * rising s j * c^j *
        (((n-j).choose k : R) * rising s ((n-j)-k)) := by
  rw [family_eq_sum_H]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_H]

@[simp] theorem coeff_family_self (n : ℕ) (s c : R) :
    (family n s c).coeff n = 1 := by
  rw [coeff_family, sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hjn : j ≤ n := by simpa using hj
    have hlt : n-j < n := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · simp

@[simp] theorem natDegree_family [Nontrivial R] (n : ℕ) (s c : R) :
    (family n s c).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_family]
    apply sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (show n-j < k by omega)]
  · simp

@[simp] theorem monic_family (n : ℕ) (s c : R) : (family n s c).Monic := by
  nontriviality R
  simp [Monic, leadingCoeff]

@[simp] theorem family_zero (s c : R) : family 0 s c = 1 := by
  simp [family]

@[simp] theorem family_one (s c : R) :
    family 1 s c = X + C ((1+c)*s) := by
  simp [family_eq_sum_H, sum_range_succ]
  ring

/-- The quadratic is a translated positive quadratic when `s` is positive. -/
theorem family_two (s c : R) :
    family 2 s c = (X + C ((1+c)*s))^2 + C ((1+c^2)*s) := by
  simp [family_eq_sum_H, sum_range_succ, H_two, rising, Nat.choose]
  simp only [map_ofNat]
  ring

/-- Repeated differentiation of the monic Laguerre polynomial. -/
theorem iterate_derivative_H (n k : ℕ) (s : R) (hk : k ≤ n) :
    derivative^[k] (H n s) = C (n.descFactorial k : R) * H (n-k) s := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Function.iterate_succ_apply, derivative_H, iterate_derivative_C_mul,
      ih n (by omega), Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]
    push_cast
    simp only [map_mul, map_add, map_one]
    ring

/-- The two-scale family is exactly the Walsh convolution of two Laguerre
polynomials, the second with its roots multiplied by the scale. -/
theorem family_eq_convolution {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (s c : K) :
    family n s c = convolution n (H n s) ((H n s).scaleRoots c) := by
  rw [family_eq_sum_H, convolution]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  rw [coeff_scaleRoots, natDegree_H, coeff_H_desc n k s hkn,
    Nat.sub_sub_self hkn, iterate_derivative_H n k s hkn]
  have hcancel : ((n-k).factorial : K) / (n.factorial : K) * (n.descFactorial k : K) = 1 := by
    have hnf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    exact_mod_cast Nat.factorial_mul_descFactorial hkn
  rw [← mul_assoc, ← C_mul]
  congr 2
  linear_combination -((n.choose k : K) * rising s k * c^k) * hcancel

end Laguerre.Appell
