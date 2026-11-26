import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The monic generalized Laguerre polynomial

The parameter belongs to an arbitrary commutative semiring. We index the sum by
increasing powers of `X`; the symmetry of the binomial coefficients identifies
this with the manuscript's descending-power convention. The derivative formula
is a polynomial identity in every characteristic.
-/

namespace Laguerre

open Polynomial Finset

variable {R S : Type*}

/-- The rising factorial `(s)_k = s(s+1)⋯(s+k-1)`. -/
def rising [Semiring R] (s : R) : ℕ → R
  | 0 => 1
  | k + 1 => rising s k * (s + k)

@[simp] theorem rising_zero [Semiring R] (s : R) : rising s 0 = 1 := rfl

theorem rising_succ [Semiring R] (s : R) (k : ℕ) :
    rising s (k+1) = rising s k * (s + k) := rfl

@[simp] theorem rising_one [Semiring R] (s : R) : rising s 1 = s := by
  simp [rising]

@[simp] theorem map_rising [Semiring R] [Semiring S] (f : R →+* S) (s : R) (k : ℕ) :
    f (rising s k) = rising (f s) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [rising_succ, ih]

section Polynomial

variable [CommSemiring R]

/-- Remove the first factor of a rising factorial. -/
theorem rising_succ_left (s : R) (k : ℕ) : rising s (k+1) = s * rising (s+1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [rising_succ, ih]
    rw [rising_succ, Nat.cast_add_one]; ring

/-- The monic normalization `H_{n,s}` from equation (1.1). -/
noncomputable def H (n : ℕ) (s : R) : R[X] :=
  ∑ j ∈ range (n+1), monomial j ((n.choose j : R) * rising s (n-j))

/-- The formula also applies outside the degree range, where `n.choose j = 0`. -/
@[simp] theorem coeff_H (n j : ℕ) (s : R) :
    (H n s).coeff j = (n.choose j : R) * rising s (n-j) := by
  classical
  by_cases hj : j < n+1
  · simp [H, coeff_monomial, Finset.mem_range.mpr hj]
  · have hnj : n < j := by omega
    simp [H, coeff_monomial, hj, Nat.choose_eq_zero_of_lt hnj]

/-- Coefficient in the descending-power indexing of the paper. -/
theorem coeff_H_desc (n k : ℕ) (s : R) (hk : k ≤ n) :
    (H n s).coeff (n-k) = (n.choose k : R) * rising s k := by
  rw [coeff_H, Nat.choose_symm hk, Nat.sub_sub_self hk]

@[simp] theorem coeff_H_self (n : ℕ) (s : R) : (H n s).coeff n = 1 := by simp

@[simp] theorem natDegree_H [Nontrivial R] (n : ℕ) (s : R) :
    (H n s).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [Nat.choose_eq_zero_of_lt hj]
  · simp

@[simp] theorem monic_H (n : ℕ) (s : R) : (H n s).Monic := by
  nontriviality R
  simp [Monic, leadingCoeff]

@[simp] theorem H_zero (s : R) : H 0 s = 1 := by simp [H]

@[simp] theorem H_one (s : R) : H 1 s = X + C s := by
  simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, add_comm]

/-- The quadratic is `X²+2sX+s(s+1)`. -/
theorem H_two (s : R) : H 2 s = X^2 + C (2*s) * X + C (s*(s+1)) := by
  simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, rising, Nat.choose]
  rw [C_ofNat]
  ring

@[simp] theorem map_H [CommSemiring S] (f : R →+* S) (n : ℕ) (s : R) :
    (H n s).map f = H n (f s) := by
  ext j
  simp [coeff_map]

/-- The Appell derivative identity, equation (2.3). -/
theorem derivative_H (n : ℕ) (s : R) :
    derivative (H (n+1) s) = C (n+1 : R) * H n s := by
  ext j
  rw [coeff_derivative, coeff_C_mul, coeff_H, coeff_H, Nat.succ_sub_succ_eq_sub]
  have hc := congrArg (fun k : ℕ => (k : R)) (Nat.add_one_mul_choose_eq n j)
  push_cast at hc
  calc
    _ = (((n+1).choose (j+1) : R) * (j+1)) * rising s (n-j) := by ring
    _ = _ := by rw [← hc]; ring

/-- The three-term recurrence in a form valid over any commutative semiring. -/
theorem H_succ_add_X_mul_derivative (n : ℕ) (s : R) :
    H (n+1) s + X * derivative (H n s) = (X + C (s + n)) * H n s := by
  ext j
  rw [add_mul, coeff_add, coeff_add, coeff_C_mul]
  cases j with
  | zero => simp [rising_succ, mul_comm]
  | succ j =>
    rw [coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_H, coeff_H, coeff_H,
      Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]
    by_cases h : j < n
    · have hd : n-j = n-(j+1)+1 := by omega
      have hsum : n-(j+1)+(j+1) = n := by omega
      have hcast := congrArg (fun k : ℕ => (k : R)) hsum
      push_cast at hcast
      rw [hd, rising_succ, ← hcast]
      ring
    · have hj : n < j+1 := by omega
      simp [Nat.choose_eq_zero_of_lt hj]

/-- The fiber at zero is completely degenerate. -/
theorem H_param_zero (n : ℕ) : H n (0 : R) = X^n := by
  have hr : ∀ k : ℕ, rising (0 : R) (k+1) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [rising_succ, ih, zero_mul]
  ext j
  rw [coeff_H, coeff_X_pow]
  by_cases h : n = j
  · subst j; simp
  · rw [if_neg (Ne.symm h)]
    rcases lt_or_gt_of_ne h with hnj | hjn
    · simp [Nat.choose_eq_zero_of_lt hnj]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-j ≠ 0)
      simp [hk, hr]

/-- Evaluation of the polynomial as a finite sum in the coefficient ring. -/
theorem eval_H (n : ℕ) (s x : R) :
    (H n s).eval x = ∑ j ∈ range (n+1), (n.choose j : R) * rising s (n-j) * x^j := by
  simp [H, eval_finsetSum, eval_monomial]

/-- The rising factorial at `1` is the ordinary factorial. -/
@[simp] theorem rising_one_param (k : ℕ) : rising (1 : R) k = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

/-- The constant term is the rising factorial `(s)_n`. -/
@[simp] theorem eval_zero_H (n : ℕ) (s : R) : (H n s).eval 0 = rising s n := by
  simp [← coeff_zero_eq_eval_zero]

end Polynomial

section Ring

variable [CommRing R]

/-- The three-term recurrence, with the lower two degrees indexed by `n` and `n+1`. -/
theorem recurrence_H (n : ℕ) (s : R) :
    H (n+2) s = (X + C (s + (n+1 : ℕ))) * H (n+1) s -
      X * (C (n+1 : R) * H n s) := by
  apply eq_sub_of_add_eq
  simpa only [derivative_H] using H_succ_add_X_mul_derivative (n+1) s

/-- Laguerre's differential equation in the normalization of the manuscript. -/
theorem ode_H (n : ℕ) (s : R) :
    X * derivative (derivative (H n s)) - (X + C (s+n-1)) * derivative (H n s) +
      C (n : R) * H n s = 0 := by
  have h := congrArg (fun P : R[X] => derivative P) (H_succ_add_X_mul_derivative n s)
  simp only [map_add, derivative_H, derivative_mul, derivative_X, one_mul, derivative_C,
    add_zero, map_one] at h
  simp only [map_sub, map_add, map_one]
  linear_combination h

/-- The value of the rising factorial at a negative integer (including orders above `m`). -/
theorem rising_neg_nat (m k : ℕ) :
    rising (-(m : R)) k = (-1 : R)^k * (m.descFactorial k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ih, pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : k ≤ m
    · rw [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < k)]
      simp

/-- The zero at the fiber `s = -m` has multiplicity at least `n-m`. -/
theorem X_pow_dvd_H_neg (n m : ℕ) : (X : R[X])^(n-m) ∣ H n (-(m : R)) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp [rising_neg_nat, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < n-j)]

/-- The coefficient of the first nonzero term in the degenerate fiber. -/
theorem coeff_H_neg_at_order (n m : ℕ) (hm : m ≤ n) :
    (H n (-(m : R))).coeff (n-m) =
      (n.choose m : R) * ((-1 : R)^m * m.factorial) := by
  rw [coeff_H_desc _ _ _ hm, rising_neg_nat, Nat.descFactorial_self]

/-- The multiplicity at the origin is exactly `n-m` in characteristic zero. -/
theorem rootMultiplicity_zero_H_neg [IsDomain R] [CharZero R] (n m : ℕ) (hm : m ≤ n) :
    (H n (-(m : R))).rootMultiplicity 0 = n-m := by
  have hne := (monic_H n (-(m : R))).ne_zero
  apply Nat.le_antisymm
  · rw [rootMultiplicity_le_iff hne, map_zero, sub_zero, X_pow_dvd_iff]
    intro h
    have hc := h (n-m) (Nat.lt_succ_self _)
    rw [coeff_H_neg_at_order n m hm] at hc
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) hc
  · rw [le_rootMultiplicity_iff hne, map_zero, sub_zero]
    exact X_pow_dvd_H_neg n m

/-- Consecutive members cannot vanish at the same nonzero argument in characteristic zero. -/
theorem no_common_nonzero_root [IsDomain R] [CharZero R] (n : ℕ) (s : R) {x : R}
    (hx : x ≠ 0) : ¬((H n s).IsRoot x ∧ (H (n+1) s).IsRoot x) := by
  induction n with
  | zero => simp [IsRoot.def]
  | succ n ih =>
    rintro ⟨h₁, h₂⟩
    have h := congrArg (fun P : R[X] => P.eval x) (recurrence_H n s)
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, h₁.eq_zero, h₂.eq_zero,
      mul_zero, zero_sub, zero_eq_neg] at h
    have hc : (n : R) + 1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
    exact ih ⟨(mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)).resolve_left hc, h₁⟩

/-- Every nonzero root is simple, even at an exceptional parameter. -/
theorem derivative_ne_zero_at_nonzero_root [IsDomain R] [CharZero R] (n : ℕ) (s : R)
    {x : R} (hx : x ≠ 0) (h : (H n s).IsRoot x) : (derivative (H n s)).eval x ≠ 0 := by
  cases n with
  | zero => simp [IsRoot.def] at h
  | succ n =>
    rw [derivative_H, eval_mul, eval_C]
    apply mul_ne_zero
    · exact_mod_cast (by omega : n+1 ≠ 0)
    · exact fun hr => no_common_nonzero_root n s hx ⟨hr, h⟩

end Ring

section Exponential

variable [Field R] [CharZero R]

/-- The degree-`n` Taylor polynomial of the exponential. -/
noncomputable def expTaylor (R : Type*) [Field R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n+1), monomial j (j.factorial : R)⁻¹

/-- Schur's specialization `H_{n,1} = n! ∑_{j=0}^n X^j/j!`. -/
theorem H_param_one (n : ℕ) : H n (1 : R) = C (n.factorial : R) * expTaylor R n := by
  classical
  ext j
  rw [coeff_H, coeff_C_mul, rising_one_param]
  by_cases hj : j ≤ n
  · have hmem : j ∈ range (n+1) := mem_range.mpr (by omega)
    have hf : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [expTaylor, coeff_monomial, hmem]
    have h := congrArg (fun k : ℕ => (k : R)) (Nat.choose_mul_factorial_mul_factorial hj)
    push_cast at h
    rw [← h]
    field_simp
  · have hj' : n < j := by omega
    simp [expTaylor, coeff_monomial, Nat.choose_eq_zero_of_lt hj', show ¬ j < n+1 by omega]

end Exponential

end Laguerre
