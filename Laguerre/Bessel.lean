import Laguerre.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Bessel specialization

The reciprocal substitution in the classical Bessel polynomial gives
`H_{n,n+1}`. The factorial formula is proved over any characteristic-zero field.
-/

namespace Laguerre

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem factorial_mul_rising (n k : ℕ) :
    (n.factorial:K)*rising (n+1:K) k = (n+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ← mul_assoc, ih, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

/-- The descending coefficients at the classical Bessel parameter. -/
theorem bessel_coefficient (n k : ℕ) (hk : k ≤ n) :
    (n.choose k:K)*rising (n+1:K) k = (n+k).factorial/((n-k).factorial * (k.factorial:K)) := by
  have hc := congrArg (fun i : ℕ => (i:K)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at hc
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).mpr
  rw [← factorial_mul_rising n k, ← hc]
  ring

/-- The classical Bessel polynomial in the manuscript's normalization. -/
noncomputable def bessel (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∑ k ∈ range (n+1), monomial k ((n+k).factorial / ((n-k).factorial*(k.factorial:K)*2^k))

/-- `H_{n,n+1}(x)=x^n y_n(2/x)` for every nonzero `x`. -/
theorem H_bessel_reciprocal (n : ℕ) {x : K} (hx : x ≠ 0) :
    (H n (n+1:K)).eval x = x^n * (bessel K n).eval (2/x) := by
  rw [eval_H, ← sum_range_reflect (fun j => (n.choose j:K)*rising (n+1:K) (n-j)*x^j) (n+1)]
  simp only [bessel,eval_finsetSum,eval_monomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := mem_range.mp hk; omega
  have hxpow : x^n=x^(n-k)*x^k := by rw [←pow_add, Nat.sub_add_cancel hkn]
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn, bessel_coefficient n k hkn,
    div_pow, hxpow]
  have hf : ((n-k).factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf : (k.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hx,hf,hkf]

end Laguerre
