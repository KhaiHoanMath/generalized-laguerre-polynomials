import Laguerre.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The normalized Taylor expansion about a simple Laguerre root -/

noncomputable section
open Finset Polynomial
namespace Laguerre.Energy

variable {K : Type*} [Field K] [CharZero K]

private def derivH (n : ℕ) (s : K) (k : ℕ) := derivative^[k] (H n s)

omit [CharZero K] in
private theorem derivH_succ (n : ℕ) (s : K) (k : ℕ) :
    derivative (derivH n s k) = derivH n s (k+1) :=
  (Function.iterate_succ_apply' derivative k (H n s)).symm

/-- Equation (3.4), before evaluating at a root. -/
private theorem iterated_ode (n : ℕ) (s : K) (k : ℕ) :
    X * derivH n s (k+2) - (X + C (s + n - 1 - k)) * derivH n s (k+1) +
      C ((n:K)-k) * derivH n s k = 0 := by
  induction k with
  | zero => simpa [derivH] using ode_H n s
  | succ k ih =>
    have h := congrArg derivative ih
    simp only [map_add, map_sub, derivative_mul, derivative_X, derivative_C,
      derivative_zero, add_zero, one_mul, derivH_succ] at h
    push_cast
    simp only [map_sub, map_add, map_one] at h ⊢
    linear_combination h

/-- The value of the kth derivative divided by the first derivative at the center. -/
def rootJet (n : ℕ) (s α : K) (k : ℕ) : K :=
  (derivH n s k).eval α / (derivative (H n s)).eval α

omit [CharZero K] in
theorem rootJet_zero {n : ℕ} {s α : K} (h : (H n s).IsRoot α) :
    rootJet n s α 0 = 0 := by simp [rootJet, derivH, h.eq_zero]

theorem rootJet_one {n : ℕ} {s α : K} (hα : α ≠ 0) (h : (H n s).IsRoot α) :
    rootJet n s α 1 = 1 := by
  simpa [rootJet, derivH] using div_self (derivative_ne_zero_at_nonzero_root n s hα h)

theorem rootJet_recurrence (n : ℕ) (s α : K) (k : ℕ) :
    α * rootJet n s α (k+2) =
    (α + (n:K) + s - 1 - (k:K)) * rootJet n s α (k+1) -
      ((n:K)-(k:K)) * rootJet n s α k := by
  have h := congrArg (fun P : K[X] => P.eval α) (iterated_ode n s k)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at h
  unfold rootJet
  linear_combination h / (derivative (H n s)).eval α

omit [CharZero K] in
private theorem taylor_coeff_derivH (n k : ℕ) (s α : K) :
    (taylor α (H n s)).coeff k * (k.factorial:K) = (derivH n s k).eval α := by
  rw [taylor_coeff, derivH, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul, mul_comm]

/-- At any second root the normalized Taylor expansion has zero value.
Both its constant term and the finite summation bounds are explicit. -/
theorem second_root_taylor {n : ℕ} {s α β : K}
    (hα : (H n s).IsRoot α) (hβ : (H n s).IsRoot β) (hα₀ : α ≠ 0) (hβα : β ≠ α) :
    1 + ∑ k ∈ Icc 2 n, rootJet n s α k / (k.factorial : K) * (β-α)^(k-1) = 0 := by
  classical
  have hn : 1 ≤ n := by
    by_contra! h
    have e : n = 0 := by omega
    simp [e, IsRoot.def] at hα
  let D := (derivative (H n s)).eval α
  let z := β-α
  have hD : D ≠ 0 := derivative_ne_zero_at_nonzero_root n s hα₀ hα
  have hz : z ≠ 0 := sub_ne_zero.mpr hβα
  have hset : range (n+1) = insert 0 (insert 1 (Icc 2 n)) := by ext k; simp; omega
  have h := (taylor α (H n s)).eval_eq_sum_range' (n := n+1) (by simp) z
  have hval : (taylor α (H n s)).eval z = 0 := by
    simpa [taylor_apply, eval_comp, z] using hβ.eq_zero
  rw [hval, hset, sum_insert (by simp), sum_insert (by simp)] at h
  simp only [taylor_coeff_zero, hα.eq_zero, zero_mul, zero_add, taylor_coeff_one, pow_one] at h
  apply mul_right_cancel₀ (mul_ne_zero hD hz)
  rw [zero_mul, add_mul, one_mul, sum_mul]
  rw [h]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hh := (mem_Icc.mp hk).1
  have hpow : z^k = z^(k-1)*z := by rw [← pow_succ]; congr 1; omega
  have hf : (k.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change ((derivH n s k).eval α / D / (k.factorial:K)*z^(k-1))*(D*z) = _
  rw [hpow, ← taylor_coeff_derivH n k s α]
  field_simp

end Laguerre.Energy
