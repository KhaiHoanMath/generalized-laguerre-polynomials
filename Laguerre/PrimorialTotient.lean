import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary lower density of integers avoiding small prime factors

The reciprocal of the totient density of the primorial up to `E` is at
most `2 * sqrt E`.  The proof uses only Euler's totient formula and the
elementary inequality `p * (p - 2) ≤ (p - 1)^2` at odd primes.
-/

noncomputable section
namespace Laguerre
open Finset Nat

private theorem primorial_add_one (m : ℕ) :
    primorial (m + 1) = primorial m * (if (m + 1).Prime then m + 1 else 1) := by
  simp [primorial, Finset.prod_filter, Finset.prod_range_succ]

private theorem totient_primorial_mul_new_prime {m p : ℕ}
    (hp : p.Prime) (hmp : m < p) :
    (primorial m * p).totient = (primorial m).totient * (p - 1) := by
  rw [Nat.totient_mul, Nat.totient_prime hp]
  exact (hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact hmp.not_ge (hp.dvd_primorial_iff.mp h))).symm

private theorem primorial_sq_le_four_mul_totient_sq_odd (k : ℕ) :
    (primorial (2*k+3) : ℝ)^2 ≤
      4*(2*(k:ℝ)+3)*((primorial (2*k+3)).totient : ℝ)^2 := by
  induction k with
  | zero =>
    norm_num [show primorial 3 = 6 by decide, show Nat.totient 6 = 2 by decide]
  | succ k ih =>
    have heven : primorial (2*k+4) = primorial (2*k+3) := by
      convert primorial_succ (n := 2*k+3) (by omega) ⟨k+1, by omega⟩ using 1
    have hstep : primorial (2*(k+1)+3) =
        primorial (2*k+3) * (if (2*k+5).Prime then 2*k+5 else 1) := by
      rw [show 2*(k+1)+3 = (2*k+4)+1 by omega, primorial_add_one, heven]
    rw [hstep]
    by_cases hp : (2*k+5).Prime
    · simp only [hp, ite_true]
      rw [totient_primorial_mul_new_prime hp (by omega)]
      have ht : 0 ≤ ((primorial (2*k+3)).totient : ℝ)^2 := sq_nonneg _
      have hscaled := mul_le_mul_of_nonneg_right ih
        (sq_nonneg (2*(k:ℝ)+5))
      push_cast at hscaled ⊢
      nlinarith
    · simp only [hp, ite_false, mul_one]
      push_cast
      nlinarith [sq_nonneg ((primorial (2*k+3)).totient : ℝ)]

/-- A squared form of the primorial totient-density bound. -/
theorem primorial_sq_le_four_mul_totient_sq {E : ℕ} (hE : 1 ≤ E) :
    (primorial E : ℝ)^2 ≤ 4*(E : ℝ)*((primorial E).totient : ℝ)^2 := by
  by_cases hsmall : E ≤ 2
  · interval_cases E <;> norm_num [show Nat.totient 2 = 1 by decide] at *
  rcases Nat.even_or_odd E with hEven | hOdd
  · obtain ⟨k, rfl⟩ := hEven
    have hk : 2 ≤ k := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have heq : 2 + j + (2 + j) = 2*j+4 := by omega
    rw [heq]
    have hp : primorial (2*j+4) = primorial (2*j+3) := by
      convert primorial_succ (n := 2*j+3) (by omega) ⟨j+1, by omega⟩ using 1
    rw [hp]
    have h := primorial_sq_le_four_mul_totient_sq_odd j
    push_cast
    nlinarith [sq_nonneg ((primorial (2*j+3)).totient : ℝ)]
  · obtain ⟨k, rfl⟩ := hOdd
    have hk : 1 ≤ k := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have heq : 2*(1+j)+1 = 2*j+3 := by omega
    rw [heq]
    simpa using primorial_sq_le_four_mul_totient_sq_odd j

/-- The exact elementary square-root lower density for the primorial. -/
theorem primorial_le_two_sqrt_mul_totient {E : ℕ} (hE : 1 ≤ E) :
    (primorial E : ℝ) ≤ 2*Real.sqrt E*((primorial E).totient : ℝ) := by
  have hs := primorial_sq_le_four_mul_totient_sq hE
  have hroot : (Real.sqrt (E : ℝ))^2 = E := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (0 : ℝ) ≤ primorial E := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (primorial E).totient := Nat.cast_nonneg _
  apply (sq_le_sq₀ hp (by positivity : 0 ≤ 2*Real.sqrt E*((primorial E).totient : ℝ))).mp
  calc
    _ ≤ 4*(E : ℝ)*((primorial E).totient : ℝ)^2 := hs
    _ = (2*Real.sqrt E*((primorial E).totient : ℝ))^2 := by
      rw [mul_pow, mul_pow, hroot]
      ring

end Laguerre
