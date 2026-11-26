import Laguerre.HermiteScaling
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The first correction to Hermite scaling

The first derivative in the scaling parameter is one third of the third
Hermite derivative. The identity follows from the actual polynomial
recurrence and the Hermite Appell identity, without an assumed asymptotic
expansion.
-/

noncomputable section
namespace Laguerre.Hermite
open Polynomial

/-- The source term in the parameter derivative of the scaled Laguerre
recurrence is the second derivative of the next Hermite polynomial. -/
theorem second_derivative_hermite_succ (n : ℕ) :
    derivative^[2] (hermite (n+1)) =
      (n+1:ℤ[X]) * (hermite (n+1) - X * hermite n) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    derivative_hermite_succ, derivative_natCast_mul]
  rw [hermite_succ n]
  push_cast
  ring

/-- Three derivatives of the Hermite recurrence identify the forcing term
needed for the first variation in the scaling parameter. -/
theorem third_derivative_hermite_add_two (n : ℕ) :
    derivative^[3] (hermite (n+2)) =
      X * derivative^[3] (hermite (n+1)) +
        (n+1:ℤ[X]) * derivative^[3] (hermite n) +
        3 * (n+1:ℤ[X]) * (hermite (n+1) - X * hermite n) := by
  rw [hermite_succ (n+1), derivative_hermite_succ]
  rw [iterate_map_add, iterate_derivative_natCast_mul,
    mul_comm X (hermite (n+1)), iterate_derivative_mul_X]
  norm_num only [show 3-1 = 2 by norm_num, nsmul_eq_mul]
  rw [second_derivative_hermite_succ]
  push_cast
  ring

end Laguerre.Hermite

namespace Laguerre
open Polynomial

/-- The first derivative of the actual scaled Laguerre family in its
parameter, at the Hermite limit. This is the coefficient of the first
correction term before solving for an individual root branch. -/
theorem hasDerivAt_hermiteScaling_parameter (n : ℕ) (z : ℂ) :
    HasDerivAt (fun v : ℂ => (hermiteScaling n v).eval z)
      (aeval z (derivative^[3] (Hermite.hermite n)) / 3) 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa [Hermite.hermite, Function.iterate_succ_apply'] using
      (hasDerivAt_const (0:ℂ) (1:ℂ))
  | one =>
    simpa [Hermite.hermite, Function.iterate_succ_apply'] using
      (hasDerivAt_const (0:ℂ) z)
  | more n ih ih' =>
    have ha : HasDerivAt (fun v : ℂ => z + ((n+1:ℕ):ℂ)*v)
        ((n+1:ℕ):ℂ) 0 := by
      simpa only [mul_one, id_eq] using!
        ((hasDerivAt_id (0:ℂ)).const_mul ((n+1:ℕ):ℂ)).const_add z
    have hb : HasDerivAt (fun v : ℂ => ((n+1:ℕ):ℂ)*(1-v*z))
        (-((n+1:ℕ):ℂ)*z) 0 := by
      convert! (((hasDerivAt_id (0:ℂ)).mul_const z).const_sub 1).const_mul
        ((n+1:ℕ):ℂ) using 1
      ring
    have h := (ha.mul ih').add (hb.mul ih)
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_one,
      hermiteScaling_zero, ← algebraMap_int_eq, eval_map_algebraMap] at h
    have hrec := congrArg (aeval z) (Hermite.third_derivative_hermite_add_two n)
    simp only [map_add, map_sub, map_mul, aeval_X, map_natCast, map_ofNat, map_one] at hrec
    have hd :
        ((n+1:ℕ):ℂ) * aeval z (Hermite.hermite (n+1)) +
          z * (aeval z (derivative^[3] (Hermite.hermite (n+1))) / 3) +
          (-((n+1:ℕ):ℂ)*z * aeval z (Hermite.hermite n) +
            ((n+1:ℕ):ℂ) * (aeval z (derivative^[3] (Hermite.hermite n)) / 3)) =
        aeval z (derivative^[3] (Hermite.hermite (n+2))) / 3 := by
      rw [hrec]
      push_cast
      ring
    have h' := h.congr_deriv hd
    simpa only [hermiteScaling_add_two, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, eval_one] using! h'

/-- The derivative-value form of the first correction identity. -/
theorem deriv_hermiteScaling_parameter (n : ℕ) (z : ℂ) :
    deriv (fun v : ℂ => (hermiteScaling n v).eval z) 0 =
      aeval z (derivative^[3] (Hermite.hermite n)) / 3 :=
  (hasDerivAt_hermiteScaling_parameter n z).deriv

end Laguerre
