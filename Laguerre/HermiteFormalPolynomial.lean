import Laguerre.HermiteRootDenominators
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The actual scaled Hermite polynomial over formal power series

The polynomial variable is the centered root coordinate, and the power-series
variable is the inverse-square scaling parameter. The recurrence proves its
monicity and its triangular coefficient support. Actual analytic branches
supply its formal roots, with invertible derivative at every Hermite root.
-/

noncomputable section
namespace Laguerre
open Polynomial
open scoped PowerSeries

/-- The scaled recurrence retained as a polynomial in its root coordinate. -/
def scaledHermitePolynomial {R : Type*} [CommRing R] (n : ℕ) (v : R) : R[X] :=
  scaledHermiteValue n Polynomial.X (Polynomial.C v)

theorem scaledHermitePolynomial_add_two {R : Type*} [CommRing R]
    (n : ℕ) (v : R) :
    scaledHermitePolynomial (n+2) v =
      (X+C ((n+1:ℕ)*v))*scaledHermitePolynomial (n+1) v+
      C ((n+1:ℕ):R)*(1-C v*X)*scaledHermitePolynomial n v := by
  simp only [scaledHermitePolynomial,scaledHermiteValue,map_mul,map_natCast]

theorem scaledHermitePolynomial_monic_degree {R : Type*} [CommRing R]
    [Nontrivial R] (n : ℕ) (v : R) :
    (scaledHermitePolynomial n v).IsMonicOfDegree n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermitePolynomial,scaledHermiteValue]
  | one => exact isMonicOfDegree_X R
  | more n ih ih' =>
    rw [scaledHermitePolynomial_add_two]
    have hfirst : IsMonicOfDegree
        ((X+C ((n+1:ℕ)*v))*scaledHermitePolynomial (n+1) v) (n+2) := by
      simpa only [Nat.add_comm 1 (n+1)] using
        (isMonicOfDegree_X_add_one ((n+1:ℕ)*v)).mul ih'
    apply hfirst.add_right
    have hlin : (C ((n+1:ℕ):R)*(1-C v*X)).natDegree≤1 := by
      apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hh := (natDegree_mul_le (p:=C ((n+1:ℕ):R)*(1-C v*X))
      (q:=scaledHermitePolynomial n v)).trans
        (Nat.add_le_add hlin (le_of_eq ih.natDegree_eq))
    omega

/-- The actual formal family; the two variables have distinct roles. -/
def hermiteFormalPolynomial {R : Type*} [CommRing R] (n : ℕ) : (R⟦X⟧)[X] :=
  scaledHermitePolynomial n PowerSeries.X

theorem hermiteFormalPolynomial_monic_degree {R : Type*} [CommRing R]
    [Nontrivial R] (n : ℕ) :
    (hermiteFormalPolynomial (R:=R) n).IsMonicOfDegree n :=
  scaledHermitePolynomial_monic_degree n _

private theorem hermiteFormalPolynomial_expansion {R : Type*} [CommRing R] (n : ℕ) :
    hermiteFormalPolynomial (R:=R) (n+2)=
      X*hermiteFormalPolynomial (n+1)+
      C (PowerSeries.C ((n+1:ℕ):R))*(C PowerSeries.X*hermiteFormalPolynomial (n+1))+
      C (PowerSeries.C ((n+1:ℕ):R))*hermiteFormalPolynomial n-
      C (PowerSeries.C ((n+1:ℕ):R))*(C PowerSeries.X*(X*hermiteFormalPolynomial n)) := by
  unfold hermiteFormalPolynomial
  rw [scaledHermitePolynomial_add_two]
  simp only [map_mul,map_natCast]
  ring

/-- Every monomial has total degree at most the polynomial degree. -/
theorem hermiteFormalPolynomial_degree_support {R : Type*} [CommRing R]
    (n i k : ℕ) (h : n < i + k) :
    PowerSeries.coeff k ((hermiteFormalPolynomial (R:=R) n).coeff i)=0 := by
  induction n using Nat.twoStepInduction generalizing i k with
  | zero =>
    simp only [hermiteFormalPolynomial,scaledHermitePolynomial,scaledHermiteValue,
      Polynomial.coeff_one]
    split_ifs with hi
    · subst i
      simp [PowerSeries.coeff_one,show k≠0 by omega]
    · simp
  | one =>
    simp only [hermiteFormalPolynomial,scaledHermitePolynomial,scaledHermiteValue,
      Polynomial.coeff_X]
    split_ifs with hi
    · subst i
      simp [PowerSeries.coeff_one,show k≠0 by omega]
    · simp
  | more n ih ih' =>
    rw [hermiteFormalPolynomial_expansion]
    simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      map_sub,map_add,PowerSeries.coeff_C_mul]
    cases i with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero,map_zero,mul_zero,zero_add,sub_zero]
      rw [ih 0 k (by omega),mul_zero,add_zero]
      cases k with
      | zero => omega
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul,ih' 0 k (by omega),mul_zero]
    | succ i =>
      simp only [Polynomial.coeff_X_mul]
      rw [ih' i k (by omega),ih (i+1) k (by omega),mul_zero,add_zero,zero_add]
      cases k with
      | zero => simp
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul,
          ih' (i+1) k (by omega),ih i k (by omega)]
        simp

/-- Setting the formal parameter to zero gives the Hermite special fiber. -/
theorem hermiteFormalPolynomial_map_constantCoeff {R : Type*} [CommRing R] (n : ℕ) :
    (hermiteFormalPolynomial (R:=R) n).map PowerSeries.constantCoeff=
      (Hermite.hermite n).map (Int.castRingHom R) := by
  unfold hermiteFormalPolynomial scaledHermitePolynomial
  change (Polynomial.mapRingHom (PowerSeries.constantCoeff : R⟦X⟧→+*R))
    (scaledHermiteValue n Polynomial.X (Polynomial.C PowerSeries.X))=_
  rw [map_scaledHermiteValue]
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C,
    PowerSeries.constantCoeff_X,Polynomial.C_0]
  rw [scaledHermiteValue_zero]
  rfl

namespace HermiteDiskBranch
variable {n : ℕ} {z : ℂ} (f : HermiteDiskBranch n z)

/-- The formal root is the Taylor series of the given analytic branch. -/
theorem eval_formalPolynomial :
    (hermiteFormalPolynomial n).eval f.formalSeries=0 := by
  unfold hermiteFormalPolynomial scaledHermitePolynomial
  change (Polynomial.evalRingHom f.formalSeries)
    (scaledHermiteValue n Polynomial.X (Polynomial.C PowerSeries.X))=0
  rw [map_scaledHermiteValue]
  simpa using f.formalSeries_isRoot

/-- The initial derivative is exactly the derivative of the Hermite fiber. -/
theorem constantCoeff_eval_formalPolynomial_derivative :
    PowerSeries.constantCoeff ((hermiteFormalPolynomial n).derivative.eval f.formalSeries)=
      aeval z (Polynomial.derivative (Hermite.hermite n)) := by
  rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map,
    hermiteFormalPolynomial_map_constantCoeff,f.constantCoeff_formalSeries]
  rw [Polynomial.derivative_map,Polynomial.eval_map]
  rfl

/-- The reciprocal derivative is an actual inverse in the formal-series ring. -/
theorem eval_formalPolynomial_derivative_mul_inv
    (hz : aeval z (Hermite.hermite n)=0) :
    (hermiteFormalPolynomial n).derivative.eval f.formalSeries*
      ((hermiteFormalPolynomial n).derivative.eval f.formalSeries)⁻¹=1 := by
  apply PowerSeries.mul_inv_cancel
  rw [f.constantCoeff_eval_formalPolynomial_derivative]
  exact Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz

end HermiteDiskBranch

theorem formalSeries_injective {ι : Type*} {n : ℕ} {z : ι→ℂ}
    (f : ∀i,HermiteDiskBranch n (z i)) (hz : Function.Injective z) :
    Function.Injective (fun i=>(f i).formalSeries) := by
  intro i j h
  apply hz
  have hc := congrArg PowerSeries.constantCoeff h
  simpa using hc

end Laguerre
