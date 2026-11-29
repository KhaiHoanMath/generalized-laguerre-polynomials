import Laguerre.AppellReciprocity
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Scale degrees of the bivariate Appell obstruction

The obstruction has degree at most `1736` in its scale variable. Swapping
the two polynomial variables turns that bound into a uniform bound on
the scale degree of each coefficient in the size variable. This is the
coefficient bound needed for a uniform scale growing as `n^(1/3472)`.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial

/-- Swapping the two variables transposes the coefficient indices. -/
theorem bivariate_swap_coeff_coeff {R : Type*} [CommSemiring R]
    (P : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [map_add,coeff_add,hP,hQ]
  | monomial n P =>
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
          simpa only [map_add,coeff_add] using congrArg₂ (· + ·) hP hQ
      | monomial m r =>
          rw [Bivariate.swap_monomial_monomial]
          simp only [coeff_monomial]
          split_ifs <;> simp_all [coeff_monomial]

/-- An outer-degree bound after swapping controls the inner degree of
every coefficient before swapping, including zero coefficients. -/
theorem coefficient_natDegree_le_of_swap {R : Type*} [CommSemiring R]
    (P : R[X][X]) {K : ℕ} (h : (Bivariate.swap P).natDegree ≤ K)
    (i : ℕ) : (P.coeff i).natDegree ≤ K := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hz := natDegree_le_iff_coeff_eq_zero.mp h j hj
  have hz' := congrArg (fun Q : R[X] => Q.coeff i) hz
  simpa only [bivariate_swap_coeff_coeff,coeff_zero] using hz'

/-- Naturality of the obstruction identifies its two variable orders. -/
theorem bivariate_swap_obstruction {R : Type*} [CommRing R]
    (k l : ℕ) :
    Bivariate.swap (obstruction (X : R[X][X]) (C (X : R[X])) k l) =
      obstruction (C (X : R[X])) (X : R[X][X]) k l := by
  have h := map_obstruction (Bivariate.swap (R := R)).toRingHom
    (X : R[X][X]) (C (X : R[X])) k l
  change Bivariate.swap (obstruction (X : R[X][X]) (C (X : R[X])) k l) =
      obstruction (Bivariate.swap (X : R[X][X]))
        (Bivariate.swap (C (X : R[X]))) k l at h
  rw [Bivariate.swap_Y,Bivariate.swap_X] at h
  exact h

/-- Transfer a scale-degree bound to each coefficient in the size variable. -/
theorem obstruction_coefficient_parameter_degree_of_bound
    {R : Type*} [CommRing R] (k l K : ℕ)
    (h : (obstruction (C (X : R[X])) (X : R[X][X]) k l).natDegree ≤ K)
    (i : ℕ) :
    ((obstruction (X : R[X][X]) (C (X : R[X])) k l).coeff i).natDegree ≤ K := by
  apply coefficient_natDegree_le_of_swap
  rwa [bivariate_swap_obstruction]

/-- Every coefficient in the size variable has scale degree at most
`1736`. The bound is independent of both trace indices and the coefficient
index, and requires no degree assumption from the caller. -/
theorem obstruction_bivariate_coefficient_degree
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (k l i : ℕ) :
    ((obstruction (X : R[X][X]) (C (X : R[X])) k l).coeff i).natDegree ≤ 1736 :=
  obstruction_coefficient_parameter_degree_of_bound k l 1736
    (obstruction_parameter_degree (X : R[X]) k l) i

end Laguerre.Appell
