import Laguerre.MultiformSiegel
import Laguerre.MultiformAnalyticBounds

/-!
# Finite-box auxiliary polynomials for simultaneous logarithms

A rectangular monomial box is converted into a nonzero integer polynomial.
For any finite family of rational linear conditions whose number is at most
half the number of monomials, a projective row-height bound gives an explicit
complex coefficient-mass bound for a polynomial satisfying every condition.

This is the auxiliary-polynomial construction step only. Analytic
extrapolation and the simultaneous logarithmic lower bound are separate
proof obligations.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset MvPolynomial
open scoped Classical

/-- Exponents in a rectangular coordinate-degree box. -/
abbrev DegreeBox {r : ℕ} (D : Fin (r+1) → ℕ) :=
  (i : Fin (r+1)) → Fin (D i+1)

/-- The finitely supported exponent vector belonging to a box index. -/
def boxExponent {r : ℕ} {D : Fin (r+1) → ℕ} (lm : DegreeBox D) :
    Fin (r+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (lm i : ℕ))

@[simp] theorem boxExponent_apply {r : ℕ} {D : Fin (r+1) → ℕ}
    (lm : DegreeBox D) (i : Fin (r+1)) : boxExponent lm i = lm i := by
  simp [boxExponent]

theorem boxExponent_injective {r : ℕ} {D : Fin (r+1) → ℕ} :
    Function.Injective (boxExponent (D := D)) := by
  intro lm μ h
  funext i
  apply Fin.ext
  simpa using congrArg (fun d => d i) h

/-- The polynomial with the specified coefficients in the rectangular box. -/
def boxPolynomial {R : Type*} [CommSemiring R] {r : ℕ}
    {D : Fin (r+1) → ℕ} (p : DegreeBox D → R) : MvPolynomial (Fin (r+1)) R :=
  ∑ lm, MvPolynomial.monomial (boxExponent lm) (p lm)

@[simp] theorem coeff_boxPolynomial {R : Type*} [CommSemiring R] {r : ℕ}
    {D : Fin (r+1) → ℕ} (p : DegreeBox D → R) (lm : DegreeBox D) :
    (boxPolynomial p).coeff (boxExponent lm) = p lm := by
  simp only [boxPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    boxExponent_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem boxPolynomial_ne_zero {R : Type*} [CommSemiring R] {r : ℕ}
    {D : Fin (r+1) → ℕ} {p : DegreeBox D → R} (hp : p ≠ 0) :
    boxPolynomial p ≠ 0 := by
  intro hz
  apply hp
  funext lm
  have hh := coeff_boxPolynomial p lm
  simpa only [hz,MvPolynomial.coeff_zero,Pi.zero_apply] using hh.symm

theorem degreeOf_boxPolynomial_le {R : Type*} [CommSemiring R] {r : ℕ}
    {D : Fin (r+1) → ℕ} (p : DegreeBox D → R) (i : Fin (r+1)) :
    (boxPolynomial p).degreeOf i ≤ D i := by
  unfold boxPolynomial
  apply (MvPolynomial.degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro lm _
  by_cases hp : p lm = 0
  · simp [hp]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ hp,boxExponent_apply]
    exact Nat.le_of_lt_succ (lm i).isLt

theorem map_boxPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    {r : ℕ} {D : Fin (r+1) → ℕ} (φ : R →+* S) (p : DegreeBox D → R) :
    MvPolynomial.map φ (boxPolynomial p) = boxPolynomial (fun lm => φ (p lm)) := by
  simp only [boxPolynomial,map_sum,MvPolynomial.map_monomial]

theorem coefficientMass_boxPolynomial_le {r : ℕ} {D : Fin (r+1) → ℕ}
    (p : DegreeBox D → ℤ) (H : ℝ) (hp : ∀ lm, |(p lm : ℝ)| ≤ Real.exp H) :
    mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) (boxPolynomial p)) ≤
      (Fintype.card (DegreeBox D) : ℝ)*Real.exp H := by
  rw [map_boxPolynomial]
  unfold boxPolynomial
  calc
    _ ≤ ∑ lm, mvCoefficientMass (MvPolynomial.monomial (boxExponent lm) (p lm : ℂ)) :=
      mvCoefficientMass_sum_le Finset.univ _
    _ ≤ ∑ _lm : DegreeBox D, Real.exp H := by
      apply Finset.sum_le_sum
      intro lm _
      simpa only [mvCoefficientMass_monomial,Complex.norm_intCast] using hp lm
    _ = _ := by simp

/-- A nonzero integer auxiliary polynomial satisfying any sufficiently small
family of rational linear conditions, with an explicit coefficient-mass bound. -/
theorem exists_integer_boxPolynomial {ι : Type*} [Fintype ι] {r : ℕ}
    (D : Fin (r+1) → ℕ)
    (φ : ι → MvPolynomial (Fin (r+1)) ℚ →ₗ[ℚ] ℚ)
    {H : ℝ} (hH : 0 ≤ H)
    (hcard : 2*Fintype.card ι ≤ Fintype.card (DegreeBox D))
    (hheight : ∀ i, Height.logHeight
      (fun lm : DegreeBox D => φ i (MvPolynomial.monomial (boxExponent lm) 1)) ≤ H) :
    ∃ P : MvPolynomial (Fin (r+1)) ℤ, P ≠ 0 ∧
      (∀ j, P.degreeOf j ≤ D j) ∧
      (∀ i, φ i (MvPolynomial.map (Int.castRingHom ℚ) P) = 0) ∧
      mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) P) ≤
        Real.exp (H+2*Real.log (Fintype.card (DegreeBox D))) := by
  have hN : 0 < Fintype.card (DegreeBox D) := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  obtain ⟨p,hp,-,hann,hbound⟩ := exists_primitive_integer_kernel_bound_of_half_card
    hN hcard (fun i lm => φ i (MvPolynomial.monomial (boxExponent lm) 1)) hH hheight
  refine ⟨boxPolynomial p,boxPolynomial_ne_zero hp,degreeOf_boxPolynomial_le p,?_,?_⟩
  · intro i
    rw [map_boxPolynomial]
    unfold boxPolynomial
    rw [map_sum]
    change (∑ lm, φ i (MvPolynomial.monomial (boxExponent lm) (p lm : ℚ))) = 0
    have he (lm : DegreeBox D) :
        MvPolynomial.monomial (boxExponent lm) (p lm : ℚ) =
          (p lm : ℚ) • MvPolynomial.monomial (boxExponent lm) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
    simp only [he,map_smul,smul_eq_mul]
    simpa only [mul_comm] using hann i
  · have hh := coefficientMass_boxPolynomial_le p
      (H+Real.log (Fintype.card (DegreeBox D))) hbound
    have hN' : 0 < (Fintype.card (DegreeBox D) : ℝ) := by exact_mod_cast hN
    have he : (Fintype.card (DegreeBox D) : ℝ)*
        Real.exp (H+Real.log (Fintype.card (DegreeBox D))) =
        Real.exp (H+2*Real.log (Fintype.card (DegreeBox D))) := by
      calc
        _ = Real.exp (Real.log (Fintype.card (DegreeBox D)))*
            Real.exp (H+Real.log (Fintype.card (DegreeBox D))) := by rw [Real.exp_log hN']
        _ = Real.exp (Real.log (Fintype.card (DegreeBox D))+
            (H+Real.log (Fintype.card (DegreeBox D)))) := (Real.exp_add _ _).symm
        _ = _ := by congr 1; ring
    exact hh.trans_eq he

end Laguerre.Multiform
