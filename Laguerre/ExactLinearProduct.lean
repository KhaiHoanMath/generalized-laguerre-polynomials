import Laguerre.ExactPolynomialCode
import Mathlib.Algebra.Polynomial.Splits

/-!
# Finite coefficient certificates for products of linear factors

The coefficients of `∏ (Y-rᵢ(X))` are represented by executable expression
trees in `X`. This lets a splitting-field certificate check the entire
factorization through finitely many exact polynomial identities.
-/

namespace Laguerre.ExactPolynomialCode
open Polynomial

variable {R : Type*} [CommRing R]

/-- The coefficient of `Y^k` in the formal product of the coded linear
factors `Y-r(X)`. -/
def linearProductCoeff : List (ExactPolynomialCode R) → ℕ → ExactPolynomialCode R
  | [], k => const (if k = 0 then 1 else 0)
  | r :: l, k => add (match k with
      | 0 => const 0
      | j + 1 => linearProductCoeff l j)
      (neg (mul r (linearProductCoeff l k)))

/-- The corresponding bivariate polynomial, used only to prove correctness. -/
noncomputable def linearProductPolynomial (l : List (ExactPolynomialCode R)) : R[X][X] :=
  (l.map fun r => X - C r.polynomial).prod

@[simp] theorem polynomial_linearProductCoeff (l : List (ExactPolynomialCode R)) (k : ℕ) :
    (linearProductCoeff l k).polynomial = (linearProductPolynomial l).coeff k := by
  induction l generalizing k with
  | nil =>
    cases k <;> simp [linearProductCoeff, linearProductPolynomial, polynomial, coeff_one]
  | cons r l hl =>
    cases k with
    | zero =>
      simp [linearProductCoeff, linearProductPolynomial, polynomial, sub_mul, hl]
    | succ k =>
      simp [linearProductCoeff, linearProductPolynomial, polynomial, sub_mul,
        coeff_X_mul, hl]
      ring

theorem natDegree_linearProductPolynomial [Nontrivial R]
    (l : List (ExactPolynomialCode R)) :
    (linearProductPolynomial l).natDegree = l.length := by
  have h := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card
    ((l.map polynomial : List R[X]) : Multiset R[X])
  simpa [linearProductPolynomial, List.map_map, Function.comp_def] using h

@[simp] theorem map_linearProductPolynomial {S : Type*} [CommRing S]
    (f : R[X] →+* S) (l : List (ExactPolynomialCode R)) :
    (linearProductPolynomial l).map f =
      (l.map fun r => (X : S[X]) - C (f r.polynomial)).prod := by
  simp [linearProductPolynomial, Polynomial.map_list_prod, List.map_map, Function.comp_def]

/-- Coefficient congruences modulo an ideal certify the full specialized
factorization after applying any homomorphism that kills those differences. -/
theorem map_eq_linearProduct_of_coeff
    {S : Type*} [CommRing S] [Nontrivial S]
    (f : R[X] →+* S) (p : R[X]) (l : List (ExactPolynomialCode R))
    (hn : p.natDegree ≤ l.length)
    (hc : ∀ k : Fin (l.length + 1),
      f ((linearProductCoeff l k).polynomial) = f (C (p.coeff k))) :
    p.map (f.comp C) = (l.map fun r => (X : S[X]) - C (f r.polynomial)).prod := by
  classical
  rw [← map_linearProductPolynomial f l]
  ext k
  rw [coeff_map, coeff_map, RingHom.comp_apply]
  by_cases hk : k < l.length + 1
  · have h := hc ⟨k, hk⟩
    rw [polynomial_linearProductCoeff] at h
    exact h.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k), map_zero,
      coeff_eq_zero_of_natDegree_lt, map_zero]
    have : Nontrivial R := (f.comp C).domain_nontrivial
    rw [natDegree_linearProductPolynomial]
    omega

end Laguerre.ExactPolynomialCode
