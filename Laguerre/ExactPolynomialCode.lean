import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic

/-!
# Executable codes for exact polynomial certificates

The mathematical polynomial APIs need not supply executable coefficient
operations. These finite expression trees provide integer and rational
arithmetic directly, with proved interpretation in `Polynomial R`.
Equality is checked on a finite coefficient table, up to a proved degree
bound. No numerical root approximation or algebraic-number oracle is used.
-/

namespace Laguerre

/-- A finite arithmetic expression in one indeterminate. -/
inductive ExactPolynomialCode (R : Type*) where
  | const (r : R)
  | var
  | add (p q : ExactPolynomialCode R)
  | mul (p q : ExactPolynomialCode R)
  | neg (p : ExactPolynomialCode R)
  deriving Encodable

namespace ExactPolynomialCode
open Polynomial

variable {R : Type*}

/-- Change the coefficient representation without evaluating the expression. -/
def map {S : Type*} (f : R → S) : ExactPolynomialCode R → ExactPolynomialCode S
  | const r => const (f r)
  | var => var
  | add p q => add (map f p) (map f q)
  | mul p q => mul (map f p) (map f q)
  | neg p => neg (map f p)

/-- Substitute one finite polynomial expression into another. -/
def comp (p q : ExactPolynomialCode R) : ExactPolynomialCode R :=
  match p with
  | const r => const r
  | var => q
  | add a b => add (comp a q) (comp b q)
  | mul a b => mul (comp a q) (comp b q)
  | neg a => neg (comp a q)

/-- An elementary upper bound for the degree, allowing cancellation. -/
def degreeBound : ExactPolynomialCode R → ℕ
  | const _ => 0
  | var => 1
  | add p q => max p.degreeBound q.degreeBound
  | mul p q => p.degreeBound + q.degreeBound
  | neg p => p.degreeBound

variable [CommRing R]

/-- Interpretation in the ordinary mathematical polynomial ring. -/
noncomputable def polynomial : ExactPolynomialCode R → R[X]
  | const r => C r
  | var => X
  | add p q => p.polynomial + q.polynomial
  | mul p q => p.polynomial * q.polynomial
  | neg p => -p.polynomial

@[simp] theorem polynomial_map {S : Type*} [CommRing S] (f : R →+* S)
    (p : ExactPolynomialCode R) :
    (p.map f).polynomial = p.polynomial.map f := by
  induction p with
  | const r => simp [map, polynomial]
  | var => simp [map, polynomial]
  | add p q hp hq => simp [map, polynomial, hp, hq]
  | mul p q hp hq => simp [map, polynomial, hp, hq]
  | neg p hp => simp [map, polynomial, hp]

@[simp] theorem polynomial_comp (p q : ExactPolynomialCode R) :
    (p.comp q).polynomial = p.polynomial.comp q.polynomial := by
  induction p with
  | const r => simp [comp, polynomial]
  | var => simp [comp, polynomial]
  | add p r hp hr => simp [comp, polynomial, hp, hr, Polynomial.add_comp]
  | mul p r hp hr => simp [comp, polynomial, hp, hr, Polynomial.mul_comp]
  | neg p hp => simp [comp, polynomial, hp, Polynomial.neg_comp]

/-- Exact coefficient arithmetic, including finite integer convolution. -/
def coeff : ExactPolynomialCode R → ℕ → R
  | const r, k => if k = 0 then r else 0
  | var, k => if k = 1 then 1 else 0
  | add p q, k => p.coeff k + q.coeff k
  | mul p q, k => ∑ ij ∈ Finset.antidiagonal k, p.coeff ij.1 * q.coeff ij.2
  | neg p, k => -p.coeff k

@[simp] theorem coeff_polynomial (p : ExactPolynomialCode R) (k : ℕ) :
    p.polynomial.coeff k = p.coeff k := by
  induction p generalizing k with
  | const r => simp [polynomial, coeff, coeff_C]
  | var => simp [polynomial, coeff, coeff_X, eq_comm]
  | add p q hp hq => simp [polynomial, coeff, hp, hq]
  | mul p q hp hq => simp [polynomial, coeff, coeff_mul, hp, hq]
  | neg p hp => simp [polynomial, coeff, hp]

theorem natDegree_le (p : ExactPolynomialCode R) :
    p.polynomial.natDegree ≤ p.degreeBound := by
  induction p with
  | const r => simp [polynomial, degreeBound]
  | var => simp [polynomial, degreeBound, natDegree_X_le]
  | add p q hp hq =>
    exact (natDegree_add_le _ _).trans (max_le_max hp hq)
  | mul p q hp hq =>
    exact natDegree_mul_le.trans (Nat.add_le_add hp hq)
  | neg p hp => simpa only [polynomial, degreeBound, natDegree_neg] using hp

/-- Exact equality testing in a finite coefficient interval. -/
def equal [DecidableEq R] (p q : ExactPolynomialCode R) : Bool :=
  decide (∀ k : Fin (max p.degreeBound q.degreeBound + 1), p.coeff k = q.coeff k)

theorem equal_eq_true [DecidableEq R] (p q : ExactPolynomialCode R) :
    p.equal q = true ↔ p.polynomial = q.polynomial := by
  rw [equal, decide_eq_true_eq]
  constructor
  · intro h
    ext k
    by_cases hk : k < max p.degreeBound q.degreeBound + 1
    · simpa only [coeff_polynomial] using h ⟨k, hk⟩
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · exact lt_of_le_of_lt q.natDegree_le (by omega)
      · exact lt_of_le_of_lt p.natDegree_le (by omega)
  · intro h k
    simpa only [coeff_polynomial] using congrArg (fun r : R[X] => r.coeff k) h

/-- The exact degree is obtained from the finite coefficient table. -/
def natDegree [DecidableEq R] (p : ExactPolynomialCode R) : ℕ :=
  Nat.findGreatest (fun k => p.coeff k ≠ 0) p.degreeBound

theorem natDegree_eq [DecidableEq R] (p : ExactPolynomialCode R) :
    p.natDegree = p.polynomial.natDegree := by
  apply le_antisymm
  · by_cases h : p.natDegree = 0
    · rw [h]; exact Nat.zero_le _
    · have hc : p.coeff p.natDegree ≠ 0 :=
        (Nat.findGreatest_eq_iff.mp rfl).2.1 h
      exact le_natDegree_of_ne_zero (by simpa only [coeff_polynomial] using hc)
  · by_cases h : p.polynomial = 0
    · simp [h]
    · apply Nat.le_findGreatest p.natDegree_le
      rw [← coeff_polynomial, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr h

/-- Exact monicity testing. -/
def monic [DecidableEq R] (p : ExactPolynomialCode R) : Bool :=
  decide (p.coeff p.natDegree = 1)

theorem monic_eq_true [DecidableEq R] (p : ExactPolynomialCode R) :
    p.monic = true ↔ p.polynomial.Monic := by
  simp only [monic, decide_eq_true_eq, natDegree_eq, ← coeff_polynomial, coeff_natDegree, Monic]

/-- A finite power expression. -/
def pow (p : ExactPolynomialCode R) : ℕ → ExactPolynomialCode R
  | 0 => const 1
  | n + 1 => mul (pow p n) p

@[simp] theorem polynomial_pow (p : ExactPolynomialCode R) (n : ℕ) :
    (p.pow n).polynomial = p.polynomial ^ n := by
  induction n with
  | zero => simp [pow, polynomial]
  | succ n hn => simp [pow, polynomial, hn, pow_succ]

/-- A finite sum of expression trees. -/
def sumList : List (ExactPolynomialCode R) → ExactPolynomialCode R
  | [] => const 0
  | p :: l => add p (sumList l)

@[simp] theorem polynomial_sumList (l : List (ExactPolynomialCode R)) :
    (sumList l).polynomial = (l.map polynomial).sum := by
  induction l with
  | nil => simp [sumList, polynomial]
  | cons p l hl => simp [sumList, polynomial, hl]

/-- A sum indexed by a finite interval, with a computable enumeration. -/
def sumFin {n : ℕ} (p : Fin n → ExactPolynomialCode R) : ExactPolynomialCode R :=
  sumList (List.ofFn p)

@[simp] theorem polynomial_sumFin {n : ℕ} (p : Fin n → ExactPolynomialCode R) :
    (sumFin p).polynomial = ∑ i, (p i).polynomial := by
  simp [sumFin, List.map_ofFn, List.sum_ofFn]

/-- Horner representation of an ascending coefficient list. -/
def ofList : List R → ExactPolynomialCode R
  | [] => const 0
  | a :: l => add (const a) (mul var (ofList l))

@[simp] theorem coeff_ofList (l : List R) (k : ℕ) :
    (ofList l).coeff k = l[k]?.getD 0 := by
  rw [← coeff_polynomial]
  induction l generalizing k with
  | nil => simp [ofList, polynomial]
  | cons a l hl =>
    cases k with
    | zero => simp [ofList, polynomial]
    | succ k => simp [ofList, polynomial, coeff_X_mul, hl]

/-- Every mathematical polynomial has a finite expression code. -/
theorem exists_code (p : R[X]) : ∃ c : ExactPolynomialCode R, c.polynomial = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨add a b, rfl⟩
  | monomial n r =>
    exact ⟨mul (const r) (pow var n), by simp [polynomial, C_mul_X_pow_eq_monomial]⟩

end ExactPolynomialCode
end Laguerre
