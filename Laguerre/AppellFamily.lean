import Laguerre.AppellResultants
import Laguerre.Basic

/-!
# The two-scale Appell family and its degenerate fibers

Choosing `i` contributions from the first scale and `j` from the second
gives an integral multinomial formula in every characteristic. The
negative integral fibers follow from the falling factorial identity.
-/

namespace Laguerre.Appell
open Polynomial

/-- The polynomial `P⁽ᶜ⁾ₙ,ₛ` of the manuscript, with integral multinomial
coefficients written as products of two binomial coefficients. -/
noncomputable def family {A : Type*} [CommRing A] (n : ℕ) (s c : A) : A[X] :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
    C ((n.choose i : A) * ((n-i).choose j : A) * rising s i * rising s j * c^j) *
      X^(n-(i+j))

private theorem factorial_split (n m i j : ℕ) :
    n.choose i * (n-i).choose j * m.descFactorial i * m.descFactorial j =
      n.descFactorial (i+j) * m.choose i * m.choose j := by
  have h := Nat.descFactorial_mul_descFactorial (n := n) (m := i+j) (k := i) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- All negative integral fibers of degree at least `2m`. -/
theorem family_negative_fiber {A : Type*} [CommRing A] (n m : ℕ) (c : A) (hn : 2*m ≤ n) :
    family n (-(m : A)) c = X^(n-2*m) * residualFamily (n : A) m c := by
  let T (i j : ℕ) := C ((n.descFactorial (i+j) : A) * (m.choose i : A) *
    (m.choose j : A) * (-1)^(i+j) * c^j) * X^(n-(i+j))
  have hterm (i j : ℕ) :
      C ((n.choose i : A) * ((n-i).choose j : A) * rising (-(m : A)) i *
        rising (-(m : A)) j * c^j) * X^(n-(i+j)) = T i j := by
    have he := congrArg (fun a : ℕ => (a : A)) (factorial_split n m i j)
    push_cast at he
    simp only [T, rising_neg_nat, pow_add]
    congr 2
    linear_combination (-1:A)^i * (-1:A)^j * c^j * he
  have sub : Finset.range (m+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
  have cut (i : ℕ) : ∑ j ∈ Finset.range (n+1), T i j = ∑ j ∈ Finset.range (m+1), T i j := by
    symm
    apply Finset.sum_subset sub
    intro j _ hj
    have h : m < j := by simpa using hj
    simp [T, Nat.choose_eq_zero_of_lt h]
  simp only [family, hterm, cut]
  trans ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), T i j
  · symm
    apply Finset.sum_subset sub
    intro i _ hi
    have h : m < i := by simpa using hi
    simp [T, Nat.choose_eq_zero_of_lt h]
  rw [residualFamily_cast, residual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hexp : n-(i+j) = (n-2*m)+(2*m-(i+j)) := by
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    omega
  simp only [T, hexp, pow_add]
  ring

theorem family_zero_fiber {A : Type*} [CommRing A] (n : ℕ) (c : A) :
    family n 0 c = X^n := by
  simpa [residualFamily, falling] using family_negative_fiber n 0 c (by omega)

end Laguerre.Appell
