import Laguerre.GaloisSplittingCertificateExists
import Laguerre.LowDegreeArithmetic

/-!
# Exact executable Galois-exception tests and bounded rows

The polynomial is encoded by its integer coefficients. Searching finite
splitting-field certificates computes its exact splitting-field degree,
which decides containment of the alternating group. Degrees one through
four are handled by the proved low-degree arithmetic theorem.

The row below is exact on its supplied parameter interval. Turning it into
a complete executable row requires a specified computable Runge parameter
bound; no such bound is assumed or silently supplied by this module. The exhaustive certificate
search is not intended as a practical Galois-group implementation.
-/

namespace Laguerre
open Polynomial Finset
set_option backward.isDefEq.respectTransparency.types false

/-- An executable expression for the integer Laguerre polynomial. -/
def laguerrePolynomialCode (n s : ℕ) : ExactPolynomialCode ℤ :=
  ExactPolynomialCode.ofList (List.ofFn fun i : Fin (n + 1) =>
    (n.choose i.val : ℤ) * rising (s : ℤ) (n - i.val))

theorem laguerrePolynomialCode_polynomial (n s : ℕ) :
    (laguerrePolynomialCode n s).polynomial = H n (s : ℤ) := by
  ext k
  rw [ExactPolynomialCode.coeff_polynomial]
  simp only [laguerrePolynomialCode, ExactPolynomialCode.coeff_ofList,
    List.getElem?_ofFn, coeff_H]
  by_cases hk : k < n + 1
  · simp only [dif_pos hk, Option.getD_some]
  · simp only [dif_neg hk, Option.getD_none]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem laguerrePolynomialCode_monic (n s : ℕ) :
    (laguerrePolynomialCode n s).polynomial.Monic := by
  rw [laguerrePolynomialCode_polynomial]
  exact monic_H n (s : ℤ)

theorem laguerrePolynomialCode_separable (n s : ℕ) (hs : 0 < s) :
    ((laguerrePolynomialCode n s).polynomial.map (Int.castRingHom ℚ)).Separable := by
  simpa only [laguerrePolynomialCode_polynomial, map_H, map_natCast] using
    Adelic.laguerre_separable n hs

/-- Exact splitting-field degree by terminating, verified certificate
search. The positive-parameter proof is erased from the program. -/
def laguerreSplittingDegree (n s : ℕ) (hs : 0 < s) : ℕ :=
  GaloisSplittingCertificate.splittingDegree (laguerrePolynomialCode n s)
    (laguerrePolynomialCode_monic n s) (laguerrePolynomialCode_separable n s hs)

theorem laguerreSplittingDegree_spec (n s : ℕ) (hs : 0 < s) :
    laguerreSplittingDegree n s hs = Module.finrank ℚ (H n (s : ℚ)).SplittingField := by
  unfold laguerreSplittingDegree
  rw [GaloisSplittingCertificate.splittingDegree_spec]
  have hp : (laguerrePolynomialCode n s).polynomial.map (Int.castRingHom ℚ) = H n (s : ℚ) := by
    rw [laguerrePolynomialCode_polynomial, map_H, map_natCast]
  exact congrArg (fun p : ℚ[X] => Module.finrank ℚ p.SplittingField) hp

/-- A terminating Boolean test for failure of alternating containment at
a positive integral pair. It uses exact certificates, with no Galois oracle. -/
def galoisExceptionTest (n s : ℕ) : Bool :=
  if hs : 0 < s then
    if 5 ≤ n then decide (2 * laguerreSplittingDegree n s hs < n.factorial) else false
  else false

/-- Exact meaning of the executable Galois-exception test, in the actual
complex-root permutation action. -/
theorem galoisExceptionTest_eq_true (n s : ℕ) :
    galoisExceptionTest n s = true ↔
      0 < n ∧ 0 < s ∧ ¬ContainsAlternating (H n (s : ℚ)) := by
  unfold galoisExceptionTest
  split_ifs with hs hn
  · rw [decide_eq_true_eq, laguerreSplittingDegree_spec]
    have h := containsAlternating_H_iff_factorial_le_two_mul_splittingDegree
      (n := n) (s := s) (by omega) hs
    constructor
    · intro hlt
      exact ⟨by omega, hs, fun hc => (not_le_of_gt hlt) (h.mp hc)⟩
    · rintro ⟨_, _, hnot⟩
      exact Nat.lt_of_not_ge (fun hle => hnot (h.mpr hle))
  · simp only [false_iff]
    rintro ⟨hn0, _, hnot⟩
    exact hnot (arithmetic_degree_le_four hn0 (by omega) hs).2
  · simp only [false_iff]
    exact fun h => hs h.2.1

/-- The exact Galois-exception row up to an explicitly supplied parameter
bound. Constructing a computable complete Runge bound is a separate step. -/
def galoisExceptionRowUpTo (n B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter fun s => galoisExceptionTest n s = true

theorem mem_galoisExceptionRowUpTo (n B s : ℕ) :
    s ∈ galoisExceptionRowUpTo n B ↔
      s ≤ B ∧ 0 < n ∧ 0 < s ∧ ¬ContainsAlternating (H n (s : ℚ)) := by
  simp only [galoisExceptionRowUpTo, Finset.mem_filter, Finset.mem_range,
    galoisExceptionTest_eq_true, Nat.lt_succ_iff]

/-- Both arithmetic failures can be checked exactly in a finite parameter
interval. No effective Runge bound is needed to justify this bounded search. -/
def arithmeticExceptionRowUpTo (n B : ℕ) : Finset ℕ :=
  if 5 ≤ n then
    ((Finset.range (B + 1)).erase 0).filter fun s =>
      Laguerre.hasProperFactor n s = true ∨ galoisExceptionTest n s = true
  else ∅

theorem mem_arithmeticExceptionRowUpTo (n B s : ℕ) :
    s ∈ arithmeticExceptionRowUpTo n B ↔
      s ≤ B ∧ 0 < n ∧ 0 < s ∧
        (¬Irreducible (H n (s : ℚ)) ∨ ¬ContainsAlternating (H n (s : ℚ))) := by
  unfold arithmeticExceptionRowUpTo
  split_ifs with hn
  · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range,
      Nat.lt_succ_iff, galoisExceptionTest_eq_true]
    constructor
    · rintro ⟨⟨hs, hB⟩, hbad⟩
      have hspos : 0 < s := Nat.pos_of_ne_zero hs
      exact ⟨hB, by omega, hspos, hbad.imp
        ((Laguerre.hasProperFactor_eq_true (by omega) hspos).mp) (fun h => h.2.2)⟩
    · rintro ⟨hB, hn0, hs, hbad⟩
      exact ⟨⟨Nat.ne_of_gt hs, hB⟩, hbad.imp
        ((Laguerre.hasProperFactor_eq_true (by omega) hs).mpr) (fun h => ⟨hn0, hs, h⟩)⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_, hn0, hs, hbad⟩
    exact hn (five_le_degree_of_arithmetic_exception hn0 hs hbad)

end Laguerre
