import Laguerre.RungeFixedFieldFiniteness
import Laguerre.RungeEffectiveExceptions
import Laguerre.GaloisExceptionSearch

/-!
# Corollary 1.2: finiteness and exact executable membership

The actual positive integral Galois exceptions form a finite set. The
proof supplies the concrete arithmetic specialization, the infinity
places of every eligible fixed field, integral Runge auxiliaries, and
complete analytic branch coverage. No Runge or finiteness assumption
remains in the statements below.

`galoisExceptionTest` decides membership, and the imported bounded-row
functions enumerate exact finite intervals. The complete effective part
still requires an executable construction of a global Runge parameter
cutoff. The qualitative finiteness theorem is not such a construction.
-/

namespace Laguerre

open Polynomial

/-- There are only finitely many positive integral pairs whose actual
Galois action fails to contain the alternating group. -/
theorem galois_exception_pairs_finite :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      ¬ContainsAlternating (H p.1 (p.2 : ℚ))} := by
  apply RungeEffective.galois_exception_pairs_finite_of_fixedFields
  intro n hn U htrans hmiss
  let := htrans
  exact RungeInfinity.fixedField_positive_specializations_finite hn U hmiss

/-- The combined reducibility and Galois exceptions in Corollary 1.2
form a finite set of positive integral pairs. -/
theorem arithmetic_exception_pairs_finite :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      (¬Irreducible (H p.1 (p.2 : ℚ)) ∨
        ¬ContainsAlternating (H p.1 (p.2 : ℚ)))} := by
  apply (reducible_pairs_finite.union galois_exception_pairs_finite).subset
  rintro ⟨n, s⟩ ⟨hn, hs, hbad⟩
  exact hbad.elim (fun h => Or.inl ⟨hn, hs, h⟩) (fun h => Or.inr ⟨hn, hs, h⟩)

end Laguerre
