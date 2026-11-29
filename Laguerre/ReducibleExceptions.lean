import Laguerre.ExceptionalPairsSearch
import Laguerre.UniformIrreducibility
import Laguerre.Effective

/-!
# Exact reducibility exceptions from a uniform threshold

The fixed-degree factor search is executable. Given a uniform irreducibility
threshold, its finitely many remaining rows enumerate exactly all reducible
positive integral pairs. This module provides the generic
threshold-to-enumeration theorem and the historical Matveev interface.
The unconditional computable cutoff and exact finite set are assembled in
`TheoremOneOne`. Exceptional irreducible Galois images and effective arithmetic
Runge bounds are outside this module.
-/

namespace Laguerre
open Polynomial Finset

/-- The degree-one member is irreducible for every rational parameter. -/
theorem irreducible_H_one (s : ℚ) : Irreducible (H 1 s) := by
  simpa only [H_one, map_neg, sub_neg_eq_add] using
    (Polynomial.irreducible_X_sub_C (-s))

/-- A terminating finite factor search in every degree below a supplied
uniform threshold. The rows of degree zero and one are omitted. -/
def reduciblePairsBelow (N : ℕ) : Finset (ℕ × ℕ) :=
  Effective.exceptionalPairsBelow N (fun n => if 2≤n then reducibleParameterRow n else ∅)

/-- The finite search gives exactly the reducible positive integral
pairs when its supplied degree threshold is valid. -/
theorem mem_reduciblePairsBelow_of_uniform (N : ℕ)
    (hN : ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s : ℚ))) (n s : ℕ) :
    (n,s) ∈ reduciblePairsBelow N ↔ 0<n ∧ 0<s ∧ ¬Irreducible (H n (s : ℚ)) := by
  apply Effective.exceptionalPairsBelow_spec N
    (fun n => if 2≤n then reducibleParameterRow n else ∅)
  · intro n s hbad
    by_contra! hn
    exact hbad.2.2 (hN n s hn hbad.2.1)
  · intro n _ s
    by_cases hn : 2≤n
    · simp only [if_pos hn,mem_reducibleParameterRow hn]
      constructor
      · intro h
        exact ⟨by omega,h⟩
      · exact fun h => h.2
    · simp only [if_neg hn,Finset.notMem_empty,false_iff]
      rintro ⟨hn0,hs,hnot⟩
      have hn1 : n=1 := by omega
      subst n
      exact hnot (irreducible_H_one (s : ℚ))

/-- The reducible positive integral pairs form a finite set, conditional
only on the precise prime-logarithm Matveev estimate. -/
theorem reducible_pairs_finite_of_matveev (hMat : MatveevPrimeEstimate) :
    {p : ℕ × ℕ | 0<p.1 ∧ 0<p.2 ∧ ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite := by
  obtain ⟨N,hN⟩ := uniform_irreducible_of_matveev hMat
  apply (reduciblePairsBelow N).finite_toSet.subset
  intro p hp
  exact (mem_reduciblePairsBelow_of_uniform N hN p.1 p.2).mpr hp

/-- An exact finite list exists under the same hypothesis, while the
underlying row-search program itself has no mathematical oracle. -/
theorem exists_exact_reducible_pairs_of_matveev (hMat : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, (n,s) ∈ reduciblePairsBelow N ↔
      0<n ∧ 0<s ∧ ¬Irreducible (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := uniform_irreducible_of_matveev hMat
  exact ⟨N,mem_reduciblePairsBelow_of_uniform N hN⟩

end Laguerre
