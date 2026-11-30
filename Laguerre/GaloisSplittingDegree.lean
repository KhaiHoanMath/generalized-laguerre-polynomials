import Laguerre.GaloisTransport
import Laguerre.EnergyProjectors
import Mathlib.FieldTheory.Galois.Basic

/-!
# Detecting alternating containment by the splitting-field degree

For a separable polynomial of degree at least two, its faithful permutation
Galois group contains the alternating group exactly when twice the degree
of the splitting field is at least the factorial of the polynomial degree.
This is an exact numerical criterion, including reducible polynomials.

The criterion is a bridge for certified Galois computations. The abstract
`Module.finrank` in this file is not itself an executable algorithm.
-/

noncomputable section
namespace Laguerre
open Polynomial
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A permutation subgroup contains the alternating group precisely when
its order is at least half the order of the symmetric group. -/
theorem alternating_le_iff_factorial_le_two_mul_card
    {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (G : Subgroup (Equiv.Perm X)) :
    alternatingGroup X ≤ G ↔ (Fintype.card X).factorial ≤ 2 * Nat.card G := by
  have hindex : G.index * Nat.card G = (Fintype.card X).factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using G.index_mul_card
  constructor
  · intro h
    have hcard : Nat.card (alternatingGroup X) ≤ Nat.card G :=
      Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
    have halt := two_mul_nat_card_alternatingGroup (α := X)
    have h := Nat.mul_le_mul_left 2 hcard
    rw [halt, Nat.card_eq_fintype_card, Fintype.card_perm] at h
    exact h
  · intro h
    apply Equiv.Perm.alternatingGroup_le_of_index_le_two
    have hpos : 0 < Nat.card G := Nat.card_pos
    nlinarith

/-- The actual root action can be tested from the exact degree of its
canonical splitting field. No irreducibility assumption is needed. -/
theorem containsAlternating_iff_factorial_le_two_mul_splittingDegree
    {p : ℚ[X]} (hsep : p.Separable) (hdeg : 2 ≤ p.natDegree) :
    ContainsAlternating p ↔
      p.natDegree.factorial ≤ 2 * Module.finrank ℚ p.SplittingField := by
  have hroots : Fintype.card (p.rootSet ℂ) = p.natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have : Nontrivial (p.rootSet ℂ) :=
    ⟨Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (p.rootSet ℂ) by omega)⟩
  have : IsGalois ℚ p.SplittingField :=
    @IsGalois.of_separable_splitting_field _ _ _ _ _ p
      (IsSplittingField.splittingField p) hsep
  have hcard : Nat.card (Gal.galActionHom p ℂ).range =
      Module.finrank ℚ p.SplittingField := by
    rw [← Nat.card_congr (MonoidHom.ofInjective
      (Gal.galActionHom_injective p ℂ)).toEquiv]
    exact IsGalois.card_aut_eq_finrank ℚ p.SplittingField
  change alternatingGroup (p.rootSet ℂ) ≤ (Gal.galActionHom p ℂ).range ↔ _
  rw [alternating_le_iff_factorial_le_two_mul_card, hroots, hcard]

/-- The same test in any certified splitting-field presentation. -/
theorem containsAlternating_iff_factorial_le_two_mul_finrank
    {p : ℚ[X]} (hsep : p.Separable) (hdeg : 2 ≤ p.natDegree)
    (K : Type*) [Field K] [Algebra ℚ K] [p.IsSplittingField ℚ K] :
    ContainsAlternating p ↔ p.natDegree.factorial ≤ 2 * Module.finrank ℚ K := by
  rw [containsAlternating_iff_factorial_le_two_mul_splittingDegree hsep hdeg,
    ← (IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq]

/-- Positive integral Laguerre parameters satisfy the separability
hypothesis of the splitting-degree criterion. -/
theorem containsAlternating_H_iff_factorial_le_two_mul_splittingDegree
    {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) :
    ContainsAlternating (H n (s : ℚ)) ↔
      n.factorial ≤ 2 * Module.finrank ℚ (H n (s : ℚ)).SplittingField := by
  simpa only [natDegree_H] using
    containsAlternating_iff_factorial_le_two_mul_splittingDegree
      (Adelic.laguerre_separable n hs) (by simpa only [natDegree_H] using hn)

end Laguerre
