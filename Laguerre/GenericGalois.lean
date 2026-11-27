import Laguerre.GenericInertiaPackets
import Laguerre.PrimitiveTwoPackets

/-!
# The generic Laguerre Galois group is symmetric

Over any field of characteristic zero, the actual inertia packets at
`S = -1` and `S = -(n - 2)` have widths `n - 1` and `2`. The first
gives double transitivity and the second supplies a transposition.
Generic irreducibility and these two proved packet statements therefore
identify the full permutation image, without a cyclic-inertia input.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction
open scoped Classical

variable (F : Type*) [Field F] [CharZero F]
variable (L : Type*) [Field L] [Algebra (RatFunc F) L]
  [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L]

/-- The width `n-1` packet already gives double transitivity. -/
theorem generic_galois_two_pretransitive {n : ℕ} (hn : 2 ≤ n)
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits) :
    IsMultiplyPretransitive Gal(L / RatFunc F)
      ((genericLaguerrePolynomial F n).rootSet L) 2 := by
  let : IsPretransitive Gal(L / RatFunc F)
      ((genericLaguerrePolynomial F n).rootSet L) :=
    generic_galois_pretransitive F L (by omega) hsplit
  have hsep : (genericLaguerrePolynomial F n).Separable :=
    (Effective.generic_irreducible (K := F) (by omega : 0 < n)).separable
  have hcard : Fintype.card ((genericLaguerrePolynomial F n).rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact natDegree_H _ _
  obtain ⟨I, C, hc, hf, ht⟩ :=
    exists_generic_inertia_packet F L (j := 1) (by omega) hsplit
  exact Primitive.two_pretransitive_of_cocard_one_packet I C (by omega) hf ht

/-- The automorphisms of any finite Galois splitting extension of the
generic Laguerre polynomial induce every permutation of its roots. -/
theorem generic_galois_image_eq_top {n : ℕ} (hn : 2 ≤ n)
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits) :
    (MulAction.toPermHom Gal(L / RatFunc F)
      ((genericLaguerrePolynomial F n).rootSet L)).range = ⊤ := by
  let : IsPretransitive Gal(L / RatFunc F)
      ((genericLaguerrePolynomial F n).rootSet L) :=
    generic_galois_pretransitive F L (by omega) hsplit
  have hcard : Fintype.card ((genericLaguerrePolynomial F n).rootSet L) = n := by
    have hsep : (genericLaguerrePolynomial F n).Separable :=
      (Effective.generic_irreducible (K := F) (by omega : 0 < n)).separable
    rw [Polynomial.card_rootSet_eq_natDegree
      hsep hsplit]
    exact natDegree_H _ _
  obtain ⟨I₁, C₁, hc₁, hf₁, ht₁⟩ :=
    exists_generic_inertia_packet F L (j := 1) (by omega) hsplit
  obtain ⟨I₂, C₂, hc₂, hf₂, ht₂⟩ :=
    exists_generic_inertia_packet F L (j := n - 2) (by omega) hsplit
  exact Primitive.range_eq_top_of_two_packets I₁ I₂ C₁ C₂
    (by omega) (by omega) hf₁ ht₁ hf₂ ht₂

/-- The same unconditional result for the canonical polynomial Galois
action on the roots in any finite Galois splitting extension. -/
theorem generic_polynomial_galois_image_eq_top {n : ℕ} (hn : 2 ≤ n)
    [Fact (((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)] :
    (Polynomial.Gal.galActionHom (genericLaguerrePolynomial F n) L).range = ⊤ := by
  have hfull := generic_galois_image_eq_top F L hn
    (Fact.out : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)
  apply top_unique
  intro σ hσ
  obtain ⟨g, hg⟩ := hfull.symm ▸ hσ
  refine ⟨Polynomial.Gal.restrict (genericLaguerrePolynomial F n) L g, ?_⟩
  rw [← hg]
  ext x
  exact Polynomial.Gal.galActionHom_restrict (genericLaguerrePolynomial F n) L g x

local instance generic_splitting_fact (n : ℕ) :
    Fact (((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) (genericLaguerrePolynomial F n).SplittingField)).Splits) :=
  ⟨Polynomial.SplittingField.splits _⟩

/-- A formulation with no splitting-extension data: the canonical
splitting field of the generic polynomial has the full symmetric image. -/
theorem generic_splittingField_galois_image_eq_top {n : ℕ} (hn : 2 ≤ n) :
    (Polynomial.Gal.galActionHom (genericLaguerrePolynomial F n)
      (genericLaguerrePolynomial F n).SplittingField).range = ⊤ := by
  let L := (genericLaguerrePolynomial F n).SplittingField
  have hsep : (genericLaguerrePolynomial F n).Separable :=
    (Effective.generic_irreducible (K := F) (by omega : 0 < n)).separable
  let : IsGalois (RatFunc F) L := IsGalois.of_separable_splitting_field hsep
  exact generic_polynomial_galois_image_eq_top F L hn

end Laguerre
