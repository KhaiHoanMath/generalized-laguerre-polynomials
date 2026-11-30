import Laguerre.RungeLaguerreInfinityField

/-!
# The action on actual infinity branches

The Hermite labels are identified with the roots in the canonical generic
splitting field through its constructed Laurent embedding. This transports
the actual Galois action to the labels; reflection becomes their opposite-root
involution, so its cycle type is computed without a permutation hypothesis.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries Classical

abbrev LaurentRoots (n : ℕ) := (genericLaguerrePolynomial ℚ n).rootSet LaurentField
abbrev CanonicalRoots (n : ℕ) := (genericLaguerrePolynomial ℚ n).rootSet (GenericField n)

def nodeToLaurentRoot {n : ℕ} (hn : 0 < n) (z : Nodes n) : LaurentRoots n := by
  refine ⟨laurentRoot hn z, ?_⟩
  change (show LaurentField from laurentRoot hn z) ∈
    (genericLaguerrePolynomial ℚ n).rootSet LaurentField
  rw [Polynomial.mem_rootSet_of_ne
    (show genericLaguerrePolynomial ℚ n ≠ 0 from (monic_H n _).ne_zero)]
  change (genericLaguerrePolynomial ℚ n).eval₂
    (algebraMap Base LaurentField) (laurentRoot hn z) = 0
  erw [← Polynomial.eval_map, genericLaguerrePolynomial, map_H]
  change (H n (baseEmbedding (algebraMap ℚ[X] Base Polynomial.X))).eval
    (laurentRoot hn z) = 0
  rw [baseEmbedding_X]
  exact laurentRoot_isRoot hn z

theorem nodeToLaurentRoot_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (nodeToLaurentRoot hn) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun z w h => laurentRoot_injective hn (congrArg Subtype.val h), ?_⟩
  rw [card_nodes]
  change n = Fintype.card ((genericLaguerrePolynomial ℚ n).rootSet LaurentField)
  erw [Polynomial.card_rootSet_eq_natDegree
    (Effective.generic_irreducible (K := ℚ) hn).separable (generic_splits hn)]
  exact (natDegree_H _ _).symm

def nodesEquivLaurentRoots {n : ℕ} (hn : 0 < n) : Nodes n ≃ LaurentRoots n :=
  Equiv.ofBijective (nodeToLaurentRoot hn) (nodeToLaurentRoot_bijective hn)

def nodesEquivCanonicalRoots {n : ℕ} (hn : 0 < n) : Nodes n ≃ CanonicalRoots n := by
  let : Fact (((genericLaguerrePolynomial ℚ n).map
    (algebraMap Base LaurentField)).Splits) := ⟨generic_splits hn⟩
  exact (nodesEquivLaurentRoots hn).trans
    (Polynomial.Gal.rootsEquivRoots (genericLaguerrePolynomial ℚ n) LaurentField).symm

/-- The root in the actual generic splitting field indexed by its Hermite term. -/
def root {n : ℕ} (hn : 0 < n) (z : Nodes n) : GenericField n :=
  (nodesEquivCanonicalRoots hn z).val

theorem splittingEmbedding_root {n : ℕ} (hn : 0 < n) (z : Nodes n) :
    splittingEmbedding hn (root hn z) = laurentRoot hn z := by
  let : Fact (((genericLaguerrePolynomial ℚ n).map
    (algebraMap Base LaurentField)).Splits) := ⟨generic_splits hn⟩
  exact congrArg Subtype.val
    ((Polynomial.Gal.rootsEquivRoots (genericLaguerrePolynomial ℚ n) LaurentField).apply_symm_apply
      (nodesEquivLaurentRoots hn z))

theorem root_injective {n : ℕ} (hn : 0 < n) : Function.Injective (root hn) :=
  Subtype.val_injective.comp (nodesEquivCanonicalRoots hn).injective

/-- The actual generic Galois action, expressed using the infinity labels. -/
def rootAction {n : ℕ} (hn : 0 < n) : Gal(GenericField n / Base) →* Equiv.Perm (Nodes n) :=
  (nodesEquivCanonicalRoots hn).symm.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (Gal(GenericField n / Base)) (CanonicalRoots n))

theorem root_rootAction {n : ℕ} (hn : 0 < n) (g : Gal(GenericField n / Base))
    (z : Nodes n) : root hn (rootAction hn g z) = g (root hn z) := by
  change ((nodesEquivCanonicalRoots hn)
    ((nodesEquivCanonicalRoots hn).symm (g • nodesEquivCanonicalRoots hn z))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem rootAction_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (rootAction hn) := by
  intro g h he
  apply Polynomial.Gal.ext
  intro x hx
  let z := (nodesEquivCanonicalRoots hn).symm ⟨x, hx⟩
  have hz : root hn z = x := congrArg Subtype.val
    ((nodesEquivCanonicalRoots hn).apply_symm_apply ⟨x, hx⟩)
  have hh := congrArg (fun p : Equiv.Perm (Nodes n) => root hn (p z)) he
  simp only [root_rootAction, hz] at hh
  exact hh

theorem rootAction_infinityAutomorphism {n : ℕ} (hn : 0 < n) :
    rootAction hn (infinityAutomorphism hn) = opposite n := by
  apply Equiv.ext
  intro z
  apply root_injective hn
  apply (splittingEmbedding hn).injective
  change splittingEmbedding hn (root hn (rootAction hn (infinityAutomorphism hn) z)) =
    splittingEmbedding hn (root hn (opposite n z))
  rw [root_rootAction, splittingEmbedding_infinityAutomorphism,
    splittingEmbedding_root, splittingEmbedding_root, reflection_laurentRoot]

theorem infinityAutomorphism_cycleType {n : ℕ} (hn : 0 < n) :
    (rootAction hn (infinityAutomorphism hn)).cycleType =
      Multiset.replicate (n / 2) 2 := by
  rw [rootAction_infinityAutomorphism, opposite_cycleType]

theorem infinityAutomorphism_fixed_card {n : ℕ} (hn : 0 < n) :
    Fintype.card (Function.fixedPoints (rootAction hn (infinityAutomorphism hn))) = n % 2 := by
  rw [rootAction_infinityAutomorphism, opposite_fixed_card]

end Laguerre.RungeInfinity
