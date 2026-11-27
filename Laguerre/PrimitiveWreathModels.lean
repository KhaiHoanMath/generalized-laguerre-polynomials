import Laguerre.PrimitiveSubsetAction
import Laguerre.PrimitiveSubsetModel
import Laguerre.PrimitiveCartesianModel
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The subset-wreath alternative in the fixed-point classification

This module gives explicit coordinate data for the exceptional action in
Burness--Guralnick, Corollary 2: a product of actions on equally sized
subsets, containing the alternating group independently in each factor.
The coordinate homomorphism and the base cocycle law are the usual wreath
product multiplication laws. The action is identified with the original
finite permutation domain by an actual equivariant bijection.

The three possibilities used by the arithmetic reduction are proved here:
at least two coordinates give a Cartesian model; one coordinate and
subset size at least two give a proper subset model; one coordinate and
singleton subsets give alternating containment on the original domain.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction Finset
open scoped Classical

universe u v

/-- Explicit subset-wreath action data, including containment of the
alternating base group in every coordinate. -/
structure SubsetWreathActionModel (G : Type u) (X : Type v)
    [Group G] [MulAction G X] where
  lettersCount : ℕ
  coordinateCount : ℕ
  subsetSize : ℕ
  coordinates_positive : 1≤coordinateCount
  subset_positive : 1≤subsetSize
  subset_lt_half : 2*subsetSize<lettersCount
  coordinates : G →* Perm (Fin coordinateCount)
  letters : G → Fin coordinateCount → Perm (Fin lettersCount)
  letters_one : ∀ i, letters 1 i=1
  letters_mul : ∀ g h i,
    letters (g*h) i=letters g i*letters h ((coordinates g).symm i)
  equiv : X ≃ (Fin coordinateCount → {S : Finset (Fin lettersCount) // S.card=subsetSize})
  action : ∀g:G,∀x:X,∀i,
    (equiv (g • x) i).val=
      (equiv x ((coordinates g).symm i)).val.image (letters g i)
  base_alternating : ∀τ : Fin coordinateCount → Perm (Fin lettersCount),
    (∀i,τ i∈alternatingGroup (Fin lettersCount)) → ∃g:G,∀x:X,∀i,
      (equiv (g • x) i).val=(equiv x i).val.image (τ i)

variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

private theorem card_sized_subsets (m ℓ : ℕ) :
    Fintype.card {S : Finset (Fin m) // S.card=ℓ}=m.choose ℓ := by
  let e : {S : Finset (Fin m) // S.card=ℓ} ≃ ((univ : Finset (Fin m)).powersetCard ℓ) :=
    { toFun := fun S=>⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,S.property⟩⟩
      invFun := fun S=>⟨S.val,(mem_powersetCard.mp S.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  simpa only [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin] using
    Fintype.card_congr e

namespace SubsetWreathActionModel

variable (M : SubsetWreathActionModel G X)

/-- A product with at least two coordinates is an actual Cartesian model,
with each subset treated as one letter of its coordinate alphabet. -/
def toCartesian (hk : 2≤M.coordinateCount) : CartesianActionModel G X := by
  let Γ := {S : Finset (Fin M.lettersCount) // S.card=M.subsetSize}
  let b := Fintype.card Γ
  let e : Γ ≃ Fin b := Fintype.equivFin Γ
  have hb : 2≤b := by
    change 2≤Fintype.card {S : Finset (Fin M.lettersCount) // S.card=M.subsetSize}
    rw [card_sized_subsets]
    have h := Nat.choose_le_choose M.subsetSize
      (by have := M.subset_lt_half; omega : M.subsetSize+1≤M.lettersCount)
    rw [Nat.choose_succ_self_right] at h
    exact (by have := M.subset_positive; omega : 2≤M.subsetSize+1).trans h
  exact {
    lettersCount := b
    coordinateCount := M.coordinateCount
    letters_two_le := hb
    coordinates_two_le := hk
    equiv := M.equiv.trans (Equiv.piCongrRight (fun _=>e))
    coordinates := fun g=>(M.coordinates g).symm
    letters := fun g i=>e.permCongr (subsetPermutationHom M.lettersCount M.subsetSize (M.letters g i))
    action := fun g x i=>by
      change e (M.equiv (g • x) i)=
        e ((subsetPermutationHom M.lettersCount M.subsetSize (M.letters g i))
          (e.symm (e (M.equiv x ((M.coordinates g).symm i)))))
      rw [e.symm_apply_apply]
      apply congrArg e
      apply Subtype.ext
      simpa only [subsetPermutationHom_apply_val] using M.action g x i }

/-- The distinguished coordinate, available because the product is nonempty. -/
def firstCoordinate : Fin M.coordinateCount := ⟨0,M.coordinates_positive⟩

private theorem coordinate_eq_first (hk : M.coordinateCount=1) (i : Fin M.coordinateCount) :
    i=M.firstCoordinate := by
  apply Fin.ext
  have := i.isLt
  change i.val=0
  omega

/-- When there is one coordinate, evaluation gives the actual subset domain. -/
def singleCoordinateEquiv (hk : M.coordinateCount=1) :
    X ≃ {S : Finset (Fin M.lettersCount) // S.card=M.subsetSize} where
  toFun x := M.equiv x M.firstCoordinate
  invFun S := M.equiv.symm (fun _=>S)
  left_inv x := by
    apply M.equiv.injective
    rw [M.equiv.apply_symm_apply]
    funext i
    dsimp
    rw [M.coordinate_eq_first hk i]
  right_inv S := by
    change M.equiv (M.equiv.symm (fun _=>S)) M.firstCoordinate=S
    rw [M.equiv.apply_symm_apply]

/-- The wreath cocycle becomes a genuine base-letter representation when
there is only one coordinate. -/
def singleBaseHom (hk : M.coordinateCount=1) : G →* Perm (Fin M.lettersCount) where
  toFun g := M.letters g M.firstCoordinate
  map_one' := M.letters_one M.firstCoordinate
  map_mul' g h := by
    rw [M.letters_mul,M.coordinate_eq_first hk ((M.coordinates g).symm M.firstCoordinate)]

/-- The one-coordinate proper-subset case is an actual subset model. -/
def toSubset (hk : M.coordinateCount=1) (hℓ : 2≤M.subsetSize) : SubsetActionModel G X where
  lettersCount := M.lettersCount
  subsetSize := M.subsetSize
  subset_two_le := hℓ
  subset_lt_half := M.subset_lt_half
  letters := M.singleBaseHom hk
  equiv := M.singleCoordinateEquiv hk
  action g x := by
    have h := M.action g x M.firstCoordinate
    rw [M.coordinate_eq_first hk ((M.coordinates g).symm M.firstCoordinate)] at h
    exact h

private def singletonEquiv (m ℓ : ℕ) (hℓ : ℓ=1) :
    Fin m ≃ {S : Finset (Fin m) // S.card=ℓ} :=
  Equiv.ofBijective (fun x=>⟨{x},by simp [hℓ]⟩) ⟨
    fun x y h=>by simpa only [singleton_inj] using congrArg Subtype.val h,
    fun S=>by
      obtain ⟨x,hx⟩ := card_eq_one.mp (S.property.trans hℓ)
      exact ⟨x,Subtype.ext hx.symm⟩⟩

private theorem singletonEquiv_symm_val (m ℓ : ℕ) (hℓ : ℓ=1)
    (S : {S : Finset (Fin m) // S.card=ℓ}) :
    {(singletonEquiv m ℓ hℓ).symm S}=S.val :=
  congrArg Subtype.val ((singletonEquiv m ℓ hℓ).apply_symm_apply S)

/-- In the one-coordinate singleton case the alternating base group is
transported to the alternating group on the original domain. -/
theorem alternating_le_of_singletons [Fintype X] [DecidableEq X]
    (hk : M.coordinateCount=1) (hℓ : M.subsetSize=1) :
    alternatingGroup X≤(toPermHom G X).range := by
  let f : X ≃ Fin M.lettersCount :=
    (M.singleCoordinateEquiv hk).trans (singletonEquiv M.lettersCount M.subsetSize hℓ).symm
  have hval (x : X) : (M.equiv x M.firstCoordinate).val={f x} :=
    (singletonEquiv_symm_val _ _ hℓ ((M.singleCoordinateEquiv hk) x)).symm
  intro σ hσ
  let τ := f.permCongr σ
  have hτ : τ∈alternatingGroup (Fin M.lettersCount) := by
    simpa only [τ,Perm.mem_alternatingGroup,Perm.sign_permCongr] using hσ
  obtain ⟨g,hg⟩ := M.base_alternating (fun _=>τ) (fun _=>hτ)
  refine ⟨g,Equiv.ext (fun x=>?_ )⟩
  apply f.injective
  have hx := hg x M.firstCoordinate
  rw [hval,hval,image_singleton] at hx
  have hx' : f (g • x)=τ (f x) := singleton_inj.mp hx
  simpa only [τ,Equiv.permCongr_apply,Equiv.symm_apply_apply,
    toPermHom_apply,toPerm_apply] using hx'

include M in
/-- The literal subset-wreath exception has exactly the three alternatives
used in the arithmetic classification interface. -/
theorem alternatives [Fintype X] [DecidableEq X] :
    alternatingGroup X≤(toPermHom G X).range ∨
      Nonempty (SubsetActionModel G X) ∨ Nonempty (CartesianActionModel G X) := by
  by_cases hk : 2≤M.coordinateCount
  · exact Or.inr (Or.inr ⟨M.toCartesian hk⟩)
  have hk1 : M.coordinateCount=1 := by have := M.coordinates_positive; omega
  by_cases hℓ : 2≤M.subsetSize
  · exact Or.inr (Or.inl ⟨M.toSubset hk1 hℓ⟩)
  have hℓ1 : M.subsetSize=1 := by have := M.subset_positive; omega
  exact Or.inl (M.alternating_le_of_singletons hk1 hℓ1)

end SubsetWreathActionModel
end Laguerre.Primitive
