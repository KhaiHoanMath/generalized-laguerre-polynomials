import Laguerre.PrimitiveSubsetCommonSupport
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Data.Set.Card

/-!
# Explicit models of actions on proper subsets

The model supplies a genuine permutation representation on the underlying
letters and an equivariant identification of the given action with its
induced action on subsets. The subset size is between two and half the
number of letters. No primitive-group classification is assumed here.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction Finset
open scoped Classical

universe u v

/-- An actual action on proper subsets, presented by its base-letter
representation and an equivariant bijection. -/
structure SubsetActionModel (G : Type u) (X : Type v)
    [Group G] [MulAction G X] where
  lettersCount : ℕ
  subsetSize : ℕ
  subset_two_le : 2≤subsetSize
  subset_lt_half : 2*subsetSize<lettersCount
  letters : G →* Perm (Fin lettersCount)
  equiv : X ≃ {S : Finset (Fin lettersCount) // S.card=subsetSize}
  action : ∀g:G,∀x:X,
    (equiv (g • x)).val=(equiv x).val.image (letters g)

variable {G : Type u} {X : Type v} [Group G] [MulAction G X] [Fintype X]

/-- A subset model has the expected binomial degree. -/
theorem SubsetActionModel.card_eq (M : SubsetActionModel G X) :
    Fintype.card X=M.lettersCount.choose M.subsetSize := by
  let e : {S : Finset (Fin M.lettersCount) // S.card=M.subsetSize} ≃
      ((univ : Finset (Fin M.lettersCount)).powersetCard M.subsetSize) :=
    { toFun := fun S=>⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,S.property⟩⟩
      invFun := fun S=>⟨S.val,(mem_powersetCard.mp S.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  calc
    Fintype.card X = Fintype.card ((univ : Finset (Fin M.lettersCount)).powersetCard M.subsetSize) :=
      Fintype.card_congr (M.equiv.trans e)
    _ = M.lettersCount.choose M.subsetSize := by
      rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

/-- Restriction of the model's base-letter action to a subgroup. -/
abbrev SubsetActionModel.subgroupAction (M : SubsetActionModel G X) (I : Subgroup G) :
    MulAction I (Fin M.lettersCount) :=
  MulAction.compHom (Fin M.lettersCount) (M.letters.comp I.subtype)

/-- Exact transport of every subgroup common fixed count to the common
invariant subsets of the corresponding base action. -/
theorem SubsetActionModel.fixed_count_eq (M : SubsetActionModel G X)
    (I : Subgroup G) [Fintype I] :
    letI : MulAction I (Fin M.lettersCount) := M.subgroupAction I
    (fixedPoints I X).ncard=
      (commonFixedSubsets I (Fin M.lettersCount) M.subsetSize).card := by
  let : MulAction I (Fin M.lettersCount) := M.subgroupAction I
  let e : (fixedPoints I X) ≃ commonFixedSubsets I (Fin M.lettersCount) M.subsetSize :=
    { toFun := fun x=>⟨(M.equiv x.val).val,mem_filter.mpr ⟨
        mem_powersetCard.mpr ⟨subset_univ _,(M.equiv x.val).property⟩,fun g=>by
          change (M.equiv x.val).val.image (M.letters (g:G))=(M.equiv x.val).val
          rw [←M.action]
          have hx : (g:G) • x.val=x.val := x.property g
          rw [hx]⟩⟩
      invFun := fun S=>⟨M.equiv.symm ⟨S.val,(mem_powersetCard.mp (mem_filter.mp S.property).1).2⟩,
        fun g=>by
          apply M.equiv.injective
          apply Subtype.ext
          change (M.equiv ((g:G) • M.equiv.symm _)).val=(M.equiv (M.equiv.symm _)).val
          rw [M.action,M.equiv.apply_symm_apply]
          exact (mem_filter.mp S.property).2 g⟩
      left_inv := by intro x; apply Subtype.ext; exact M.equiv.symm_apply_apply x.val
      right_inv := by
        intro S
        apply Subtype.ext
        change (M.equiv (M.equiv.symm ⟨S.val,(mem_powersetCard.mp (mem_filter.mp S.property).1).2⟩)).val=S.val
        rw [M.equiv.apply_symm_apply] }
  calc
    (fixedPoints I X).ncard = Fintype.card (fixedPoints I X) := (Set.fintypeCard_eq_ncard _).symm
    _ = Fintype.card (commonFixedSubsets I (Fin M.lettersCount) M.subsetSize) := Fintype.card_congr e
    _ = _ := Fintype.card_coe _

end Laguerre.Primitive
