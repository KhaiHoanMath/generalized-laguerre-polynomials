import Laguerre.PrimitiveCartesianFixedSet
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Explicit Cartesian models of a finite group action

This interface describes the actual action through an equivariant
identification with tuples. It includes all subgroups of a product-action
wreath product. The coordinate and letter permutations are specified
explicitly, so no classification statement is hidden in the definition.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction Finset
open scoped Classical

universe u v

/-- An explicit Cartesian product-action model, with at least two
coordinates and at least two letters in each coordinate. -/
structure CartesianActionModel (G : Type u) (X : Type v)
    [Group G] [MulAction G X] where
  lettersCount : ℕ
  coordinateCount : ℕ
  letters_two_le : 2≤lettersCount
  coordinates_two_le : 2≤coordinateCount
  equiv : X ≃ (Fin coordinateCount → Fin lettersCount)
  coordinates : G → Perm (Fin coordinateCount)
  letters : G → Fin coordinateCount → Perm (Fin lettersCount)
  action : ∀g:G,∀x:X,∀i,
    equiv (g • x) i=letters g i (equiv x (coordinates g i))

variable {G : Type u} {X : Type v} [Group G] [MulAction G X] [Fintype X]

/-- The degree of a Cartesian model is the corresponding integral power. -/
theorem CartesianActionModel.card_eq (M : CartesianActionModel G X) :
    Fintype.card X=M.lettersCount^M.coordinateCount := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr M.equiv

/-- Exact transport of an arbitrary subgroup's common fixed count to
its coordinate and letter permutations. -/
theorem CartesianActionModel.fixed_count_eq (M : CartesianActionModel G X)
    (I : Subgroup G) :
    (fixedPoints I X).ncard=
      cartesianCommonFixedCount (fun g:I=>M.coordinates g) (fun g:I=>M.letters g) := by
  let e : (fixedPoints I X) ≃
      CartesianCommonFixedTuples (fun g:I=>M.coordinates g) (fun g:I=>M.letters g) :=
    { toFun := fun x=>⟨M.equiv x.val,fun g i=>by
        rw [←M.action]
        have hx : (g:G) • x.val=x.val := x.property g
        rw [hx]⟩
      invFun := fun y=>⟨M.equiv.symm y.val,fun g=>by
        apply M.equiv.injective
        funext i
        change M.equiv ((g:G) • M.equiv.symm y.val) i=M.equiv (M.equiv.symm y.val) i
        rw [M.action,M.equiv.apply_symm_apply]
        exact y.property g i⟩
      left_inv := by intro x; apply Subtype.ext; exact M.equiv.symm_apply_apply x.val
      right_inv := by intro y; apply Subtype.ext; exact M.equiv.apply_symm_apply y.val }
  rw [←Set.fintypeCard_eq_ncard]
  exact Fintype.card_congr e

end Laguerre.Primitive
