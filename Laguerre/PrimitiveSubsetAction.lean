import Laguerre.PrimitiveSubsetCounting
import Mathlib.Algebra.Group.Hom.Basic

/-!
# The permutation representation on fixed-size subsets

The induced representation is given explicitly by finite-set images.
Its kernel is trivial for every nonzero proper subset size, by the
already proved support-to-subset incidence count.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv Finset
open scoped Classical

/-- Relabeling the letters permutes the subsets of a fixed cardinality. -/
def subsetPermutation {m : ℕ} (ℓ : ℕ) (σ : Perm (Fin m)) :
    Perm {S : Finset (Fin m) // S.card=ℓ} where
  toFun S := ⟨S.val.image σ,(card_image_of_injective _ σ.injective).trans S.property⟩
  invFun S := ⟨S.val.image σ.symm,(card_image_of_injective _ σ.symm.injective).trans S.property⟩
  left_inv S := by
    apply Subtype.ext
    simp only [image_image,Function.comp_def,Equiv.symm_apply_apply,image_id']
  right_inv S := by
    apply Subtype.ext
    simp only [image_image,Function.comp_def,Equiv.apply_symm_apply,image_id']

/-- The induced action on subsets is a genuine group homomorphism. -/
def subsetPermutationHom (m ℓ : ℕ) :
    Perm (Fin m) →* Perm {S : Finset (Fin m) // S.card=ℓ} where
  toFun := subsetPermutation ℓ
  map_one' := by
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp [subsetPermutation]
  map_mul' σ τ := by
    apply Equiv.ext
    intro S
    apply Subtype.ext
    change S.val.image (σ*τ)=(S.val.image τ).image σ
    rw [image_image]
    rfl

/-- The defining finite-set image formula for the induced homomorphism. -/
@[simp] theorem subsetPermutationHom_apply_val (m ℓ : ℕ) (σ : Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card=ℓ}) :
    ((subsetPermutationHom m ℓ σ) S).val=S.val.image σ := rfl

/-- Every nonzero proper subset action of a symmetric group is faithful. -/
theorem subsetPermutationHom_injective {m ℓ : ℕ} (hℓ : 1≤ℓ) (hproper : ℓ<m) :
    Function.Injective (subsetPermutationHom m ℓ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro σ hσ
  have hfix (S : Finset (Fin m)) (hS : S.card=ℓ) : S.image σ=S := by
    have h := congrArg (fun π : Perm {S : Finset (Fin m) // S.card=ℓ} =>
      (π ⟨S,hS⟩).val) hσ
    exact h
  have hempty : movedSubsets σ ℓ=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    exact (mem_filter.mp hS).2 (hfix S (mem_powersetCard.mp (mem_filter.mp hS).1).2)
  have hcount := support_mul_choose_le_movedSubsets σ hℓ
  rw [hempty,card_empty,mul_zero,Fintype.card_fin] at hcount
  have hpos : 0<(m-2).choose (ℓ-1) := Nat.choose_pos (by omega)
  apply Perm.card_support_eq_zero.mp
  nlinarith

end Laguerre.Primitive
