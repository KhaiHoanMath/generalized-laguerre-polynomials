import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Fixed subsets and the support of a permutation

A double count of the incidences `x ∈ S`, `σ x ∉ S` gives the exact
support-to-subset estimate in the primitive subset-action argument.
No probabilistic formalism or classification theorem is used.
-/

namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All subsets of the specified cardinality moved by a permutation. -/
def movedSubsets (σ : Perm α) (ℓ : ℕ) : Finset (Finset α) :=
  (univ.powersetCard ℓ).filter (fun S => S.image σ ≠ S)

private theorem cardinal_containing_not_containing {x y : α} (hxy : x≠y)
    {ℓ : ℕ} (hℓ : 1≤ℓ) :
    ((univ.powersetCard ℓ).filter (fun S : Finset α => x∈S ∧ y∉S)).card =
      (Fintype.card α-2).choose (ℓ-1) := by
  have he : (univ.powersetCard ℓ).filter (fun S : Finset α => x∈S ∧ y∉S) =
      (((univ : Finset α).erase y).powersetCard ℓ).filter ({x}⊆·) := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,singleton_subset_iff]
    rw [Finset.subset_erase]
    simp only [subset_univ]
    tauto
  rw [he,card_filter_powersetCard_subset ({x}:Finset α) ((univ:Finset α).erase y) ℓ
    (by simpa using hxy) (by simpa using hℓ)]
  simp only [card_erase_of_mem (mem_univ y),card_univ,card_singleton]
  congr 1

/-- Counting the directed boundary incidences gives a sharp purely
finite estimate for the number of moved subsets. -/
theorem support_mul_choose_le_movedSubsets (σ : Perm α) {ℓ : ℕ} (hℓ : 1≤ℓ) :
    σ.support.card*(Fintype.card α-2).choose (ℓ-1) ≤
      ℓ*(movedSubsets σ ℓ).card := by
  let U := (univ : Finset α).powersetCard ℓ
  have hsum : (∑ x∈σ.support, (U.filter (fun S => x∈S ∧ σ x∉S)).card) =
      ∑ S∈U, (σ.support.filter (fun x => x∈S ∧ σ x∉S)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have hleft : (∑ x∈σ.support, (U.filter (fun S => x∈S ∧ σ x∉S)).card) =
      σ.support.card*(Fintype.card α-2).choose (ℓ-1) := by
    rw [sum_congr rfl (fun x hx => cardinal_containing_not_containing
      (Ne.symm (Perm.mem_support.mp hx)) hℓ),sum_const,nsmul_eq_mul]
    simp only [Nat.cast_id]
  have hpoint (S : Finset α) (hS : S∈U) :
      (σ.support.filter (fun x => x∈S ∧ σ x∉S)).card ≤
        if S.image σ≠S then ℓ else 0 := by
    by_cases hm : S.image σ≠S
    · rw [if_pos hm]
      have hsub : σ.support.filter (fun x => x∈S ∧ σ x∉S) ⊆ S :=
        fun x hx => (mem_filter.mp hx).2.1
      exact (card_le_card hsub).trans_eq (mem_powersetCard.mp hS).2
    · rw [if_neg hm]
      have hempty : σ.support.filter (fun x => x∈S ∧ σ x∉S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨_,hx,hσx⟩ := mem_filter.mp hx
        exact hσx ((not_ne_iff.mp hm) ▸ mem_image_of_mem σ hx)
      simp [hempty]
  have hright := sum_le_sum hpoint
  rw [←sum_filter,sum_const,nsmul_eq_mul] at hright
  rw [hleft] at hsum
  calc
    _ = ∑ S∈U, (σ.support.filter (fun x => x∈S ∧ σ x∉S)).card := hsum
    _ ≤ (movedSubsets σ ℓ).card*ℓ := by simpa only [movedSubsets,U,Nat.cast_id] using hright
    _ = _ := Nat.mul_comm _ _

private theorem choose_two_incidence_identity {m ℓ : ℕ} (hm : 2≤m)
    (hℓ : 1≤ℓ) :
    m*(m-1)*(m-2).choose (ℓ-1) = ℓ*(m-ℓ)*m.choose ℓ := by
  have h₁ := Nat.add_one_mul_choose_eq (m-2) (ℓ-1)
  have h₂ := Nat.choose_mul_succ_eq (m-1) ℓ
  rw [show m-2+1=m-1 by omega,show ℓ-1+1=ℓ by omega] at h₁
  rw [show m-1+1=m by omega] at h₂
  nlinarith

/-- A fixed-subset proportion at least `15/16` forces fewer than one
eighth of the letters to move whenever the subset size is below half
the degree. This is the quantitative counting step of the manuscript's
`subset-cycles` lemma. -/
theorem eight_mul_support_lt_card_of_few_movedSubsets (σ : Perm α)
    {ℓ : ℕ} (hℓ : 1≤ℓ) (hhalf : 2*ℓ<Fintype.card α)
    (hfew : 16*(movedSubsets σ ℓ).card ≤ (Fintype.card α).choose ℓ) :
    8*σ.support.card < Fintype.card α := by
  let m := Fintype.card α
  let u := σ.support.card
  let v := (movedSubsets σ ℓ).card
  let C := m.choose ℓ
  let D := (m-2).choose (ℓ-1)
  have hm : 2≤m := by dsimp [m]; omega
  have hℓm : ℓ<m := by dsimp [m]; omega
  have hC : 0<C := Nat.choose_pos hℓm.le
  have hcount : u*D≤ℓ*v := support_mul_choose_le_movedSubsets σ hℓ
  have hid : m*(m-1)*D=ℓ*(m-ℓ)*C := choose_two_incidence_identity hm hℓ
  have hbound : 16*u*(m-ℓ)≤m*(m-1) := by
    have h₁ := Nat.mul_le_mul_left (16*m*(m-1)) hcount
    have h₂ := Nat.mul_le_mul_left (ℓ*m*(m-1)) hfew
    have hid' := congrArg (fun z : ℕ => 16*u*z) hid
    change 16*v≤C at hfew
    have hm1 : 0<m-1 := by omega
    have hℓpos : 0<ℓ := by omega
    have hcancel : (16*u*(m-ℓ))*(ℓ*C) ≤ (m*(m-1))*(ℓ*C) := by
      nlinarith only [h₁,h₂,hid']
    exact Nat.le_of_mul_le_mul_right hcancel (Nat.mul_pos hℓpos hC)
  have hhalf' : 2*ℓ<m := hhalf
  by_contra! h
  change m≤8*u at h
  have hmul := Nat.mul_le_mul_right (2*(m-ℓ)) h
  have hsub := Nat.sub_add_cancel hℓm.le
  have hsub1 := Nat.sub_add_cancel (show 1≤m by omega)
  nlinarith

end Laguerre.Primitive
