import Laguerre.PrimitiveSubsetCounting
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Common fixed subsets and the union of the base supports

If almost all subsets are fixed by every element of a finite group, then
only a small proportion of the underlying letters lie in nontrivial orbits.
The passage from individual support to their union uses an elementary
stabilizer-coset double count, not a cyclic-generator assumption.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Equiv MulAction
open scoped Classical

variable (G : Type*) (α : Type*) [Group G] [Fintype G] [Fintype α]
  [DecidableEq α] [MulAction G α]

/-- Letters moved by at least one element of the group. -/
def commonMovedLetters : Finset α := univ.filter (fun x => ∃ g : G, g • x ≠ x)

/-- Subsets of a given size fixed by every element of the group. -/
def commonFixedSubsets (ℓ : ℕ) : Finset (Finset α) :=
  (univ.powersetCard ℓ).filter (fun S => ∀ g : G, S.image (toPerm g) = S)

variable {G α}

/-- Every nontrivial orbit contributes at least half of its letters to
average support. The weighted form avoids any rounding in applications. -/
theorem mul_commonMovedLetters_card_le_twice {C D : ℕ}
    (h : ∀ g : G, C * (toPerm g : Perm α).support.card ≤ D) :
    C * (commonMovedLetters G α).card ≤ 2*D := by
  let V (x : α) := (univ : Finset G).filter (fun g => g • x ≠ x)
  have hpoint (x : α) :
      (if x ∈ commonMovedLetters G α then Fintype.card G else 0) ≤ 2*(V x).card := by
    by_cases hx : x ∈ commonMovedLetters G α
    · rw [if_pos hx]
      obtain ⟨a,ha⟩ := (mem_filter.mp hx).2
      let F := (univ : Finset G).filter (fun g => g • x = x)
      have him : F.image (fun g => a*g) ⊆ V x := by
        intro g hg
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
        have hb' := (mem_filter.mp hb).2
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        simpa only [mul_smul,hb'] using ha
      have hcard : F.card ≤ (V x).card := by
        rw [←card_image_of_injective F (fun _ _ h => mul_left_cancel h)]
        exact card_le_card him
      have hsplit : F.card+(V x).card=Fintype.card G := by
        simpa only [F,V,card_univ] using
          card_filter_add_card_filter_not (s := (univ : Finset G)) (fun g : G => g • x = x)
      omega
    · simp only [if_neg hx]
      omega
  have hsum : (∑ x : α, (V x).card) =
      ∑ g : G, (toPerm g : Perm α).support.card := by
    simp only [V,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro g hg
    change (∑ x : α, if g • x ≠ x then 1 else 0) = _
    simp only [Perm.support,sum_filter,toPerm_apply]
  have hlow := sum_le_sum (fun x (_ : x ∈ (univ : Finset α)) => hpoint x)
  have hlow' : Fintype.card G*(commonMovedLetters G α).card ≤
      2 * ∑ g : G, (toPerm g : Perm α).support.card := by
    simpa only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
      filter_mem_eq_inter,univ_inter,←mul_sum,hsum,Nat.mul_comm] using hlow
  have hu := sum_le_sum (fun g (_ : g ∈ (univ : Finset G)) => h g)
  have hu' : C*(∑ g : G, (toPerm g : Perm α).support.card) ≤ Fintype.card G*D := by
    simpa only [←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] using hu
  have hG : 0<Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hc : (C*(commonMovedLetters G α).card)*Fintype.card G ≤ (2*D)*Fintype.card G := by
    have hm := Nat.mul_le_mul_left C hlow'
    nlinarith only [hm,hu']
  exact Nat.le_of_mul_le_mul_right hc hG

private theorem choose_incidence_identity {m ℓ : ℕ} (hm : 2≤m) (hℓ : 1≤ℓ) :
    m*(m-1)*(m-2).choose (ℓ-1) = ℓ*(m-ℓ)*m.choose ℓ := by
  have h₁ := Nat.add_one_mul_choose_eq (m-2) (ℓ-1)
  have h₂ := Nat.choose_mul_succ_eq (m-1) ℓ
  rw [show m-2+1=m-1 by omega,show ℓ-1+1=ℓ by omega] at h₁
  rw [show m-1+1=m by omega] at h₂
  nlinarith

/-- A quantitative form of the directed subset-boundary count. -/
theorem mul_support_le_twice_card_of_few_movedSubsets (σ : Perm α)
    {ℓ q : ℕ} (hℓ : 1≤ℓ) (hhalf : 2*ℓ≤Fintype.card α)
    (hfew : q*(movedSubsets σ ℓ).card ≤ (Fintype.card α).choose ℓ) :
    q*σ.support.card ≤ 2*Fintype.card α := by
  let m := Fintype.card α
  let u := σ.support.card
  let v := (movedSubsets σ ℓ).card
  let C := m.choose ℓ
  let D := (m-2).choose (ℓ-1)
  have hm : 2≤m := by dsimp [m]; omega
  have hℓm : ℓ<m := by dsimp [m]; omega
  have hC : 0<C := Nat.choose_pos hℓm.le
  have hcount : u*D≤ℓ*v := support_mul_choose_le_movedSubsets σ hℓ
  have hid : m*(m-1)*D=ℓ*(m-ℓ)*C := choose_incidence_identity hm hℓ
  have hbound : q*u*(m-ℓ)≤m*(m-1) := by
    have h₁ := Nat.mul_le_mul_left (q*m*(m-1)) hcount
    have h₂ := Nat.mul_le_mul_left (ℓ*m*(m-1)) hfew
    have hid' := congrArg (fun z : ℕ => q*u*z) hid
    change q*v≤C at hfew
    have hcancel : (q*u*(m-ℓ))*(ℓ*C) ≤ (m*(m-1))*(ℓ*C) := by
      nlinarith only [h₁,h₂,hid']
    exact Nat.le_of_mul_le_mul_right hcancel (Nat.mul_pos hℓ hC)
  have hsub := Nat.sub_add_cancel hℓm.le
  have hhalf' : 2*ℓ≤m := hhalf
  have hscaled := Nat.mul_le_mul_left (q*u) hhalf'
  have hsubscaled := congrArg (fun z : ℕ => q*u*z) hsub
  have hh : (q*u)*m ≤ (2*m)*m := by
    have hm1 : m-1≤m := Nat.sub_le _ _
    have hprod := Nat.mul_le_mul_left m hm1
    nlinarith only [hbound,hsubscaled,hscaled,hprod]
  exact Nat.le_of_mul_le_mul_right hh (by omega)

/-- Near-total common fixed-subset count bounds the union of all moved
base letters, uniformly over the subgroup. -/
theorem commonMovedLetters_bound_of_commonFixedSubsets
    {ℓ q : ℕ} (hℓ : 1≤ℓ) (hhalf : 2*ℓ≤Fintype.card α) (hq : 1≤q)
    (hfixed : (q-1)*(Fintype.card α).choose ℓ ≤ q*(commonFixedSubsets G α ℓ).card) :
    q*(commonMovedLetters G α).card ≤ 4*Fintype.card α := by
  apply (mul_commonMovedLetters_card_le_twice (G:=G) (α:=α) (C:=q) (D:=2*Fintype.card α) ?_).trans_eq
  · omega
  intro g
  apply mul_support_le_twice_card_of_few_movedSubsets (toPerm g) hℓ hhalf
  have hd : Disjoint (movedSubsets (toPerm g) ℓ) (commonFixedSubsets G α ℓ) := by
    apply disjoint_left.mpr
    intro S hS hF
    exact (mem_filter.mp hS).2 ((mem_filter.mp hF).2 g)
  have hsub : movedSubsets (toPerm g) ℓ ∪ commonFixedSubsets G α ℓ ⊆ univ.powersetCard ℓ := by
    intro S hS
    rcases mem_union.mp hS with hS|hS
    · exact (mem_filter.mp hS).1
    · exact (mem_filter.mp hS).1
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd,card_powersetCard,card_univ] at hc
  have hh := Nat.mul_le_mul_left q hc
  have hq' : q-1+1=q := Nat.sub_add_cancel hq
  nlinarith only [hh,hfixed,hq']

end Laguerre.Primitive
