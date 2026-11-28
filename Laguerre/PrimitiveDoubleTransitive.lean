import Laguerre.PrimitiveConjugateCounting
import Laguerre.PrimitiveCommutatorIntersection
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A linear support bound for doubly transitive groups

This is the elementary commutator-counting proof of Bochert's bound,
as presented in Bernd Schomburg, *Bochert's results on the minimal degree
of multiply transitive permutation groups* (2022), Theorem 3.1,
arXiv:2209.12049. We retain the convenient weaker conclusion `n ≤ 6m`.
The proof uses no finite-simple-group classification.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Equiv MulAction
open scoped Classical commutatorElement BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem conjugate_moves_distinguished (P : Subgroup (Perm X))
    (u : Perm X) {a : X} (ha : u a≠a) (k : stabilizer P a) :
    stabilizerConjugate P a u k a≠a := by
  have hk : (k.val : Perm X) a=a := mem_stabilizer_iff.mp k.property
  have hki : ((k.val : Perm X)⁻¹) a=a := by
    apply (k.val : Perm X).injective
    simpa using hk.symm
  simpa only [stabilizerConjugate,ne_eq,conjugate_fixed_iff,hki] using ha

omit [Fintype X] [DecidableEq X] in
private theorem conjugate_mem (P : Subgroup (Perm X))
    {u : Perm X} (hu : u∈P) (a : X) (k : stabilizer P a) :
    stabilizerConjugate P a u k∈P :=
  P.mul_mem (P.mul_mem k.val.property hu) (P.inv_mem k.val.property)

/-- The integral form of the conjugate-intersection estimate. -/
theorem minimal_support_double_transitive_inequality
    (P : Subgroup (Perm X)) (h2 : IsMultiplyPretransitive P X 2)
    (u : Perm X) (hu : u∈P) (hne : u≠1)
    (hmin : ∀ v : Perm X, v∈P → v≠1 → u.support.card≤v.support.card) :
    u.support.card*(Fintype.card X-u.support.card) ≤
      3*((Fintype.card X-u.support.card)+(u.support.card-2)*(u.support.card-1)) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0<2) (Perm.two_le_card_support_of_ne_one hne))
  have ha' : u a≠a := Perm.mem_support.mp ha
  have hβ : u a∈u.support := Perm.apply_mem_support.mpr ha
  let Λ := (u.support.erase a).erase (u a)
  let F := (univ : Finset (stabilizer P a)).filter
    (fun k=>stabilizerConjugate P a u k (u a)=u a)
  let A (x : X) := (univ : Finset (stabilizer P a)).filter
    (fun k=>stabilizerConjugate P a u k x≠x)
  have hΛ : Λ.card=u.support.card-2 := by
    have hb : u a∈u.support.erase a := mem_erase.mpr ⟨ha',hβ⟩
    dsimp [Λ]
    rw [card_erase_of_mem hb,card_erase_of_mem ha]
    omega
  have hpoint (k : stabilizer P a) (hk : k∈F) :
      u.support.card≤3*(1+(Λ.filter (fun x=>stabilizerConjugate P a u k x≠x)).card) := by
    let v := stabilizerConjugate P a u k
    have hv : v∈P := conjugate_mem P hu a k
    have hva : v a≠a := conjugate_moves_distinguished P u ha' k
    have hvb : v (u a)=u a := (mem_filter.mp hk).2
    have hc : ⁅u,v⁆≠1 := by
      intro h
      have hcomm := (commutatorElement_eq_one_iff_commute.mp h).eq
      have he := congrArg (fun w : Perm X=>w a) hcomm
      change u (v a)=v (u a) at he
      rw [hvb] at he
      exact hva (u.injective he)
    have hcP : ⁅u,v⁆∈P := by
      rw [commutatorElement_def]
      exact P.mul_mem (P.mul_mem (P.mul_mem hu hv) (P.inv_mem hu)) (P.inv_mem hv)
    have hinter : ((u.support∩v.support).erase a)=
        Λ.filter (fun x=>v x≠x) := by
      ext x
      simp only [Λ,mem_erase,mem_inter,mem_filter,Perm.mem_support]
      constructor
      · rintro ⟨hxa,hxu,hxv⟩
        refine ⟨⟨?_,hxa,hxu⟩,hxv⟩
        intro he
        subst x
        exact hxv hvb
      · rintro ⟨⟨_,hxa,hxu⟩,hxv⟩
        exact ⟨hxa,hxu,hxv⟩
    have hcard : (u.support∩v.support).card=
        1+(Λ.filter (fun x=>v x≠x)).card := by
      have hh := card_erase_add_one (mem_inter.mpr ⟨ha,Perm.mem_support.mpr hva⟩)
      rw [hinter] at hh
      omega
    have hbound := (hmin _ hcP hc).trans
      (CommutatorIntersection.card_support_commutator_le_three u v)
    simpa only [hcard] using hbound
  have hsum := sum_le_sum hpoint
  have hsum' : F.card*u.support.card ≤
      3*(F.card+∑ k∈F,(Λ.filter (fun x=>stabilizerConjugate P a u k x≠x)).card) := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum,sum_add_distrib,
      mul_one] using hsum
  have htranspose : (∑ k∈F,(Λ.filter (fun x=>stabilizerConjugate P a u k x≠x)).card)=
      ∑ x∈Λ,(F.filter (fun k=>stabilizerConjugate P a u k x≠x)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have hinc : (∑ k∈F,(Λ.filter (fun x=>stabilizerConjugate P a u k x≠x)).card)≤
      ∑ x∈Λ,(A x).card := by
    rw [htranspose]
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  have hfixed := stabilizerConjugate_fixed_count P h2 u ha' ha'
  change F.card*(Fintype.card X-1)=
    Fintype.card (stabilizer P a)*(Fintype.card X-u.support.card) at hfixed
  have hmoved : (∑ x∈Λ,(A x).card)*(Fintype.card X-1)=
      (u.support.card-2)*Fintype.card (stabilizer P a)*(u.support.card-1) := by
    rw [sum_mul]
    calc
      (∑ x∈Λ,(A x).card*(Fintype.card X-1))=
          ∑ _x∈Λ,Fintype.card (stabilizer P a)*(u.support.card-1) := by
        apply sum_congr rfl
        intro x hx
        exact stabilizerConjugate_moved_count P h2 u ha'
          (mem_erase.mp (mem_erase.mp hx).2).1
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hΛ]; ring
  have hscaled := Nat.mul_le_mul_right (Fintype.card X-1) hsum'
  have hincscaled := Nat.mul_le_mul_right (Fintype.card X-1) hinc
  have hG : 0<Fintype.card (stabilizer P a) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcancel : Fintype.card (stabilizer P a)*
      (u.support.card*(Fintype.card X-u.support.card))≤
      Fintype.card (stabilizer P a)*
        (3*((Fintype.card X-u.support.card)+(u.support.card-2)*(u.support.card-1))) := by
    nlinarith only [hscaled,hincscaled,hfixed,hmoved]
  exact Nat.le_of_mul_le_mul_left hcancel hG

/-- A coarse form of Bochert's linear bound, sufficient for the arithmetic
application. The minimum support is assumed to be at least four. -/
theorem card_le_six_mul_minimal_support
    (P : Subgroup (Perm X)) (h2 : IsMultiplyPretransitive P X 2)
    (u : Perm X) (hu : u∈P) (hne : u≠1)
    (hmin : ∀ v : Perm X, v∈P → v≠1 → u.support.card≤v.support.card)
    (hm : 4≤u.support.card) : Fintype.card X≤6*u.support.card := by
  have h := minimal_support_double_transitive_inequality P h2 u hu hne hmin
  have hn := Finset.card_le_univ u.support
  have hs := Nat.sub_add_cancel hn
  have hs1 := Nat.sub_add_cancel (by omega : 1≤u.support.card)
  have hs2 := Nat.sub_add_cancel (by omega : 2≤u.support.card)
  by_contra hbad
  have hpositive : 0<(u.support.card-3)*(2*u.support.card+1)-6 := by
    have hprod := Nat.mul_le_mul (by omega : 1≤u.support.card-3)
      (by omega : 9≤2*u.support.card+1)
    omega
  have hs3 := Nat.sub_add_cancel (by omega : 3≤u.support.card)
  have hmult := Nat.mul_le_mul_left (u.support.card-3)
    (by omega : 6*u.support.card+1≤Fintype.card X)
  nlinarith

/-- Doubly transitive groups with a nonidentity permutation moving at
most one tenth of the letters contain the alternating group. -/
theorem alternatingGroup_le_of_two_pretransitive_small_support
    (P : Subgroup (Perm X)) (h2 : IsMultiplyPretransitive P X 2)
    (g : Perm X) (hg : g∈P) (hne : g≠1)
    (hsmall : 10*g.support.card≤Fintype.card X) : alternatingGroup X≤P := by
  have hex : ∃ m : ℕ, ∃ u : Perm X, u∈P ∧ u≠1 ∧ u.support.card=m :=
    ⟨g.support.card,g,hg,hne,rfl⟩
  obtain ⟨u,hu,hune,hm⟩ := Nat.find_spec hex
  have hmin (v : Perm X) (hv : v∈P) (hvne : v≠1) :
      u.support.card≤v.support.card := by
    rw [hm]
    exact Nat.find_min' hex ⟨v,hv,hvne,rfl⟩
  have hprim := isPreprimitive_of_is_two_pretransitive h2
  by_cases hfour : 4≤u.support.card
  · have hn := card_le_six_mul_minimal_support P h2 u hu hune hmin hfour
    have hmu := hmin g hg hne
    have hgpos := Perm.two_le_card_support_of_ne_one hne
    omega
  · have htwo := Perm.two_le_card_support_of_ne_one hune
    have hcases : u.support.card=2 ∨ u.support.card=3 := by omega
    rcases hcases with hswap|hthree
    · rw [Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim u
        (Perm.card_support_eq_two.mp hswap) hu]
      exact le_top
    · exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
        hprim (card_support_eq_three_iff.mp hthree) hu

/-- The preceding criterion for the image of an arbitrary group action.
Faithfulness is unnecessary because nontriviality is stated for its
actual permutation. -/
theorem alternatingGroup_le_range_of_two_pretransitive_small_support
    {G : Type*} [Group G] [MulAction G X]
    (h2 : IsMultiplyPretransitive G X 2) (g : G)
    (hne : (toPerm g : Perm X)≠1)
    (hsmall : 10*(toPerm g : Perm X).support.card≤Fintype.card X) :
    alternatingGroup X≤(toPermHom G X).range := by
  have htwoImage : IsMultiplyPretransitive (toPermHom G X).range X 2 := by
    rw [is_two_pretransitive_iff] at h2 ⊢
    intro a b c d hab hcd
    obtain ⟨k,hka,hkb⟩ := h2 hab hcd
    exact ⟨⟨toPerm k,⟨k,rfl⟩⟩,hka,hkb⟩
  exact alternatingGroup_le_of_two_pretransitive_small_support _ htwoImage
    (toPerm g) ⟨g,rfl⟩ hne hsmall

end Laguerre.Primitive
