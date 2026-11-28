/-
Elementary orbit counts adapted from AxiomMath/CFSG, commit
965a0775e82217494217503621b843e1b0e1e337,
CFSG/Permutation/FiveTransitive/SupportEightInvolutionClosure.lean and
CFSG/Permutation/FiveTransitive/ConjugateCounting.lean.
Apache License 2.0; see third_party/AxiomMath_CFSG_LICENSE.
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform counting in transitive actions -/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction SubMulAction
open scoped Classical

section
variable {G Ω : Type*} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
private def stabilizerEquivSmulFiber
    [MulAction.IsPretransitive G Ω] (x y : Ω) :
    MulAction.stabilizer G x ≃ {q : G // q • x = y} := by
  classical
  choose t ht using MulAction.IsPretransitive.exists_smul_eq (M := G) x y
  let f : MulAction.stabilizer G x → {q : G // q • x = y} := fun h =>
    ⟨t * h, by
      rw [mul_smul]
      rw [MulAction.mem_stabilizer_iff.mp h.property, ht]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    apply Subtype.ext
    exact mul_left_cancel (congrArg Subtype.val hab)
  · intro q
    let h : MulAction.stabilizer G x :=
      ⟨t⁻¹ * q, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, q.property, ← ht,
          inv_smul_smul]⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    simp [f, h]

omit [Fintype Ω] in
theorem card_smul_mem_finset
    [MulAction.IsPretransitive G Ω] (x : Ω) (B : Finset Ω) :
    (Finset.univ.filter fun q : G => q • x ∈ B).card =
      B.card * Nat.card (MulAction.stabilizer G x) := by
  classical
  let E : {q : G // q • x ∈ B} ≃
      Σ y : B, {q : G // q • x = y.1} :=
    { toFun := fun q => ⟨⟨q.1 • x, q.2⟩, ⟨q.1, rfl⟩⟩
      invFun := fun z => ⟨z.2.1, z.2.2.symm ▸ z.1.2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun z => by
        obtain ⟨⟨y, hy⟩, ⟨q, hq⟩⟩ := z
        change q • x = y at hq
        subst y
        rfl }
  have hcardSubtype :
      Nat.card {q : G // q • x ∈ B} =
        B.card * Nat.card (MulAction.stabilizer G x) := by
    rw [Nat.card_congr E, Nat.card_sigma]
    simp_rw [Nat.card_congr (stabilizerEquivSmulFiber x _).symm]
    simp [Nat.card_eq_fintype_card]
  rw [← hcardSubtype]
  exact (Nat.subtype_card _ (fun q => by simp)).symm


end

theorem card_inverse_smul_pred
    {G Ω : Type*} [Group G] [Finite G] [Finite Ω] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] (x : Ω) (p : Ω → Prop) :
    Nat.card {g : G // p (g⁻¹ • x)} * Nat.card Ω =
      Nat.card G * Nat.card {y : Ω // p y} := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Ω
  let B := Finset.univ.filter p
  have hc := card_smul_mem_finset (G := G) x B
  have hB : Nat.card {y : Ω // p y} = B.card := Nat.subtype_card B (by simp [B])
  have hC : Nat.card {g : G // p (g • x)} =
      (Finset.univ.filter fun g : G => g • x ∈ B).card :=
    Nat.subtype_card _ (by simp [B])
  have hi : Nat.card {g : G // p (g⁻¹ • x)} = Nat.card {g : G // p (g • x)} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.inv G) (fun _ => Iff.rfl))
  have horbit : Nat.card Ω * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    simpa [Nat.card_eq_fintype_card, MulAction.orbit_eq_univ G x] using
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [hi, hC, hc, hB]
  calc
    (B.card * Nat.card (MulAction.stabilizer G x)) * Nat.card Ω =
      (Nat.card Ω * Nat.card (MulAction.stabilizer G x)) * B.card := by ring
    _ = Nat.card G * B.card := by rw [horbit]


section Permutations
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Conjugation by an element fixing the distinguished letter. -/
def stabilizerConjugate (P : Subgroup (Perm X)) (a : X) (u : Perm X)
    (k : stabilizer P a) : Perm X :=
  (k.val : Perm X)*u*(k.val : Perm X)⁻¹

omit [Fintype X] [DecidableEq X] in
theorem conjugate_fixed_iff (u k : Perm X) (x : X) :
    (k*u*k⁻¹) x=x ↔ u (k⁻¹ x)=k⁻¹ x := by
  change k (u (k.symm x))=x ↔ u (k.symm x)=k.symm x
  constructor
  · intro h
    exact k.injective (h.trans (k.apply_symm_apply x).symm)
  · intro h
    rw [h,k.apply_symm_apply]

private theorem card_moved_outside_point (P : Subgroup (Perm X))
    (u : Perm X) {a : X} (ha : u a≠a) :
    Nat.card {x : SubMulAction.ofStabilizer P a // u x.val≠x.val}=u.support.card-1 := by
  let E : {x : SubMulAction.ofStabilizer P a // u x.val≠x.val}≃↥(u.support.erase a) :=
    { toFun := fun x=>⟨x.val.val,Finset.mem_erase.mpr
        ⟨(SubMulAction.mem_ofStabilizer_iff P a).mp x.val.property,
          Perm.mem_support.mpr x.property⟩⟩
      invFun := fun x=>⟨⟨x.val,(SubMulAction.mem_ofStabilizer_iff P a).mpr
        (Finset.mem_erase.mp x.property).1⟩,
          Perm.mem_support.mp (Finset.mem_erase.mp x.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_erase_of_mem (Perm.mem_support.mpr ha)]

/-- Each remaining letter occurs equally often in the conjugate support.
The formula is integral, so no division or probability convention occurs. -/
theorem stabilizerConjugate_moved_count (P : Subgroup (Perm X))
    (h2 : IsMultiplyPretransitive P X 2) (u : Perm X) {a x : X}
    (ha : u a≠a) (hx : x≠a) :
    ((Finset.univ : Finset (stabilizer P a)).filter
      (fun k=>stabilizerConjugate P a u k x≠x)).card*(Fintype.card X-1)=
      Fintype.card (stabilizer P a)*(u.support.card-1) := by
  let : IsMultiplyPretransitive P X 2 := h2
  let : IsPretransitive P X := isPretransitive_of_is_two_pretransitive
  let : IsPretransitive (stabilizer P a) (SubMulAction.ofStabilizer P a) :=
    is_one_pretransitive_iff.mp (ofStabilizer.isMultiplyPretransitive.mp h2)
  let xx : SubMulAction.ofStabilizer P a :=
    ⟨x,(SubMulAction.mem_ofStabilizer_iff P a).mpr hx⟩
  have h := card_inverse_smul_pred (G:=stabilizer P a) xx
    (fun y : SubMulAction.ofStabilizer P a=>u y.val≠y.val)
  have he : Nat.card {k : stabilizer P a //
      u ((k⁻¹ • xx).val)≠(k⁻¹ • xx).val}=
      ((Finset.univ : Finset (stabilizer P a)).filter
        (fun k=>stabilizerConjugate P a u k x≠x)).card := by
    apply Nat.subtype_card
    intro k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,
      stabilizerConjugate,ne_eq,conjugate_fixed_iff]
    rfl
  rw [he,SubMulAction.nat_card_ofStabilizer_eq,card_moved_outside_point P u ha,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact h

/-- Complementary uniform count for a fixed remaining letter. -/
theorem stabilizerConjugate_fixed_count (P : Subgroup (Perm X))
    (h2 : IsMultiplyPretransitive P X 2) (u : Perm X) {a x : X}
    (ha : u a≠a) (hx : x≠a) :
    ((Finset.univ : Finset (stabilizer P a)).filter
      (fun k=>stabilizerConjugate P a u k x=x)).card*(Fintype.card X-1)=
      Fintype.card (stabilizer P a)*(Fintype.card X-u.support.card) := by
  have hm := stabilizerConjugate_moved_count P h2 u ha hx
  have hsplit := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (stabilizer P a)))
    (fun k=>stabilizerConjugate P a u k x=x)
  rw [Finset.card_univ] at hsplit
  have hle : u.support.card≤Fintype.card X := Finset.card_le_univ _
  have hpos : 1≤u.support.card := Finset.card_pos.mpr ⟨a,Perm.mem_support.mpr ha⟩
  have hn : 1≤Fintype.card X := hpos.trans hle
  have hs₁ := Nat.sub_add_cancel hpos
  have hs₂ := Nat.sub_add_cancel hn
  have hs₃ := Nat.sub_add_cancel hle
  nlinarith

end Permutations
end Laguerre.Primitive
