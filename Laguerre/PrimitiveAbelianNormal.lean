import Laguerre.PrimitiveRegularNormal
import Mathlib.GroupTheory.Solvable

/-!
# Abelian and solvable normal subgroups in primitive actions

A nontrivial normal subgroup in a faithful primitive action is
transitive. If it is abelian, transitivity and faithfulness make its
action regular. Combining this with the proved automorphism estimate
gives the prime-order fixed-point bound for every primitive action with
a nontrivial abelian normal subgroup.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X]

/-- A nontrivial normal subgroup of a faithful primitive action is
transitive. This uses the orbit-block theorem from mathlib. -/
theorem isPretransitive_of_normal_ne_bot [IsPreprimitive G X]
    (hfaith : Function.Injective (toPermHom G X))
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : IsPretransitive N X := by
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro hf
  apply hN
  apply le_antisymm _ bot_le
  intro n hn
  apply Subgroup.mem_bot.mpr
  apply hfaith
  apply Equiv.ext
  intro x
  have hx : x ∈ fixedPoints N X := hf ▸ Set.mem_univ x
  simpa using hx ⟨n, hn⟩

/-- In a faithful action, a transitive abelian subgroup acts regularly. -/
theorem isRegularSubgroup_of_abelian_transitive
    (hfaith : Function.Injective (toPermHom G X))
    {N : Subgroup G} [IsMulCommutative N] [IsPretransitive N X] :
    IsRegularSubgroup (X := X) N := by
  intro x
  constructor
  · intro a b hab
    apply Subtype.ext
    apply hfaith
    apply Equiv.ext
    intro y
    obtain ⟨c, hc⟩ := exists_smul_eq N x y
    change a • y = b • y
    change a • x = b • x at hab
    rw [← hc, ← mul_smul, mul_comm' a c, mul_smul, hab,
      ← mul_smul, mul_comm' c b, mul_smul]
  · intro y
    exact exists_smul_eq N x y

/-- The abelian-normal case of the primitive action structure theorem,
proved without a classification assumption. -/
theorem isRegularSubgroup_of_abelian_normal [IsPreprimitive G X]
    (hfaith : Function.Injective (toPermHom G X))
    {N : Subgroup G} [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) :
    IsRegularSubgroup (X := X) N := by
  let : IsPretransitive N X := isPretransitive_of_normal_ne_bot hfaith hN
  exact isRegularSubgroup_of_abelian_transitive hfaith

/-- The sharp elementary affine bound in a faithful primitive action.
No vector-space representation or classification theorem is required. -/
theorem prime_mul_letterFixedCount_le_of_abelian_normal
    [Finite G] [Fintype X] [DecidableEq X] [IsPreprimitive G X]
    (hfaith : Function.Injective (toPermHom G X))
    {N : Subgroup G} [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    {g : G} {p : ℕ} (hp : p.Prime) (hpow : g ^ p = 1) (hg : g ≠ 1) :
    p * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
  apply prime_mul_letterFixedCount_le_of_abelian_regular_normal
    (isRegularSubgroup_of_abelian_normal hfaith hN) hp hpow
  intro he
  apply hg
  apply hfaith
  exact he.trans (map_one (toPermHom G X)).symm

/-- The last nontrivial derived subgroup of a nontrivial solvable group
is characteristic and abelian. The argument uses the least index at
which the derived series becomes trivial. -/
theorem exists_characteristic_abelian_ne_bot (A : Type*) [Group A]
    [Nontrivial A] [Group.IsSolvable A] :
    ∃ K : Subgroup A, K.Characteristic ∧ IsMulCommutative K ∧ K ≠ ⊥ := by
  have hex : ∃ k : ℕ, derivedSeries A k = ⊥ := Group.IsSolvable.solvable
  let k := Nat.find hex
  have hk : derivedSeries A k = ⊥ := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h
    have hkzero : k = 0 := by omega
    rw [hkzero, derivedSeries_zero] at hk
    exact top_ne_bot hk
  refine ⟨derivedSeries A (k - 1), inferInstance, ?_, ?_⟩
  · apply Subgroup.commutator_self_eq_bot_iff.mp
    rw [← derivedSeries_succ, Nat.sub_add_cancel hkpos]
    exact hk
  · exact Nat.find_min hex (show k - 1 < k by omega)

/-- Every nontrivial solvable normal subgroup contains a nontrivial
abelian subgroup normal in the whole ambient group. -/
theorem exists_abelian_normal_le_of_solvable
    {R : Subgroup G} [R.Normal] [Group.IsSolvable R] (hR : R ≠ ⊥) :
    ∃ N : Subgroup G, N ≤ R ∧ N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ := by
  let : Nontrivial R := R.nontrivial_iff_ne_bot.mpr hR
  obtain ⟨K, hKchar, hKcomm, hKne⟩ := exists_characteristic_abelian_ne_bot R
  let : K.Characteristic := hKchar
  let : IsMulCommutative K := hKcomm
  refine ⟨K.map R.subtype, Subgroup.map_subtype_le K, inferInstance, inferInstance, ?_⟩
  exact fun he => hKne ((K.map_eq_bot_iff_of_injective R.subtype_injective).mp he)

/-- A nontrivial solvable normal subgroup in a faithful primitive action
contains an abelian regular subgroup normal in the whole group. -/
theorem exists_abelian_regular_normal_of_solvable [IsPreprimitive G X]
    (hfaith : Function.Injective (toPermHom G X))
    {R : Subgroup G} [R.Normal] [Group.IsSolvable R] (hR : R ≠ ⊥) :
    ∃ N : Subgroup G, N ≤ R ∧ N.Normal ∧ IsMulCommutative N ∧
      IsRegularSubgroup (X := X) N := by
  obtain ⟨N, hNR, hNnormal, hNcomm, hNne⟩ :=
    exists_abelian_normal_le_of_solvable hR
  let : N.Normal := hNnormal
  let : IsMulCommutative N := hNcomm
  exact ⟨N, hNR, hNnormal, hNcomm, isRegularSubgroup_of_abelian_normal hfaith hNne⟩

/-- The prime-order affine bound also covers a primitive group with any
nontrivial solvable normal subgroup, since its last nontrivial derived
subgroup supplies an abelian regular normal subgroup. -/
theorem prime_mul_letterFixedCount_le_of_solvable_normal
    [Finite G] [Fintype X] [DecidableEq X] [IsPreprimitive G X]
    (hfaith : Function.Injective (toPermHom G X))
    {R : Subgroup G} [R.Normal] [Group.IsSolvable R] (hR : R ≠ ⊥)
    {g : G} {p : ℕ} (hp : p.Prime) (hpow : g ^ p = 1) (hg : g ≠ 1) :
    p * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
  obtain ⟨N, _, hNnormal, hNcomm, hNne⟩ := exists_abelian_normal_le_of_solvable hR
  let : N.Normal := hNnormal
  let : IsMulCommutative N := hNcomm
  exact prime_mul_letterFixedCount_le_of_abelian_normal hfaith hNne hp hpow hg

end Laguerre.Primitive
