import Laguerre.PrimitiveAbelianNormal
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.IsPerfect

/-!
# Centralizers in primitive actions without regular normal subgroups

The centralizer of a transitive subgroup acts freely: an element is
determined by its value at one point. In a faithful primitive action, a
nontrivial normal centralizer is therefore regular. Consequently, when
regular normal subgroups have been excluded, every nontrivial normal
subgroup has trivial centralizer and gives a faithful conjugation
representation of the whole group.

These are elementary structural reductions toward the remaining
primitive classification; no finite-simple-group classification is used.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

/-- An element centralizing a transitive subgroup is determined by its
value at any one point. -/
theorem centralizer_orbit_injective {N : Subgroup G} [IsPretransitive N X]
    (x : X) :
    Function.Injective (fun c : Subgroup.centralizer (N : Set G) => (c : G) • x) := by
  intro a b hab
  apply Subtype.ext
  apply MulAction.toPerm_injective (β := X)
  apply Equiv.ext
  intro y
  obtain ⟨c, hc⟩ := exists_smul_eq N x y
  have hc' : (c : G) • x = y := hc
  change (a : G) • x = (b : G) • x at hab
  change (a : G) • y = (b : G) • y
  rw [← hc', ← mul_smul, (a.property c c.property).symm, mul_smul, hab,
    ← mul_smul, b.property c c.property, mul_smul]

/-- A transitive centralizer of a transitive subgroup is regular. -/
theorem centralizer_isRegular_of_pretransitive {N : Subgroup G}
    [IsPretransitive N X] [IsPretransitive (Subgroup.centralizer (N : Set G)) X] :
    IsRegularSubgroup (X := X) (Subgroup.centralizer (N : Set G)) := by
  intro x
  exact ⟨centralizer_orbit_injective x,
    fun y => exists_smul_eq (Subgroup.centralizer (N : Set G)) x y⟩

/-- With regular normal subgroups excluded, every nontrivial normal
subgroup of a faithful primitive group has trivial centralizer. -/
theorem centralizer_eq_bot_of_no_regular_normal [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    Subgroup.centralizer (N : Set G) = ⊥ := by
  by_contra hC
  let : IsPretransitive N X := isPretransitive_of_normal_ne_bot
    MulAction.toPerm_injective hN
  let : IsPretransitive (Subgroup.centralizer (N : Set G)) X :=
    isPretransitive_of_normal_ne_bot MulAction.toPerm_injective hC
  exact hregular (Subgroup.centralizer (N : Set G)) inferInstance
    (centralizer_isRegular_of_pretransitive (N := N))

/-- The kernel of conjugation on a normal subgroup is its centralizer. -/
theorem conjNormal_ker_eq_centralizer {N : Subgroup G} [N.Normal] :
    (MulAut.conjNormal : G →* MulAut N).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro he n hn
    have h := congrArg (fun φ : MulAut N => (φ ⟨n, hn⟩ : G)) he
    change g * n * g⁻¹ = n at h
    have hm := congrArg (fun z : G => z * g) h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  · intro hc
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    change g * (n : G) * g⁻¹ = n
    rw [← hc n n.property, mul_assoc, mul_inv_cancel, mul_one]

/-- Every nontrivial normal subgroup gives a faithful conjugation
representation once the regular-normal cases have been removed. -/
theorem conjNormal_injective_of_no_regular_normal [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    Function.Injective (MulAut.conjNormal : G →* MulAut N) := by
  rw [← MonoidHom.ker_eq_bot_iff, conjNormal_ker_eq_centralizer]
  exact centralizer_eq_bot_of_no_regular_normal hregular hN

/-- Two nontrivial normal subgroups must intersect nontrivially; otherwise
they centralize one another and produce a regular-normal case. -/
theorem inf_ne_bot_of_no_regular_normal [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {N M : Subgroup G} [N.Normal] [M.Normal] (hN : N ≠ ⊥) (hM : M ≠ ⊥) :
    N ⊓ M ≠ ⊥ := by
  intro hNM
  have hc : ⁅N, M⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_of_disjoint (disjoint_iff.mpr hNM)
  have hle : N ≤ Subgroup.centralizer (M : Set G) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc
  rw [centralizer_eq_bot_of_no_regular_normal hregular hM] at hle
  exact hN (le_bot_iff.mp hle)

/-- A minimal normal subgroup is minimal among the nontrivial normal
subgroups of the ambient group. -/
def IsMinimalNormal (N : Subgroup G) : Prop :=
  Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N

/-- A minimal normal subgroup is contained in every nontrivial normal
subgroup when regular normal subgroups are absent. -/
theorem minimalNormal_le_of_no_regular_normal [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {N M : Subgroup G} (hN : IsMinimalNormal N) [M.Normal] (hM : M ≠ ⊥) :
    N ≤ M := by
  let : N.Normal := hN.prop.1
  have hI : N ⊓ M ≠ ⊥ := inf_ne_bot_of_no_regular_normal hregular hN.prop.2 hM
  have he : N ⊓ M = N := hN.eq_of_le ⟨inferInstance, hI⟩ inf_le_left
  rw [← he]
  exact inf_le_right

/-- A finite nontrivial faithful primitive group without a regular normal
subgroup has a unique minimal normal subgroup. -/
theorem exists_unique_minimalNormal_of_no_regular_normal
    [Finite G] [Nontrivial G] [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R) :
    ∃! N : Subgroup G, IsMinimalNormal N := by
  obtain ⟨N, hN⟩ := exists_minimal_of_wellFoundedLT
    (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥)
    ⟨⊤, inferInstance, top_ne_bot⟩
  let : N.Normal := hN.prop.1
  refine ⟨N, hN, ?_⟩
  intro M hM
  let : M.Normal := hM.prop.1
  exact le_antisymm
    (minimalNormal_le_of_no_regular_normal hregular hM hN.prop.2)
    (minimalNormal_le_of_no_regular_normal hregular hN hM.prop.2)

/-- The unique minimal normal subgroup in the nonregular case is perfect.
Its abelian alternative is already excluded by the regular-action proof. -/
theorem minimalNormal_isPerfect_of_no_regular_normal [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {N : Subgroup G} (hN : IsMinimalNormal N) : Group.IsPerfect N := by
  let : N.Normal := hN.prop.1
  have hnoncomm : ¬ IsMulCommutative N := by
    intro hcomm
    let : IsMulCommutative N := hcomm
    exact hregular N hN.prop.1
      (isRegularSubgroup_of_abelian_normal MulAction.toPerm_injective hN.prop.2)
  have hc : ⁅N, N⁆ ≠ ⊥ :=
    fun he => hnoncomm (Subgroup.commutator_self_eq_bot_iff.mp he)
  apply Subgroup.isPerfect_iff.mpr
  exact hN.eq_of_le ⟨inferInstance, hc⟩ N.commutator_le_self

end Laguerre.Primitive
