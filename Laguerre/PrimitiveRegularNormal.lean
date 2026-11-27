import Laguerre.PrimitiveAutomorphismBounds
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Fixed points in actions with a regular normal subgroup

For a regular subgroup, evaluation at any point identifies its elements
with the permutation domain. If a group element fixes that point, this
identification transports its action to conjugation on the regular
normal subgroup. Consequently every nonidentity permutation fixes at
most half the domain. For an abelian regular normal subgroup and an
element of prime order `p`, the sharper bound is `1/p`.

The definition of regularity below is precisely bijectivity of every
orbit map; all normalizer and fixed-point identifications are proved.
No primitive-group classification is used.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X]

/-- A subgroup acts regularly when every orbit map is a bijection. -/
def IsRegularSubgroup (N : Subgroup G) : Prop :=
  ∀ x : X, Function.Bijective (fun n : N => (n : G) • x)

/-- The orbit identification supplied by regularity. -/
def regularOrbitEquiv {N : Subgroup G} (hN : IsRegularSubgroup (X := X) N)
    (x : X) : N ≃ X := Equiv.ofBijective _ (hN x)

@[simp] theorem regularOrbitEquiv_apply {N : Subgroup G}
    (hN : IsRegularSubgroup (X := X) N) (x : X) (n : N) :
    regularOrbitEquiv hN x n = (n : G) • x := rfl

/-- A point stabilizer acts on a regular normal subgroup by conjugation. -/
theorem regularOrbitEquiv_conjNormal {N : Subgroup G} [N.Normal]
    (hN : IsRegularSubgroup (X := X) N) {g : G} {x : X} (hx : g • x = x)
    (n : N) :
    regularOrbitEquiv hN x (MulAut.conjNormal g n) =
      g • regularOrbitEquiv hN x n := by
  have hi : g⁻¹ • x = x := (inv_smul_eq_iff).mpr hx.symm
  simp only [regularOrbitEquiv_apply, MulAut.conjNormal_apply, mul_smul, hi]

/-- Fixed points are exactly fixed elements of the conjugation automorphism. -/
def regularNormalFixedEquiv {N : Subgroup G} [N.Normal]
    (hN : IsRegularSubgroup (X := X) N) {g : G} {x : X} (hx : g • x = x) :
    automorphismFixedSubgroup (MulAut.conjNormal g : MulAut N) ≃
      {y : X // (toPerm g : Perm X) y = y} :=
  (regularOrbitEquiv hN x).subtypeEquiv (fun n => by
    change MulAut.conjNormal g n = n ↔
      g • regularOrbitEquiv hN x n = regularOrbitEquiv hN x n
    rw [← regularOrbitEquiv_conjNormal hN hx]
    exact (regularOrbitEquiv hN x).injective.eq_iff.symm)

/-- A nonidentity permutation fixing a point induces a nonidentity
automorphism of the regular normal subgroup. -/
theorem conjNormal_ne_one_of_regular {N : Subgroup G} [N.Normal]
    (hN : IsRegularSubgroup (X := X) N) {g : G} {x : X} (hx : g • x = x)
    (hg : (toPerm g : Perm X) ≠ 1) :
    (MulAut.conjNormal g : MulAut N) ≠ 1 := by
  intro he
  apply hg
  apply Equiv.ext
  intro y
  obtain ⟨n, rfl⟩ := (regularOrbitEquiv hN x).surjective y
  have h := regularOrbitEquiv_conjNormal hN hx n
  rw [he, MulAut.one_apply] at h
  exact h.symm

section Finite
variable [Finite G] [Fintype X] [DecidableEq X]

/-- The general regular-normal fixed-point bound: at most one half. -/
theorem twice_letterFixedCount_le_of_regular_normal {N : Subgroup G} [N.Normal]
    (hN : IsRegularSubgroup (X := X) N) {g : G}
    (hg : (toPerm g : Perm X) ≠ 1) :
    2 * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
  by_cases hfix : ∃ x : X, g • x = x
  · obtain ⟨x, hx⟩ := hfix
    have hbound := twice_card_automorphismFixedSubgroup_le
      (conjNormal_ne_one_of_regular hN hx hg)
    rw [Nat.card_congr (regularNormalFixedEquiv hN hx),
      Nat.card_congr (regularOrbitEquiv hN x)] at hbound
    simpa only [Nat.card_eq_fintype_card, letterFixedCount] using hbound
  · have hz : letterFixedCount (toPerm g : Perm X) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => hfix ⟨x.val, x.property⟩⟩
    simp only [hz, mul_zero, Nat.zero_le]

open scoped IsMulCommutative in
/-- The affine fixed-point estimate, proved for every finite abelian
regular normal subgroup and every nontrivial prime-order element. -/
theorem prime_mul_letterFixedCount_le_of_abelian_regular_normal
    {N : Subgroup G} [N.Normal] [IsMulCommutative N]
    (hN : IsRegularSubgroup (X := X) N) {g : G} {p : ℕ}
    (hp : p.Prime) (hpow : g ^ p = 1) (hg : (toPerm g : Perm X) ≠ 1) :
    p * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
  by_cases hfix : ∃ x : X, g • x = x
  · obtain ⟨x, hx⟩ := hfix
    have hconj : (MulAut.conjNormal g : MulAut N) ^ p = 1 := by
      rw [← map_pow, hpow, map_one]
    have hbound := prime_mul_card_automorphismFixedSubgroup_le
      (MulAut.conjNormal g : MulAut N) hp hconj
      (conjNormal_ne_one_of_regular hN hx hg)
    rw [Nat.card_congr (regularNormalFixedEquiv hN hx),
      Nat.card_congr (regularOrbitEquiv hN x)] at hbound
    simpa only [Nat.card_eq_fintype_card, letterFixedCount] using hbound
  · have hz : letterFixedCount (toPerm g : Perm X) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => hfix ⟨x.val, x.property⟩⟩
    simp only [hz, mul_zero, Nat.zero_le]

end Finite
end Laguerre.Primitive
