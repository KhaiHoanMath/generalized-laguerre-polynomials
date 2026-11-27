import Laguerre.PrimitivePointStabilizer
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Two transitive packets force the full symmetric image

In a transitive finite action, a subgroup transitive on all but one
point and fixing the remaining point gives double transitivity. A
second subgroup transitive on two points and fixing their complement
supplies a transposition. Jordan's elementary transposition theorem
then gives the full symmetric permutation image.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction Finset
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- A transitive two-point packet, with pointwise fixed complement,
supplies an actual group element acting as a transposition. -/
theorem exists_isSwap_of_two_packet (I : Subgroup G) (C : Finset X)
    (hcard : C.card = 2)
    (hfix : ∀ x ∉ C, ∀ g ∈ I, g • x = x)
    (htrans : ∀ x ∈ C, ∀ y ∈ C, ∃ g ∈ I, g • x = y) :
    ∃ g : G, g ∈ I ∧ (toPerm g : Perm X).IsSwap := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ C := by rw [he]; simp
  have hb : b ∈ C := by rw [he]; simp
  obtain ⟨g, hg, hgab⟩ := htrans a ha b hb
  have hne : (toPerm g : Perm X) ≠ 1 := by
    intro h
    have hh := congrArg (fun p : Perm X => p a) h
    change g • a = a at hh
    exact hab (hh.symm.trans hgab)
  have hsupport : (toPerm g : Perm X).support ⊆ C := by
    intro x hx
    by_contra hxc
    exact Perm.mem_support.mp hx (hfix x hxc g hg)
  refine ⟨g, hg, Perm.card_support_eq_two.mp ?_⟩
  exact le_antisymm ((Finset.card_le_card hsupport).trans hcard.le)
    (Perm.two_le_card_support_of_ne_one hne)

/-- A transitive packet with singleton complement gives double
transitivity of the ambient transitive action. -/
theorem two_pretransitive_of_cocard_one_packet [IsPretransitive G X]
    (I : Subgroup G) (C : Finset X)
    (hcard : C.card + 1 = Fintype.card X)
    (hfix : ∀ x ∉ C, ∀ g ∈ I, g • x = x)
    (htrans : ∀ x ∈ C, ∀ y ∈ C, ∃ g ∈ I, g • x = y) :
    IsMultiplyPretransitive G X 2 := by
  have hcomp : Cᶜ.card = 1 := by rw [Finset.card_compl]; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcomp
  have hC : C = ({x₀} : Finset X)ᶜ := by
    have h := congrArg (fun S : Finset X => Sᶜ) hx₀
    simpa only [compl_compl] using h
  apply two_pretransitive_of_subgroup_complement I x₀
  · intro g hg
    exact hfix x₀ (by rw [hC]; simp) g hg
  · intro y z hy hz
    exact htrans y (by rw [hC]; simpa using hy) z (by rw [hC]; simpa using hz)

/-- The complete permutation image is symmetric when the two actual
packet subgroups have widths `card X - 1` and `2`. No cyclicity of the
large packet, or faithfulness of the ambient group, is required. -/
theorem range_eq_top_of_two_packets [IsPretransitive G X]
    (I₁ I₂ : Subgroup G) (C₁ C₂ : Finset X)
    (hcard₁ : C₁.card + 1 = Fintype.card X) (hcard₂ : C₂.card = 2)
    (hfix₁ : ∀ x ∉ C₁, ∀ g ∈ I₁, g • x = x)
    (htrans₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, ∃ g ∈ I₁, g • x = y)
    (hfix₂ : ∀ x ∉ C₂, ∀ g ∈ I₂, g • x = x)
    (htrans₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, ∃ g ∈ I₂, g • x = y) :
    (toPermHom G X).range = ⊤ := by
  have htwo := two_pretransitive_of_cocard_one_packet I₁ C₁ hcard₁ hfix₁ htrans₁
  have htwoImage : IsMultiplyPretransitive (toPermHom G X).range X 2 := by
    rw [is_two_pretransitive_iff] at htwo ⊢
    intro a b c d hab hcd
    obtain ⟨g, hga, hgb⟩ := htwo hab hcd
    exact ⟨⟨toPerm g, ⟨g, rfl⟩⟩, hga, hgb⟩
  obtain ⟨g, _, hg⟩ := exists_isSwap_of_two_packet I₂ C₂ hcard₂ hfix₂ htrans₂
  exact Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (isPreprimitive_of_is_two_pretransitive htwoImage) (toPerm g) hg ⟨g, rfl⟩

end Laguerre.Primitive
