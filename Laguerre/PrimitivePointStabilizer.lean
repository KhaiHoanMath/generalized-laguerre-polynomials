import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# A transitive complement implies primitivity

If an ambient group is transitive, and a subgroup fixes one point while
acting transitively on all other points, the ambient action is doubly
transitive and hence primitive. This formulation needs neither a cycle
nor any finiteness assumption, and applies directly to inertia subgroups.
-/

namespace Laguerre.Primitive
open MulAction

/-- A subgroup fixing one point and transitive on its complement forces
two-fold transitivity of a transitive ambient action. -/
theorem two_pretransitive_of_subgroup_complement
    {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    (I : Subgroup G) (x₀ : X)
    (hfix : ∀ g ∈ I, g • x₀ = x₀)
    (htrans : ∀ y z : X, y ≠ x₀ → z ≠ x₀ → ∃ g ∈ I, g • y = z) :
    IsMultiplyPretransitive G X 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨u, hu⟩ := exists_smul_eq G a x₀
  obtain ⟨v, hv⟩ := exists_smul_eq G c x₀
  have hb : u • b ≠ x₀ := by
    intro he
    exact hab ((MulAction.injective u) (hu.trans he.symm))
  have hd : v • d ≠ x₀ := by
    intro he
    exact hcd ((MulAction.injective v) (hv.trans he.symm))
  obtain ⟨i, hi, he⟩ := htrans (u • b) (v • d) hb hd
  refine ⟨v⁻¹ * i * u, ?_, ?_⟩
  · simp only [mul_smul, hu, hfix i hi]
    rw [← hv, inv_smul_smul]
  · simp only [mul_smul, he, inv_smul_smul]

/-- The corresponding primitivity criterion, with no assumption that the
subgroup contains a cycle on the complementary points. -/
theorem preprimitive_of_subgroup_complement
    {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    (I : Subgroup G) (x₀ : X)
    (hfix : ∀ g ∈ I, g • x₀ = x₀)
    (htrans : ∀ y z : X, y ≠ x₀ → z ≠ x₀ → ∃ g ∈ I, g • y = z) :
    IsPreprimitive G X :=
  isPreprimitive_of_is_two_pretransitive
    (two_pretransitive_of_subgroup_complement I x₀ hfix htrans)

end Laguerre.Primitive
