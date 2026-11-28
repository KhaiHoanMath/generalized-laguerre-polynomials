import Laguerre.PrimitiveSocleProduct
import Laguerre.PrimitiveSocleRootAction

/-!
# The actual remaining primitive actions are almost simple

The elementary socle decomposition, together with the proved diagonal
and Cartesian obstructions, forces a single nonabelian simple factor.
This result uses no classification of finite simple groups. It supplies
a literal simple normal subgroup with trivial centralizer, so conjugation
embeds the ambient group between its inner and full automorphism groups.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical

/-- After regular, diagonal, and Cartesian models are excluded, every
finite faithful primitive action has a rank-one simple socle. -/
theorem exists_rank_one_simpleSocleData
    {G X : Type*} [Group G] [Finite G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X] [Nontrivial X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    (hdiag : ¬ Nonempty (DiagonalActionModel G X))
    (hcart : ¬ Nonempty (CartesianActionModel G X)) :
    ∃ D : SimpleSocleData G, D.rank = 1 := by
  obtain ⟨D⟩ := exists_simpleSocleData hregular
  let F := D.toSocleFactors
  let : D.normalSubgroup.Normal := D.minimal.prop.1
  let : IsPretransitive D.normalSubgroup X :=
    isPretransitive_of_normal_ne_bot MulAction.toPerm_injective D.minimal.prop.2
  let x : X := Classical.choice inferInstance
  have hR : ∀ i : Fin F.r, SocleFactors.R F x i ≠ ⊤ := by
    rcases F.forall_map_proj_eq_top_or_ne_top D.minimal.prop.1 x with hfull | hproper
    · obtain ⟨i, hi⟩ := D.exists_proper_stabilizerProjection hdiag x
      exact False.elim (hi (hfull i))
    · exact hproper
  refine ⟨D, ?_⟩
  by_contra hr
  have hr2 : 2 ≤ F.r := by change 2 ≤ D.rank; have := D.rank_pos; omega
  exact hcart (F.nonempty_cartesianActionModel D.minimal.prop.1 x hR hr2)

/-- Literal almost-simple structure, with an explicit faithful
conjugation embedding and the full inner automorphism group contained
in its image. -/
theorem exists_simple_normal_of_no_models
    {G X : Type*} [Group G] [Finite G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X] [Nontrivial X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    (hdiag : ¬ Nonempty (DiagonalActionModel G X))
    (hcart : ¬ Nonempty (CartesianActionModel G X)) :
    ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ Group.IsPerfect N ∧
      Subgroup.centralizer (N : Set G) = ⊥ := by
  obtain ⟨D, hr⟩ := exists_rank_one_simpleSocleData hregular hdiag hcart
  exact ⟨D.normalSubgroup, D.minimal.prop.1,
    D.normalSubgroup_isSimple_of_rank_eq_one hr, D.perfect, D.centralizer⟩

/-- An elementary four-way structural reduction for finite primitive
actions. The final alternative is literally almost simple; no list of
finite simple groups is used. -/
theorem primitive_action_socle_alternatives
    {G X : Type*} [Group G] [Finite G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X] [Nontrivial X] :
    (∃ R : Subgroup G, R.Normal ∧ IsRegularSubgroup (X := X) R) ∨
      Nonempty (DiagonalActionModel G X) ∨
      Nonempty (CartesianActionModel G X) ∨
      ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ Group.IsPerfect N ∧
        Subgroup.centralizer (N : Set G) = ⊥ := by
  by_cases hr : ∃ R : Subgroup G, R.Normal ∧ IsRegularSubgroup (X := X) R
  · exact Or.inl hr
  by_cases hd : Nonempty (DiagonalActionModel G X)
  · exact Or.inr (Or.inl hd)
  by_cases hc : Nonempty (CartesianActionModel G X)
  · exact Or.inr (Or.inr (Or.inl hc))
  exact Or.inr (Or.inr (Or.inr (exists_simple_normal_of_no_models
    (fun R hR hreg => hr ⟨R, hR, hreg⟩) hd hc)))

end Laguerre.Primitive

namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniformly above the cubic range, every primitive irreducible
positive integral specialization has a rank-one nonabelian simple
socle. This theorem is unconditional; its hypotheses are the actual
irreducibility and primitivity of the specialization. -/
theorem exists_rank_one_simple_socle_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ)^3 / (10 * Real.log n) < (s : ℝ) →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ∃ D : Primitive.SimpleSocleData (H n (s : ℚ)).Gal, D.rank = 1 := by
  obtain ⟨Np, hp⟩ := exists_smallSupport_all_parameters 5 (by decide)
  obtain ⟨Nc, hc⟩ := exists_no_cartesian_root_action
  refine ⟨max 5 (max Np Nc), ?_⟩
  intro n s hn hs hlarge hf hprim
  let : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := hprim
  have hfaith := Gal.galActionHom_injective (H n (s : ℚ)) ℂ
  let : FaithfulSMul (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    ⟨fun {g} {h} he => hfaith (Equiv.ext he)⟩
  obtain ⟨g, hg, hsupp⟩ := hp n s (by omega) hs hf
  let : Nontrivial (H n (s : ℚ)).Gal := nontrivial_of_ne g 1 hg
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  let : Nontrivial ((H n (s : ℚ)).rootSet ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  have hfpr : (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) := by
    apply Primitive.four_fifths_le_fixedPointRatio
    · rw [hcard]; omega
    · rw [hcard]; exact hsupp
  exact Primitive.exists_rank_one_simpleSocleData
    (Primitive.no_regular_normal_of_large_fixedPointRatio (by rw [hcard]; omega) hg
      (by linarith))
    (Primitive.no_diagonal_of_four_fifths_fixedPointRatio (by rw [hcard]; omega) hg hfpr)
    (hc n s (by omega) hs hlarge hf)

end Laguerre
