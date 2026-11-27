import Laguerre.PrimitiveDiagonalExclusion

/-!
# The remaining primitive classification after diagonal exclusion

The universal classification input is now restricted to faithful
primitive actions with no regular normal subgroup and no diagonal
configuration, and to an element fixing at least four fifths of all
points. The regular and diagonal exclusions are proved elementary
theorems. The remaining universal classification is still an explicit
unproved proposition; no finite-simple-group classification is claimed.

The actual Laguerre application proves every additional premise and
excludes the subset and Cartesian alternatives internally.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

/-- The remaining universal primitive classification after the proved
regular-normal and literal diagonal cases have been excluded. -/
def NondiagonalPrimitiveClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X],
    5 ≤ Fintype.card X → IsPreprimitive G X →
    (∀ N : Subgroup G, N.Normal → ¬ Primitive.IsRegularSubgroup (X := X) N) →
    (¬ Nonempty (Primitive.DiagonalActionModel G X)) →
    ∀ (g : G) (p : ℕ), p.Prime → orderOf (toPerm g : Perm X) = p →
      (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X) →
      alternatingGroup X ≤ (toPermHom G X).range ∨
        Nonempty (Primitive.SubsetActionModel G X) ∨
        Nonempty (Primitive.CartesianActionModel G X)

/-- The previous nonregular classification input implies the smaller
remaining input. Both propositions remain explicit hypotheses. -/
theorem NonregularPrimitiveClassification.toNondiagonal
    (hClass : NonregularPrimitiveClassification) : NondiagonalPrimitiveClassification := by
  intro G X _ _ _ _ _ _ hcard hprim hregular _ g p hp horder hfpr
  exact hClass G X hcard hprim hregular g p hp horder (by linarith)

/-- The published Burness--Guralnick statement implies the restricted
classification needed after both proved exclusions. -/
theorem BurnessGuralnickClassification.toNondiagonal
    (hBG : BurnessGuralnickClassification) : NondiagonalPrimitiveClassification :=
  hBG.toNonregular.toNondiagonal

/-- The regular and diagonal premises of the restricted classification
follow from the fixed-point ratio itself. -/
theorem NondiagonalPrimitiveClassification.alternatives
    (hClass : NondiagonalPrimitiveClassification)
    {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X]
    (hcard : 5 ≤ Fintype.card X) (hprim : IsPreprimitive G X)
    (g : G) (p : ℕ) (hp : p.Prime) (horder : orderOf (toPerm g : Perm X) = p)
    (hfpr : (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X)) :
    alternatingGroup X ≤ (toPermHom G X).range ∨
      Nonempty (Primitive.SubsetActionModel G X) ∨
      Nonempty (Primitive.CartesianActionModel G X) := by
  let : IsPreprimitive G X := hprim
  have hg : g ≠ 1 := by
    intro he
    have hm : (toPerm g : Perm X) = 1 := by
      change (toPermHom G X) g = 1
      rw [he, map_one]
    have ho := orderOf_eq_one_iff.mpr hm
    rw [horder] at ho
    exact hp.ne_one ho
  have htwo : (2 / 3 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X) := by linarith
  exact hClass G X hcard hprim
    (Primitive.no_regular_normal_of_large_fixedPointRatio (by omega) hg htwo)
    (Primitive.no_diagonal_of_four_fifths_fixedPointRatio (by omega) hg hfpr)
    g p hp horder hfpr

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- All family-specific input for primitive alternating containment is
proved. The remaining classification is restricted to the nonregular,
nondiagonal case at the fixed four-fifths threshold. -/
theorem exists_primitive_containsAlternating_of_nondiagonal_classification
    (hClass : NondiagonalPrimitiveClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_prime_order_smallSupport_all_parameters 5 (by decide)
  obtain ⟨Ns, hs⟩ := exists_no_subset_root_action
  obtain ⟨Nc, hc⟩ := exists_no_cartesian_root_action
  obtain ⟨Nk, hk⟩ := exists_cubic_containsAlternating
  refine ⟨max 5 (max Np (max Ns (max Nc Nk))), ?_⟩
  intro n s hn hpos hf hprim
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hk n s (by omega) hpos hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have hfaith := Gal.galActionHom_injective (H n (s : ℚ)) ℂ
  let : FaithfulSMul (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    ⟨fun {g} {h} he => hfaith (Equiv.ext he)⟩
  obtain ⟨g, p, hprime, horder, _, hsupport⟩ := hp n s (by omega) hpos hf
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  have horderPerm : orderOf (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) = p :=
    (orderOf_injective (Gal.galActionHom (H n (s : ℚ)) ℂ) hfaith g).trans horder
  have hfpr : (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) := by
    apply Primitive.four_fifths_le_fixedPointRatio
    · rw [hcard]; omega
    · rw [hcard]; exact hsupport
  rcases hClass.alternatives (by rw [hcard]; omega) hprim g p hprime horderPerm hfpr with
    hA | hS | hC
  · exact hA
  · exact (hs n s (by omega) hpos hlarge hf hS).elim
  · exact (hc n s (by omega) hpos hlarge hf hC).elim

end Laguerre
