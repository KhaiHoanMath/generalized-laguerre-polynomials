import Laguerre.PrimitiveSocleInnerWitness
import Laguerre.PrimitiveClassificationNondiagonal

/-!
# Restricting the remaining classification to almost-simple groups

The product-action reduction is proved in `PrimitiveAlmostSimple`.
Consequently the remaining universal fixed-point classification need
only be supplied for groups with a nonabelian simple normal subgroup
and trivial centralizer. Its normal-subgroup and action hypotheses are
literal algebraic conditions, not a label for an unproved conclusion.

The classification propositions below remain explicit unproved inputs.
The first is equivalent to the previous remaining input by the proved
socle reduction. The second only concerns elements inside the simple
socle; a nontrivial commutator and a prime-order power prove that this
further restriction suffices for the actual Laguerre application.
Neither classification proposition is asserted as a theorem.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

/-- The remaining high-fixed-point classification restricted to
almost-simple finite primitive actions. Perfectness excludes the
abelian simple case; the trivial centralizer makes conjugation faithful.
The subset and Cartesian alternatives are excluded by proved arithmetic
results in the actual Laguerre application. -/
def AlmostSimplePrimitiveClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X],
    5 ≤ Fintype.card X → IsPreprimitive G X →
    ∀ N : Subgroup G, N.Normal → IsSimpleGroup N → Group.IsPerfect N →
      Subgroup.centralizer (N : Set G) = ⊥ →
      ∀ (g : G) (p : ℕ), p.Prime → orderOf (toPerm g : Perm X) = p →
        (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X) →
        alternatingGroup X ≤ (toPermHom G X).range ∨
          Nonempty (Primitive.SubsetActionModel G X) ∨
          Nonempty (Primitive.CartesianActionModel G X)

/-- The previously stated classification input applies in particular
to the almost-simple cases. -/
theorem NondiagonalPrimitiveClassification.toAlmostSimple
    (hClass : NondiagonalPrimitiveClassification) :
    AlmostSimplePrimitiveClassification := by
  intro G X _ _ _ _ _ _ hcard hprim N hN hsimple hperfect hcentral g p hp horder hfpr
  exact hClass.alternatives hcard hprim g p hp horder hfpr

/-- The elementary socle product-action proof reduces all remaining
nonregular, nondiagonal cases to the almost-simple input. -/
theorem AlmostSimplePrimitiveClassification.toNondiagonal
    (hClass : AlmostSimplePrimitiveClassification) :
    NondiagonalPrimitiveClassification := by
  intro G X _ _ _ _ _ _ hcard hprim hregular hdiag g p hp horder hfpr
  let : IsPreprimitive G X := hprim
  let : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hg : g ≠ 1 := by
    intro he
    have hm : (toPerm g : Perm X) = 1 := by
      change (toPermHom G X) g = 1
      rw [he, map_one]
    have ho := orderOf_eq_one_iff.mpr hm
    rw [horder] at ho
    exact hp.ne_one ho
  let : Nontrivial G := nontrivial_of_ne g 1 hg
  by_cases hcart : Nonempty (Primitive.CartesianActionModel G X)
  · exact Or.inr (Or.inr hcart)
  obtain ⟨N, hN, hsimple, hperfect, hcentral⟩ :=
    Primitive.exists_simple_normal_of_no_models hregular hdiag hcart
  exact hClass G X hcard hprim N hN hsimple hperfect hcentral g p hp horder hfpr

/-- Exact equivalence after the elementary structural reduction. -/
theorem almostSimple_classification_iff_nondiagonal :
    AlmostSimplePrimitiveClassification ↔ NondiagonalPrimitiveClassification :=
  ⟨AlmostSimplePrimitiveClassification.toNondiagonal,
    NondiagonalPrimitiveClassification.toAlmostSimple⟩

/-- The published universal input implies the smaller almost-simple
input; this implication does not assume the universal input as an axiom. -/
theorem BurnessGuralnickClassification.toAlmostSimple
    (hBG : BurnessGuralnickClassification) : AlmostSimplePrimitiveClassification :=
  hBG.toNondiagonal.toAlmostSimple

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Actual specialized alternating containment from the remaining
almost-simple classification alone. Every regular, diagonal, product,
and subset action reduction used here has been proved internally. -/
theorem exists_primitive_containsAlternating_of_almost_simple_classification
    (hClass : AlmostSimplePrimitiveClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) :=
  exists_primitive_containsAlternating_of_nondiagonal_classification hClass.toNondiagonal


/-- The still smaller remaining classification input: the high-fixed-point
prime-order element is required to belong to the nonabelian simple socle.
Thus no outer-automorphism element case is required by this proposition. -/
def InnerSoclePrimitiveClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X],
    5 ≤ Fintype.card X → IsPreprimitive G X →
    ∀ N : Subgroup G, N.Normal → IsSimpleGroup N → Group.IsPerfect N →
      Subgroup.centralizer (N : Set G) = ⊥ →
      ∀ (g : G), g ∈ N → ∀ (p : ℕ), p.Prime → orderOf (toPerm g : Perm X) = p →
        (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X) →
        alternatingGroup X ≤ (toPermHom G X).range ∨
          Nonempty (Primitive.SubsetActionModel G X) ∨
          Nonempty (Primitive.CartesianActionModel G X)

/-- Restriction from all elements of an almost-simple group to elements
of its simple socle. -/
theorem AlmostSimplePrimitiveClassification.toInnerSocle
    (hClass : AlmostSimplePrimitiveClassification) : InnerSoclePrimitiveClassification := by
  intro G X _ _ _ _ _ _ hcard hprim N hN hsimple hperfect hcentral g _ p hp horder hfpr
  exact hClass G X hcard hprim N hN hsimple hperfect hcentral g p hp horder hfpr

/-- The original universal classification implies the inner-socle-only
input, without adding an axiom. -/
theorem BurnessGuralnickClassification.toInnerSocle
    (hBG : BurnessGuralnickClassification) : InnerSoclePrimitiveClassification :=
  hBG.toAlmostSimple.toInnerSocle

/-- Actual specialized alternating containment using only the
classification of prime-order elements inside the simple socle. The
commutator construction proves that this smaller input suffices. -/
theorem exists_primitive_containsAlternating_of_inner_socle_classification
    (hClass : InnerSoclePrimitiveClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_simple_socle_prime_order_smallSupport 5 (by decide)
  obtain ⟨Ns, hs⟩ := exists_no_subset_root_action
  obtain ⟨Nc, hc⟩ := exists_no_cartesian_root_action
  obtain ⟨Nk, hk⟩ := exists_cubic_containsAlternating
  refine ⟨max 5 (max Np (max Ns (max Nc Nk))), ?_⟩
  intro n s hn hpos hf hprim
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hk n s (by omega) hpos hsmall hf
  have hlarge := lt_of_not_ge hsmall
  obtain ⟨D, hD, g, hgN, p, hprime, horder, _, hsupport⟩ :=
    hp n s (by omega) hpos hlarge hf hprim
  have hfaith := Gal.galActionHom_injective (H n (s : ℚ)) ℂ
  let : FaithfulSMul (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    ⟨fun {g} {h} he => hfaith (Equiv.ext he)⟩
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  have horderPerm : orderOf (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) = p :=
    (orderOf_injective (Gal.galActionHom (H n (s : ℚ)) ℂ) hfaith g).trans horder
  have hfpr : (4 / 5 : ℝ) ≤ Primitive.fixedPointRatio
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) := by
    apply Primitive.four_fifths_le_fixedPointRatio
    · rw [hcard]; omega
    · rw [hcard]; exact hsupport
  rcases hClass (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)
    (by rw [hcard]; omega) hprim D.normalSubgroup D.minimal.prop.1
    (D.normalSubgroup_isSimple_of_rank_eq_one hD) D.perfect D.centralizer
    g hgN p hprime horderPerm hfpr with hA | hS | hC
  · exact hA
  · exact (hs n s (by omega) hpos hlarge hf hS).elim
  · exact (hc n s (by omega) hpos hlarge hf hC).elim

end Laguerre
