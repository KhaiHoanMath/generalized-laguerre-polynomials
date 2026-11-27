import Laguerre.PrimitiveClassificationReduction
import Laguerre.PrimitiveRegularNormalExclusion

/-!
# The remaining primitive classification after regular normal subgroups

The regular-normal branch is completely excluded by the proved one-half
fixed-point bound. In the Laguerre application the actual prime-order
element fixes at least two thirds of the roots, so only the following
restricted universal classification statement is needed.

`NonregularPrimitiveClassification` remains an explicit hypothesis. It
asserts no theorem about the Laguerre family. It is a weaker consequence
of Burness--Guralnick Corollary 2, with the regular-normal actions removed
by proved finite-group arguments and a uniform two-thirds threshold.
The conversion from the original classification is proved below.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

/-- The remaining universal classification for faithful primitive actions
with no regular normal subgroup and a prime-order element fixing at
least two thirds of the domain. This proposition is not asserted as a
proved theorem. -/
def NonregularPrimitiveClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X],
    5 ≤ Fintype.card X → IsPreprimitive G X →
    (∀ N : Subgroup G, N.Normal → ¬ Primitive.IsRegularSubgroup (X := X) N) →
    ∀ (g : G) (p : ℕ), p.Prime → orderOf (toPerm g : Perm X) = p →
      (2 / 3 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X) →
      alternatingGroup X ≤ (toPermHom G X).range ∨
        Nonempty (Primitive.SubsetActionModel G X) ∨
        Nonempty (Primitive.CartesianActionModel G X)

/-- The original Burness--Guralnick input implies the smaller remaining
classification problem, with a strict numerical margin. -/
theorem BurnessGuralnickClassification.toNonregular
    (hBG : BurnessGuralnickClassification) : NonregularPrimitiveClassification := by
  intro G X _ _ _ _ _ _ hcard hprim _ g p hp horder hfpr
  exact hBG G X MulAction.toPerm_injective hcard hprim g p hp horder
    ((Primitive.inverse_sqrt_prime_add_one_lt_two_thirds hp).trans_le hfpr)

/-- A nonidentity permutation fixing at least two thirds of a nonempty
finite domain cannot coexist with a regular normal subgroup. -/
theorem Primitive.no_regular_normal_of_large_fixedPointRatio
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X] (hcard : 0 < Fintype.card X)
    {g : G} (hg : g ≠ 1)
    (hfpr : (2 / 3 : ℝ) ≤ fixedPointRatio (toPerm g : Perm X))
    (N : Subgroup G) (hNnormal : N.Normal) :
    ¬ IsRegularSubgroup (X := X) N := by
  let : N.Normal := hNnormal
  intro hN
  have hb := twice_fixedCount_le_of_regular_normal hN hg
  have hnR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hcard
  have hbR : (2 : ℝ) * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
    exact_mod_cast hb
  have hfR : (2 / 3 : ℝ) * Fintype.card X ≤ letterFixedCount (toPerm g : Perm X) :=
    (le_div_iff₀ hnR).mp hfpr
  nlinarith

/-- The omitted regular-normal cases are supplied by the one-half bound.
Thus a proof of the restricted classification handles every faithful
primitive action at the two-thirds threshold. -/
theorem NonregularPrimitiveClassification.alternatives
    (hClass : NonregularPrimitiveClassification)
    {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X]
    (hcard : 5 ≤ Fintype.card X) (hprim : IsPreprimitive G X)
    (g : G) (p : ℕ) (hp : p.Prime) (horder : orderOf (toPerm g : Perm X) = p)
    (hfpr : (2 / 3 : ℝ) ≤ Primitive.fixedPointRatio (toPerm g : Perm X)) :
    alternatingGroup X ≤ (toPermHom G X).range ∨
      Nonempty (Primitive.SubsetActionModel G X) ∨
      Nonempty (Primitive.CartesianActionModel G X) := by
  have hg : g ≠ 1 := by
    intro he
    have hm : (toPerm g : Perm X) = 1 := by
      change (toPermHom G X) g = 1
      rw [he, map_one]
    have ho := orderOf_eq_one_iff.mpr hm
    rw [horder] at ho
    exact hp.ne_one ho
  exact hClass G X hcard hprim
    (Primitive.no_regular_normal_of_large_fixedPointRatio (by omega) hg hfpr)
    g p hp horder hfpr

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Primitive alternating containment now requires only the nonregular
universal classification at the fixed two-thirds threshold. Every
Laguerre-specific arithmetic and permutation input is proved internally. -/
theorem exists_primitive_containsAlternating_of_nonregular_classification
    (hClass : NonregularPrimitiveClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_prime_order_smallSupport_all_parameters 3 (by decide)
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
  have hfpr : (2 / 3 : ℝ) ≤ Primitive.fixedPointRatio
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)) := by
    apply Primitive.two_thirds_le_fixedPointRatio
    · rw [hcard]; omega
    · rw [hcard]; exact hsupport
  rcases hClass.alternatives (by rw [hcard]; omega) hprim g p hprime horderPerm hfpr with
    hA | hS | hC
  · exact hA
  · exact (hs n s (by omega) hpos hlarge hf hS).elim
  · exact (hc n s (by omega) hpos hlarge hf hC).elim

end Laguerre
