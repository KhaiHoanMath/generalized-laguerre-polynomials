import Laguerre.PrimitiveDiagonal
import Laguerre.PrimitiveClassificationNonregular

/-!
# Excluding diagonal actions by the actual small-support element

The literal diagonal configuration proved in `PrimitiveDiagonal` forces
support at least one quarter of the degree. An element fixing at least
four fifths of the points excludes both regular-normal and diagonal
configurations. The Laguerre inertia construction supplies such an
element uniformly over every positive integral parameter.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

namespace Primitive

/-- Support at most one fifth gives fixed-point ratio at least four fifths. -/
theorem four_fifths_le_fixedPointRatio {X : Type*} [Fintype X] [DecidableEq X]
    (g : Perm X) (hcard : 0 < Fintype.card X)
    (hsupp : 5 * g.support.card ≤ Fintype.card X) :
    (4 / 5 : ℝ) ≤ fixedPointRatio g := by
  have he := letterFixedCount_add_support g
  have heR : (letterFixedCount g : ℝ) + g.support.card = Fintype.card X := by
    exact_mod_cast he
  have hsR : (5 : ℝ) * g.support.card ≤ Fintype.card X := by exact_mod_cast hsupp
  apply (le_div_iff₀ (by exact_mod_cast hcard : (0 : ℝ) < Fintype.card X)).mpr
  linarith

/-- A nonidentity element fixing at least four fifths of the points rules
out every literal diagonal model of a faithful primitive action. -/
theorem no_diagonal_of_four_fifths_fixedPointRatio
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X]
    (hcard : 0 < Fintype.card X) {g : G} (hg : g ≠ 1)
    (hfpr : (4 / 5 : ℝ) ≤ fixedPointRatio (toPerm g : Perm X)) :
    ¬ Nonempty (DiagonalActionModel G X) := by
  rintro ⟨M⟩
  have htwo : (2 / 3 : ℝ) ≤ fixedPointRatio (toPerm g : Perm X) := by linarith
  have hregular := no_regular_normal_of_large_fixedPointRatio hcard hg htwo
  have hb := M.quarter_support hregular hg
  have he := letterFixedCount_add_support (toPerm g : Perm X)
  have hnR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hcard
  have hbR : (Fintype.card X : ℝ) ≤ 4 * (toPerm g : Perm X).support.card := by
    exact_mod_cast hb
  have heR : (letterFixedCount (toPerm g : Perm X) : ℝ) +
      (toPerm g : Perm X).support.card = Fintype.card X := by exact_mod_cast he
  have hfR : (4 / 5 : ℝ) * Fintype.card X ≤ letterFixedCount (toPerm g : Perm X) :=
    (le_div_iff₀ hnR).mp hfpr
  nlinarith

end Primitive

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniform actual exclusion of diagonal root actions. This uses only
the proved small-support construction, faithfulness and primitivity;
it assumes no Matveev, logarithmic-form or classification estimate. -/
theorem exists_no_diagonal_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ¬ Nonempty (Primitive.DiagonalActionModel
        (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) := by
  obtain ⟨N, hN⟩ := exists_smallSupport_all_parameters 5 (by decide)
  refine ⟨max 1 N, ?_⟩
  intro n s hn hs hf hprim
  let : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := hprim
  have hfaith := Gal.galActionHom_injective (H n (s : ℚ)) ℂ
  let : FaithfulSMul (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    ⟨fun {g} {h} he => hfaith (Equiv.ext he)⟩
  obtain ⟨g, hg, hsupp⟩ := hN n s (by omega) hs hf
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  apply Primitive.no_diagonal_of_four_fifths_fixedPointRatio
    (by rw [hcard]; omega) hg
  apply Primitive.four_fifths_le_fixedPointRatio
  · rw [hcard]; omega
  · rw [hcard]; exact hsupp

end Laguerre
