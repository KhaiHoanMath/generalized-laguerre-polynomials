import Laguerre.PrimitiveSocleStructure
import Laguerre.PrimitiveDiagonalExclusion

/-!
# Actual socle decompositions and proper point-stabilizer projections

The proved high-fixed-point element gives a unique perfect minimal
normal subgroup, decomposed into conjugate nonabelian simple factors.
The diagonal obstruction shows that, at every point, at least one
projection of the point stabilizer onto a factor is proper. This gives
concrete structural data for the remaining primitive classification.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

namespace Primitive

/-- The coordinate projection from the socle to one simple factor. -/
def SimpleSocleData.proj {G : Type*} [Group G] (D : SimpleSocleData G)
    (i : Fin D.rank) : D.normalSubgroup →* D.factor i :=
  (Pi.evalMonoidHom (fun j => D.factor j) i).comp D.coordinates.symm.toMonoidHom

/-- The projection of a point stabilizer onto one simple socle factor. -/
def SimpleSocleData.stabilizerProjection {G X : Type*} [Group G] [MulAction G X]
    (D : SimpleSocleData G) (x : X) (i : Fin D.rank) : Subgroup (D.factor i) :=
  (stabilizer D.normalSubgroup x).map (D.proj i)

/-- Once diagonal models have been excluded, every simple socle
decomposition has a proper stabilizer projection at every point. -/
theorem SimpleSocleData.exists_proper_stabilizerProjection
    {G X : Type*} [Group G] [MulAction G X] (D : SimpleSocleData G)
    (hdiag : ¬ Nonempty (DiagonalActionModel G X)) (x : X) :
    ∃ i, D.stabilizerProjection x i ≠ ⊤ := by
  by_contra! htop
  apply hdiag
  refine ⟨{
    normalSubgroup := D.normalSubgroup
    normal := D.minimal.prop.1
    nontrivial := D.minimal.prop.2
    rank := D.rank
    factor := D.factor
    simple := D.factor_simple
    coordinates := D.coordinates
    point := x
    fullProjection := ?_ }⟩
  intro i t
  have ht : t ∈ D.stabilizerProjection x i := by rw [htop i]; exact Subgroup.mem_top t
  obtain ⟨g, hg, he⟩ := ht
  exact ⟨g, hg, he⟩

/-- A four-fifths fixed-point witness supplies a concrete socle with
nonabelian simple factors and proper stabilizer projections, without
classification. -/
theorem exists_simpleSocleData_of_four_fifths
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X]
    (hcard : 0 < Fintype.card X) {g : G} (hg : g ≠ 1)
    (hfpr : (4 / 5 : ℝ) ≤ fixedPointRatio (toPerm g : Perm X)) :
    ∃ D : SimpleSocleData G, ∀ x : X, ∃ i, D.stabilizerProjection x i ≠ ⊤ := by
  let : Nontrivial G := nontrivial_of_ne g 1 hg
  have htwo : (2 / 3 : ℝ) ≤ fixedPointRatio (toPerm g : Perm X) := by linarith
  obtain ⟨D⟩ := exists_simpleSocleData
    (no_regular_normal_of_large_fixedPointRatio hcard hg htwo)
  exact ⟨D, fun x => D.exists_proper_stabilizerProjection
    (no_diagonal_of_four_fifths_fixedPointRatio hcard hg hfpr) x⟩

end Primitive

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniform structural data for every primitive irreducible positive
integral Laguerre specialization: a unique minimal normal subgroup with
nonabelian simple factors, faithful conjugation, and a proper factor
projection at every root. -/
theorem exists_simple_socle_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ∃ D : Primitive.SimpleSocleData (H n (s : ℚ)).Gal,
        ∀ x : (H n (s : ℚ)).rootSet ℂ, ∃ i, D.stabilizerProjection x i ≠ ⊤ := by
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
  apply Primitive.exists_simpleSocleData_of_four_fifths (by rw [hcard]; omega) hg
  apply Primitive.four_fifths_le_fixedPointRatio
  · rw [hcard]; omega
  · rw [hcard]; exact hsupp

end Laguerre
