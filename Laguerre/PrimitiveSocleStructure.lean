import Laguerre.PrimitiveCentralizer
import Laguerre.PrimitiveSimpleFactors
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# The unique socle and its nonabelian simple factors

For a finite faithful primitive group without a regular normal subgroup,
the elementary minimal-normal decomposition gives a unique perfect
minimal normal subgroup. Its factors are conjugate nonabelian finite
simple groups, and conjugation embeds the whole group into its
automorphism group. All assertions here are proved, independently of
the classification of finite simple groups.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical

/-- A concrete simple-factor decomposition of the unique minimal normal
subgroup, together with the faithful conjugation representation. -/
structure SimpleSocleData (G : Type*) [Group G] where
  normalSubgroup : Subgroup G
  minimal : IsMinimalNormal normalSubgroup
  unique : ∀ M : Subgroup G, IsMinimalNormal M → M = normalSubgroup
  perfect : Group.IsPerfect normalSubgroup
  centralizer : Subgroup.centralizer (normalSubgroup : Set G) = ⊥
  rank : ℕ
  rank_pos : 1 ≤ rank
  factor : Fin rank → Subgroup G
  factor_le : ∀ i, factor i ≤ normalSubgroup
  factor_simple : ∀ i, IsSimpleGroup (factor i)
  factor_perfect : ∀ i, Group.IsPerfect (factor i)
  factor_conjugate : ∀ i j, ∃ g : G,
    factor j = SimpleFactorsProof.conjugate (factor i) g
  factor_normal : ∀ i, ((factor i).subgroupOf normalSubgroup).Normal
  coordinates : ((i : Fin rank) → factor i) ≃* normalSubgroup
  coordinate_single : ∀ (i : Fin rank) (x : (j : Fin rank) → factor j),
    (∀ j, j ≠ i → x j = 1) → (coordinates x : G) = x i

/-- Every finite faithful primitive group without a regular normal
subgroup has the concrete simple socle data above. -/
theorem exists_simpleSocleData
    {G X : Type*} [Group G] [Finite G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X]
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R) :
    Nonempty (SimpleSocleData G) := by
  obtain ⟨N, hN, huniq⟩ := exists_unique_minimalNormal_of_no_regular_normal hregular
  let : N.Normal := hN.prop.1
  have hperf := minimalNormal_isPerfect_of_no_regular_normal hregular hN
  let : Group.IsPerfect N := hperf
  have hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
    intro M hMn hMN
    by_cases hM : M = ⊥
    · exact Or.inl hM
    · exact Or.inr (hN.eq_of_le ⟨hMn, hM⟩ hMN)
  obtain ⟨r, S, hr, hSN, hsimple, hconj, hnorm, e, he⟩ :=
    SimpleFactorsProof.minimal_normal_simple_factors hN.prop.1 hN.prop.2 hmin
  have hSperf : ∀ i, Group.IsPerfect (S i) := by
    intro i
    let π : N →* S i := (Pi.evalMonoidHom (fun j => S j) i).comp e.symm.toMonoidHom
    apply Group.IsPerfect.ofSurjective (f := π)
    intro t
    refine ⟨e (Pi.mulSingle i t), ?_⟩
    simp [π]
  exact ⟨{
    normalSubgroup := N
    minimal := hN
    unique := huniq
    perfect := hperf
    centralizer := centralizer_eq_bot_of_no_regular_normal hregular hN.prop.2
    rank := r
    rank_pos := hr
    factor := S
    factor_le := hSN
    factor_simple := hsimple
    factor_perfect := hSperf
    factor_conjugate := hconj
    factor_normal := hnorm
    coordinates := e
    coordinate_single := he }⟩

/-- Each socle factor is nonabelian, a conclusion obtained from
perfectness rather than assumed as additional classification input. -/
theorem SimpleSocleData.factor_nonabelian {G : Type*} [Group G]
    (D : SimpleSocleData G) (i : Fin D.rank) : ¬ IsMulCommutative (D.factor i) := by
  let : IsSimpleGroup (D.factor i) := D.factor_simple i
  let : Group.IsPerfect (D.factor i) := D.factor_perfect i
  exact Group.IsPerfect.not_isMulCommutative _

/-- Conjugation on the socle is faithful. -/
theorem SimpleSocleData.conjugation_injective {G : Type*} [Group G]
    (D : SimpleSocleData G) :
    letI : D.normalSubgroup.Normal := D.minimal.prop.1
    Function.Injective (MulAut.conjNormal : G →* MulAut D.normalSubgroup) := by
  let : D.normalSubgroup.Normal := D.minimal.prop.1
  rw [← MonoidHom.ker_eq_bot_iff, conjNormal_ker_eq_centralizer]
  exact D.centralizer

/-- If the socle decomposition has only one factor, the socle itself is
simple. This is the almost-simple branch of the structural reduction. -/
theorem SimpleSocleData.normalSubgroup_isSimple_of_rank_eq_one
    {G : Type*} [Group G] (D : SimpleSocleData G) (hr : D.rank = 1) :
    IsSimpleGroup D.normalSubgroup := by
  let : Unique (Fin D.rank) := by rw [hr]; infer_instance
  let : IsSimpleGroup (D.factor (default : Fin D.rank)) := D.factor_simple _
  exact (D.coordinates.symm.trans (MulEquiv.piUnique (fun i => D.factor i))).isSimpleGroup

/-- The conjugation image contains every inner automorphism of the
socle. Together with injectivity and a rank-one decomposition this gives
the literal embedding between the inner and full automorphism groups. -/
theorem SimpleSocleData.inner_le_conjugation_range {G : Type*} [Group G]
    (D : SimpleSocleData G) :
    letI : D.normalSubgroup.Normal := D.minimal.prop.1
    (MulAut.conj : D.normalSubgroup →* MulAut D.normalSubgroup).range ≤
      (MulAut.conjNormal : G →* MulAut D.normalSubgroup).range := by
  let : D.normalSubgroup.Normal := D.minimal.prop.1
  rintro _ ⟨n, rfl⟩
  refine ⟨(n : G), ?_⟩
  apply MulEquiv.ext
  intro t
  apply Subtype.ext
  rfl

end Laguerre.Primitive
