import Laguerre.PrimitiveAbelianNormal
import Laguerre.PrimitivePrimeOrder

/-!
# Excluding regular and solvable normal subgroups

Every nonidentity element in a faithful action with a regular normal
subgroup fixes at most one half of the domain. A prime-order element in
a primitive action with a nontrivial solvable normal subgroup fixes at
most `1/p`, which is strictly below the Burness--Guralnick threshold.

The uniform small-support theorem therefore excludes all regular normal
subgroups in the actual irreducible Laguerre root actions. If the root
action is also primitive, every solvable normal subgroup is trivial.
These conclusions are unconditional and do not use finite-group
classification.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

namespace Primitive

variable {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
  [MulAction G X] [FaithfulSMul G X]

/-- The one-half bound in the standard faithful-action formulation. -/
theorem twice_fixedCount_le_of_regular_normal
    {N : Subgroup G} [N.Normal] (hN : IsRegularSubgroup (X := X) N)
    {g : G} (hg : g ≠ 1) :
    2 * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
  apply twice_letterFixedCount_le_of_regular_normal hN
  intro he
  apply hg
  apply MulAction.toPerm_injective (β := X)
  exact he.trans (map_one (toPermHom G X)).symm

/-- Prime reciprocal is strictly smaller than the classification
threshold, including the prime two. -/
theorem inverse_prime_lt_inverse_sqrt_add_one {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) < 1 / Real.sqrt ((p : ℝ) + 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hspos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  apply one_div_lt_one_div_of_lt hspos
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  nlinarith

/-- The affine fixed-point bound in a faithful primitive action with a
nontrivial solvable normal subgroup. -/
theorem fixedPointRatio_le_inverse_prime_of_solvable_normal
    [IsPreprimitive G X] (hcard : 0 < Fintype.card X)
    {R : Subgroup G} [R.Normal] [Group.IsSolvable R] (hR : R ≠ ⊥)
    {g : G} {p : ℕ} (hp : p.Prime)
    (horder : orderOf (toPerm g : Perm X) = p) :
    fixedPointRatio (toPerm g : Perm X) ≤ 1 / (p : ℝ) := by
  have horderG : orderOf g = p :=
    (orderOf_injective (toPermHom G X) MulAction.toPerm_injective g).symm.trans horder
  have hpow : g ^ p = 1 := by rw [← horderG]; exact pow_orderOf_eq_one g
  have hg : g ≠ 1 := by
    intro he
    have ho := orderOf_eq_one_iff.mpr he
    rw [horderG] at ho
    exact hp.ne_one ho
  have hb := prime_mul_letterFixedCount_le_of_solvable_normal
    (X := X) MulAction.toPerm_injective hR hp hpow hg
  unfold fixedPointRatio
  apply (div_le_div_iff₀ (by exact_mod_cast hcard) (by exact_mod_cast hp.pos)).mpr
  have hr : (p : ℝ) * letterFixedCount (toPerm g : Perm X) ≤ Fintype.card X := by
    exact_mod_cast hb
  nlinarith

/-- The full prime-order threshold is impossible in the affine case.
This discharges that branch of Burness--Guralnick by an elementary proof. -/
theorem fixedPointRatio_lt_classification_threshold_of_solvable_normal
    [IsPreprimitive G X] (hcard : 0 < Fintype.card X)
    {R : Subgroup G} [R.Normal] [Group.IsSolvable R] (hR : R ≠ ⊥)
    {g : G} {p : ℕ} (hp : p.Prime)
    (horder : orderOf (toPerm g : Perm X) = p) :
    fixedPointRatio (toPerm g : Perm X) < 1 / Real.sqrt ((p : ℝ) + 1) :=
  (fixedPointRatio_le_inverse_prime_of_solvable_normal hcard hR hp horder).trans_lt
    (inverse_prime_lt_inverse_sqrt_add_one hp)

end Primitive

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- For all sufficiently large degrees and every positive integral
parameter, the actual irreducible Laguerre root action has no regular
normal subgroup. Primitivity is not needed for this exclusion. -/
theorem exists_no_regular_normal_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      ∀ R : Subgroup (H n (s : ℚ)).Gal, R.Normal →
        ¬ Primitive.IsRegularSubgroup (X := (H n (s : ℚ)).rootSet ℂ) R := by
  obtain ⟨N, hN⟩ := exists_smallSupport_all_parameters 3 (by decide)
  refine ⟨max N 1, ?_⟩
  intro n s hn hs hf R hR hreg
  let : R.Normal := hR
  have hfaith := Gal.galActionHom_injective (H n (s : ℚ)) ℂ
  let : FaithfulSMul (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) :=
    ⟨fun {g} {h} he => hfaith (Equiv.ext he)⟩
  obtain ⟨g, hg, hsupport⟩ := hN n s (by omega) hs hf
  have hfixed := Primitive.twice_fixedCount_le_of_regular_normal hreg hg
  have hsum := Primitive.letterFixedCount_add_support
    (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ))
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  rw [hcard] at hfixed hsum
  omega

/-- The solvable radical of a sufficiently large primitive irreducible
Laguerre Galois group is trivial, stated directly for every solvable
normal subgroup. No classification hypothesis occurs. -/
theorem exists_solvable_normal_eq_bot_of_primitive_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ∀ R : Subgroup (H n (s : ℚ)).Gal, R.Normal → Group.IsSolvable R → R = ⊥ := by
  obtain ⟨N, hN⟩ := exists_no_regular_normal_root_action
  refine ⟨N, ?_⟩
  intro n s hn hs hf hprim R hR hsolv
  let : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := hprim
  let : R.Normal := hR
  let : Group.IsSolvable R := hsolv
  by_contra hRne
  obtain ⟨K, _, hKnorm, _, hKreg⟩ :=
    Primitive.exists_abelian_regular_normal_of_solvable
      (X := (H n (s : ℚ)).rootSet ℂ)
      (Gal.galActionHom_injective (H n (s : ℚ)) ℂ) hRne
  exact hN n s hn hs hf K hKnorm hKreg

end Laguerre
