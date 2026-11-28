import Laguerre.PrimitiveAlmostSimple
import Laguerre.PrimitiveCommutatorSupport
import Laguerre.PrimitivePrimeOrder

/-!
# Prime-order witnesses inside the simple socle

Triviality of a normal subgroup's centralizer turns any nonidentity
permutation into a nonidentity commutator inside that subgroup, with
at most twice its support. A prime-order power does not enlarge the
support. Applied to the uniform Laguerre support theorem and the proved
rank-one socle reduction, this places the high-fixed-point witness
inside the nonabelian simple socle itself.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical commutatorElement

/-- A nonidentity element of a finite action yields a prime-order
element inside any normal subgroup with trivial centralizer. Only a
factor of two is lost in the support bound. -/
theorem exists_prime_order_in_normal_support_le_twice
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] {N : Subgroup G} [N.Normal]
    (hC : Subgroup.centralizer (N : Set G) = ⊥)
    {g : G} (hg : g ≠ 1) :
    ∃ h ∈ N, ∃ p : ℕ, p.Prime ∧ orderOf h = p ∧ h ≠ 1 ∧
      (toPerm h : Perm X).support.card ≤ 2 * (toPerm g : Perm X).support.card := by
  obtain ⟨t, ht, hcomm⟩ := exists_nontrivial_commutator_of_centralizer_eq_bot hC hg
  have hmem : ⁅g, t⁆ ∈ N :=
    (Subgroup.commutator_le_right (⊤ : Subgroup G) N)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) ht)
  let k : N := ⟨⁅g, t⁆, hmem⟩
  have hk : k ≠ 1 := fun he => hcomm (congrArg Subtype.val he)
  obtain ⟨h, p, hp, horder, hne, hsupp⟩ :=
    exists_prime_order_support_le (G := N) (α := X) hk
  refine ⟨(h : G), h.property, p, hp, ?_, ?_, ?_⟩
  · exact (orderOf_injective N.subtype Subtype.val_injective h).trans horder
  · intro he
    exact hne (Subtype.ext he)
  · exact hsupp.trans (card_support_action_commutator_le_twice (X := X) g t)

end Laguerre.Primitive

namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniform arbitrarily small reciprocal support, with the prime-order
witness lying in the actual nonabelian simple socle. -/
theorem exists_simple_socle_prime_order_smallSupport (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ)^3 / (10 * Real.log n) < (s : ℝ) →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ∃ D : Primitive.SimpleSocleData (H n (s : ℚ)).Gal, D.rank = 1 ∧
        ∃ g ∈ D.normalSubgroup, ∃ p : ℕ, p.Prime ∧ orderOf g = p ∧ g ≠ 1 ∧
          c * (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card ≤ n := by
  obtain ⟨Nr, hr⟩ := exists_rank_one_simple_socle_root_action
  obtain ⟨Ns, hsupp⟩ := exists_smallSupport_all_parameters (2 * c) (by omega)
  refine ⟨max Nr Ns, ?_⟩
  intro n s hn hs hlarge hf hprim
  obtain ⟨D, hD⟩ := hr n s (by omega) hs hlarge hf hprim
  let : D.normalSubgroup.Normal := D.minimal.prop.1
  obtain ⟨g, hg, hgs⟩ := hsupp n s (by omega) hs hf
  obtain ⟨h, hh, p, hp, horder, hne, hsupport⟩ :=
    Primitive.exists_prime_order_in_normal_support_le_twice
      (X := (H n (s : ℚ)).rootSet ℂ) D.centralizer hg
  refine ⟨D, hD, h, hh, p, hp, horder, hne, ?_⟩
  calc
    c * (toPerm h : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card ≤
        c * (2 * (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card) :=
      Nat.mul_le_mul_left c hsupport
    _ = (2 * c) * (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card := by ac_rfl
    _ ≤ n := hgs

end Laguerre
