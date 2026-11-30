import Laguerre.RungeLaguerreInfinityLaurent
import Laguerre.HermiteLaurentRoots
import Laguerre.HermiteFormalReflection
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The actual roots at the ramified infinity parameter

The simple Hermite fiber supplies every formal Laguerre root at `S=v⁻²`.
Reflection of the Laurent parameter exchanges the roots with opposite
Hermite constant terms. Its permutation has exactly `n/2` two-cycles;
the number of fixed roots is `n%2`.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries Classical

def limitingPolynomial (n : ℕ) : ℂ[X] :=
  (Hermite.hermite n).map (Int.castRingHom ℂ)

abbrev Nodes (n : ℕ) := (limitingPolynomial n).rootSet ℂ

theorem limitingPolynomial_monic (n : ℕ) : (limitingPolynomial n).Monic :=
  (Hermite.hermite_monic_and_degree n).1.map _

theorem limitingPolynomial_degree (n : ℕ) : (limitingPolynomial n).natDegree = n := by
  rw [limitingPolynomial, (Hermite.hermite_monic_and_degree n).1.natDegree_map]
  exact (Hermite.hermite_monic_and_degree n).2

theorem limitingPolynomial_separable (n : ℕ) : (limitingPolynomial n).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ
    (limitingPolynomial n) (limitingPolynomial n).derivative).mpr
  intro z
  by_cases hz : aeval z (Hermite.hermite n) = 0
  · right
    simpa [limitingPolynomial, derivative_map, ← algebraMap_int_eq, aeval_def] using
      Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz
  · left
    simpa [limitingPolynomial, ← algebraMap_int_eq, aeval_def] using hz

theorem mem_nodes_iff (n : ℕ) (z : ℂ) :
    z ∈ Nodes n ↔ aeval z (Hermite.hermite n) = 0 := by
  rw [Polynomial.mem_rootSet_of_ne (limitingPolynomial_monic n).ne_zero]
  simp [limitingPolynomial, ← algebraMap_int_eq]

theorem card_nodes (n : ℕ) : Fintype.card (Nodes n) = n := by
  rw [Polynomial.card_rootSet_eq_natDegree (limitingPolynomial_separable n)
    (IsAlgClosed.splits _), limitingPolynomial_degree]

def opposite (n : ℕ) : Equiv.Perm (Nodes n) where
  toFun z := ⟨-z.val, (mem_nodes_iff n _).mpr (by
    change Hermite.hermiteValue (-z.val) n = 0
    rw [Hermite.hermiteValue_neg]
    exact mul_eq_zero_of_right _ ((mem_nodes_iff n _).mp z.property))⟩
  invFun z := ⟨-z.val, (mem_nodes_iff n _).mpr (by
    change Hermite.hermiteValue (-z.val) n = 0
    rw [Hermite.hermiteValue_neg]
    exact mul_eq_zero_of_right _ ((mem_nodes_iff n _).mp z.property))⟩
  left_inv z := Subtype.ext (neg_neg z.val)
  right_inv z := Subtype.ext (neg_neg z.val)

@[simp] theorem opposite_val {n : ℕ} (z : Nodes n) :
    (opposite n z).val = -z.val := rfl

theorem opposite_sq (n : ℕ) : opposite n ^ 2 = 1 := by
  ext z
  change -(-z.val) = z.val
  simp

theorem opposite_fixed_card_le_one (n : ℕ) :
    Fintype.card (Function.fixedPoints (opposite n)) ≤ 1 := by
  have hz (x : Function.fixedPoints (opposite n)) : x.val.val = 0 := by
    have h := congrArg Subtype.val x.property
    exact CharZero.neg_eq_self_iff.mp h
  let : Subsingleton (Function.fixedPoints (opposite n)) :=
    ⟨fun x y => Subtype.ext (Subtype.ext ((hz x).trans (hz y).symm))⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

/-- The cycle type is proved from the actual opposite-root involution. -/
theorem opposite_cycleType (n : ℕ) :
    (opposite n).cycleType = Multiset.replicate (n / 2) 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one (opposite_sq n)
  have hsum := (opposite n).sum_cycleType_le
  have hfix := opposite_fixed_card_le_one n
  rw [(opposite n).card_fixedPoints, card_nodes, ht] at hfix
  rw [card_nodes, ht] at hsum
  simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hfix hsum
  have hc : (opposite n).cycleType.card = n / 2 := by omega
  simpa only [hc] using ht

theorem opposite_fixed_card (n : ℕ) :
    Fintype.card (Function.fixedPoints (opposite n)) = n % 2 := by
  rw [(opposite n).card_fixedPoints, card_nodes, opposite_cycleType]
  simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  omega

/-- An actual analytic Hermite branch, chosen through the specified root. -/
def branch {n : ℕ} (hn : 0 < n) (z : Nodes n) : HermiteDiskBranch n z.val :=
  Classical.choice (exists_hermiteDiskBranch hn ((mem_nodes_iff n z.val).mp z.property))

def laurentRoot {n : ℕ} (hn : 0 < n) (z : Nodes n) : ℂ⸨X⸩ :=
  hermiteLaurentRoot (branch hn z).formalSeries

theorem laurentRoot_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (laurentRoot hn) := by
  intro z w h
  apply Subtype.ext
  have hh := congrArg PowerSeries.constantCoeff (hermiteLaurentRoot_injective h)
  simpa only [HermiteDiskBranch.constantCoeff_formalSeries] using hh

theorem laurentRoot_isRoot {n : ℕ} (hn : 0 < n) (z : Nodes n) :
    (H n (HahnSeries.single (-2 : ℤ) (1 : ℂ))).IsRoot (laurentRoot hn z) :=
  hermiteLaurentRoot_eval_H n _ (branch hn z).eval_formalPolynomial

theorem reflection_laurentRoot {n : ℕ} (hn : 0 < n) (z : Nodes n) :
    reflection ℂ (laurentRoot hn z) = laurentRoot hn (opposite n z) := by
  have ho := (branch hn z).opposite_formalSeries hn (branch hn (opposite n z))
  simp only [laurentRoot, hermiteLaurentRoot, map_sub, map_mul, reflection_coe,
    reflection_single_neg_one, reflection_single_neg_two]
  erw [ho, map_neg]
  ring

def nodesEquivFin (n : ℕ) : Nodes n ≃ Fin n := Fintype.equivFinOfCardEq (card_nodes n)

/-- A complete factorization into the actual Laurent roots. -/
theorem laurent_factorization {n : ℕ} (hn : 0 < n) :
    H n (HahnSeries.single (-2 : ℤ) (1 : ℂ)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C
        (laurentRoot hn ((nodesEquivFin n).symm i))) := by
  exact monic_eq_prod_X_sub_C_of_injective _ (monic_H _ _) (natDegree_H _ _)
    _ ((laurentRoot_injective hn).comp (nodesEquivFin n).symm.injective)
    (fun i => laurentRoot_isRoot hn _)

theorem laurent_splits {n : ℕ} (hn : 0 < n) :
    (H n (HahnSeries.single (-2 : ℤ) (1 : ℂ))).Splits := by
  rw [laurent_factorization hn]
  exact Polynomial.Splits.prod (fun _ _ => Polynomial.Splits.X_sub_C _)

end Laguerre.RungeInfinity
