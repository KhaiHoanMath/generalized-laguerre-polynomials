import Laguerre.RungeLaguerreSpecializationBasic

/-!
# The actual residue splitting field at a positive Laguerre fiber

Reducing the product of the integral generic linear factors proves that
the specialized polynomial splits in the residue field. At a positive
rational parameter, injectivity of root reduction identifies its root
action with that of the decomposition group.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical Pointwise

variable (L : Type*) [Field L] [Algebra (RatFunc ℚ) L]
  [Algebra ℚ[X] L] [IsScalarTower ℚ[X] (RatFunc ℚ) L]
  [Algebra ℚ L] [IsScalarTower ℚ ℚ[X] L]

omit [Algebra ℚ L] [IsScalarTower ℚ ℚ[X] L] in
/-- The generic monic polynomial factors over its actual integral
closure as the product of its integral generic linear factors. -/
theorem generic_laguerre_integral_factorization (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    H n (algebraMap ℚ[X] (integralClosure ℚ[X] L) X) =
      ∏ x : (genericLaguerrePolynomial ℚ n).rootSet L,
        (X - C (integralGenericLaguerreRoot ℚ L n x)) := by
  have hprod : (genericLaguerrePolynomial ℚ n).map (algebraMap (RatFunc ℚ) L) =
      ∏ x : (genericLaguerrePolynomial ℚ n).rootSet L, (X - C (x : L)) := by
    rw [← Finset.prod_subtype (p := fun x ↦ x ∈ (genericLaguerrePolynomial ℚ n).rootSet L)
      (((genericLaguerrePolynomial ℚ n).aroots L).toFinset)
      (by simp [rootSet_def]) (fun x : L ↦ X - C x)]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots (genericLaguerrePolynomial_separable n).map)]
    exact (IsSplittingField.splits L (genericLaguerrePolynomial ℚ n)).eq_prod_roots_of_monic
      ((monic_H n _).map _)
  apply Polynomial.map_injective (algebraMap (integralClosure ℚ[X] L) L)
    (IsIntegralClosure.algebraMap_injective (integralClosure ℚ[X] L) ℚ[X] L)
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_H]
  change H n ((algebraMap (integralClosure ℚ[X] L) L)
      ((algebraMap ℚ[X] (integralClosure ℚ[X] L)) X)) =
    ∏ x : (genericLaguerrePolynomial ℚ n).rootSet L, (X - C (x : L))
  rw [← IsScalarTower.algebraMap_apply ℚ[X] (integralClosure ℚ[X] L) L]
  simpa only [genericLaguerrePolynomial, map_H,
    ← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) L] using hprod

variable (s : ℚ) (Q : Ideal (integralClosure ℚ[X] L))
  [Q.IsPrime] [Q.LiesOver (laguerreParameterPrime s)]

local instance : CharZero ((integralClosure ℚ[X] L) ⧸ Q) :=
  Algebra.charZero_of_charZero ℚ _

local instance : CommSemiring ((integralClosure ℚ[X] L) ⧸ Q) :=
  (Ideal.Quotient.commRing Q).toCommSemiring

omit [Q.IsPrime] in
/-- Reduction of the integral factorization gives a full factorization
of the specialized polynomial in the actual residue field. -/
theorem laguerre_residue_factorization (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    (H n s).map (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q)) =
      ∏ x : (genericLaguerrePolynomial ℚ n).rootSet L,
        (X - C (laguerreReducedRoot L Q n x) : ((integralClosure ℚ[X] L) ⧸ Q)[X]) := by
  have hp := congrArg (Polynomial.map (Ideal.Quotient.mk Q))
    (generic_laguerre_integral_factorization L n)
  rw [Laguerre.map_H (S := (integralClosure ℚ[X] L) ⧸ Q)] at hp
  rw [Polynomial.map_prod (S := (integralClosure ℚ[X] L) ⧸ Q)] at hp
  rw [Laguerre.map_H (S := (integralClosure ℚ[X] L) ⧸ Q)]
  simpa only [laguerreParameter_reduction L s Q,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, laguerreReducedRoot] using hp

omit [Q.IsPrime] in
/-- Every specialization splits in the residue field of the integral
closure of its generic splitting field. -/
theorem laguerre_residue_splits (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    ((H n s).map (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q))).Splits := by
  rw [laguerre_residue_factorization L s Q n]
  apply Splits.prod
  intro x _
  exact Splits.X_sub_C _

/-- An actual generic root reduced into the specialized root set. -/
def laguerreRootReduction (n : ℕ)
    (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    (H n s).rootSet ((integralClosure ℚ[X] L) ⧸ Q) := by
  refine ⟨laguerreReducedRoot L Q n x, (Polynomial.mem_rootSet').mpr ⟨?_, ?_⟩⟩
  · exact ((monic_H n s).map _).ne_zero
  · rw [← Polynomial.eval_map_algebraMap, map_H]
    exact (laguerreReducedRoot_isRoot L s Q n x).eq_zero

/-- The root reduction map is injective in every positive rational
fiber. -/
theorem laguerreRootReduction_injective (hs : 0 < s) (n : ℕ) :
    Function.Injective (laguerreRootReduction L s Q n) := by
  intro x y hxy
  exact laguerreReducedRoot_injective L s Q hs n (congrArg Subtype.val hxy)

/-- At a positive rational parameter the actual generic and specialized
root sets are in bijection by reduction. -/
theorem laguerreRootReduction_bijective (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Function.Bijective (laguerreRootReduction L s Q n) := by
  let : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (laguerreParameterPrime s)
  let : Field ((integralClosure ℚ[X] L) ⧸ Q) := Ideal.Quotient.field Q
  let : Algebra ℚ ((integralClosure ℚ[X] L) ⧸ Q) := Ideal.Quotient.algebra ℚ
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨laguerreRootReduction_injective L s Q hs n, ?_⟩
  have hsep : (H n s).Separable := by
    cases n with
    | zero => simp
    | succ n => exact Effective.separable_H_of_positive n hs
  rw [Polynomial.card_rootSet_eq_natDegree (genericLaguerrePolynomial_separable n)
      (IsSplittingField.splits L (genericLaguerrePolynomial ℚ n)),
    Polynomial.card_rootSet_eq_natDegree hsep (laguerre_residue_splits L s Q n)]
  simp [genericLaguerrePolynomial]

end Laguerre
