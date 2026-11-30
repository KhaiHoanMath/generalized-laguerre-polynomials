import Laguerre.RungeArithmeticSpecialization

/-!
# Arithmetic prime fibers in the actual fixed field

The fixed subalgebra of the integral closure of `A` in `L` is canonically
isomorphic to the integral closure of `A` in the actual intermediate fixed
field `Lᴴ`. We transport prime ideals and residue degrees across this
isomorphism. Consequently the decomposition-orbit correspondence and the
unramified degree-one criterion apply directly to that intermediate field's
integral closure.

This is an algebraic identification. No assertion about a projective curve,
an effective height bound, or a computed exceptional set is made here.
-/

namespace Laguerre.Effective

open MulAction
open scoped Pointwise

section Transport

variable (A C R : Type*) [CommRing A] [CommRing C] [CommRing R]
  [Algebra A C] [Algebra A R]

/-- An algebra isomorphism transports the entire arithmetic prime fiber. -/
def primesOverEquivOfAlgEquiv (p : Ideal A) (e : C ≃ₐ[A] R) :
    p.primesOver C ≃ p.primesOver R where
  toFun P := ⟨P.1.comap e.symm.toRingHom, inferInstance,
    Ideal.LiesOver.of_eq_comap p e.symm rfl⟩
  invFun P := ⟨P.1.comap e.toRingHom, inferInstance,
    Ideal.LiesOver.of_eq_comap p e rfl⟩
  left_inv P := by
    apply Subtype.ext
    ext x
    change e.symm (e x) ∈ P.1 ↔ x ∈ P.1
    rw [e.symm_apply_apply]
  right_inv P := by
    apply Subtype.ext
    ext x
    change e (e.symm x) ∈ P.1 ↔ x ∈ P.1
    rw [e.apply_symm_apply]

/-- Transport by an algebra isomorphism preserves the residue degree. -/
theorem inertiaDeg_primesOverEquivOfAlgEquiv (p : Ideal A) (e : C ≃ₐ[A] R)
    (P : p.primesOver C) :
    (primesOverEquivOfAlgEquiv A C R p e P).1.inertiaDeg A = P.1.inertiaDeg A := by
  have : p.IsPrime := Ideal.isPrime_of_liesOver P.1 p
  let P' := primesOverEquivOfAlgEquiv A C R p e P
  let := Localization.AtPrime.algebraOfLiesOver p P.1
  let := Localization.AtPrime.algebraOfLiesOver p P'.1
  change P'.1.inertiaDeg A = P.1.inertiaDeg A
  rw [Ideal.inertiaDeg_eq p P'.1, Ideal.inertiaDeg_eq p P.1]
  exact (Ideal.residueFieldAlgEquiv' p P'.1 P.1 e.symm rfl).toLinearEquiv.finrank_eq

end Transport

section FixedIntegralClosure

variable (A K L : Type*) [CommRing A] [Field K] [Field L]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  (H : Subgroup Gal(L/K))

local instance : IsScalarTower A (IntermediateField.fixedField H) L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Taking the integral closure and taking a fixed field commute, as an
isomorphism of actual `A`-algebras. -/
noncomputable def fixedIntegralClosureEquiv :
    FixedPoints.subalgebra A (integralClosure A L) H ≃ₐ[A]
      integralClosure A (IntermediateField.fixedField H) where
  toFun x := by
    let y : IntermediateField.fixedField H :=
      ⟨x.1.1, fun h ↦ congrArg Subtype.val (x.2 h)⟩
    refine ⟨y, ?_⟩
    apply (isIntegral_algebraMap_iff
      (algebraMap (IntermediateField.fixedField H) L).injective).mp
    exact x.1.2
  invFun x :=
    ⟨⟨(x.1 : L), x.2.algebraMap⟩, fun h ↦ Subtype.ext (x.1.2 h)⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  map_mul' x y := by apply Subtype.ext; apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; apply Subtype.ext; rfl
  commutes' x := by apply Subtype.ext; apply Subtype.ext; rfl

end FixedIntegralClosure

section ArithmeticFibers

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (H : Subgroup Gal(L/K)) (p : Ideal A) (Q : Ideal (integralClosure A L))
  [Q.IsPrime] [Q.LiesOver p]

/-- The primes of the integral closure in the actual intermediate fixed
field are parametrized by decomposition-group orbits on `Gal(L/K) / H`. -/
noncomputable def fixedFieldPrimesEquivDecompositionOrbits :
    p.primesOver (integralClosure A (IntermediateField.fixedField H)) ≃
      orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H) :=
  (primesOverEquivOfAlgEquiv A _ _ p (fixedIntegralClosureEquiv A K L H)).symm.trans
    (integralClosurePrimesEquivDecompositionOrbits A K L H p Q)

/-- Exact arithmetic prime-fiber cardinality in the actual intermediate
fixed field. -/
theorem card_primesOver_fixedField_eq_orbits :
    Nat.card (p.primesOver (integralClosure A (IntermediateField.fixedField H))) =
      Nat.card (orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H)) :=
  Nat.card_congr (fixedFieldPrimesEquivDecompositionOrbits A K L H p Q)

/-- The degree-one criterion in the actual fixed field, with all algebraic
models and the residue-degree comparison constructed in the proof. -/
theorem fixedField_exists_degreeOne_prime_iff_fixed_coset [Algebra ℚ A]
    (hI : Q.inertia Gal(L/K) = ⊥) :
    (∃ P : p.primesOver (integralClosure A (IntermediateField.fixedField H)),
      P.1.inertiaDeg A = 1) ↔
    ∃ x : Gal(L/K) ⧸ H, ∀ d : stabilizer Gal(L/K) Q, d • x = x := by
  let C := FixedPoints.subalgebra A (integralClosure A L) H
  let R := integralClosure A (IntermediateField.fixedField H)
  let e := fixedIntegralClosureEquiv A K L H
  let eP := primesOverEquivOfAlgEquiv A C R p e
  have hdeg (P : p.primesOver C) : (eP P).1.inertiaDeg A = P.1.inertiaDeg A :=
    inertiaDeg_primesOverEquivOfAlgEquiv A C R p e P
  have hex : (∃ P : p.primesOver R, P.1.inertiaDeg A = 1) ↔
      (∃ P : p.primesOver C, P.1.inertiaDeg A = 1) := by
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨eP.symm P, ?_⟩
      have h := hdeg (eP.symm P)
      rw [eP.apply_symm_apply] at h
      exact h.symm.trans hP
    · rintro ⟨P, hP⟩
      exact ⟨eP P, (hdeg P).trans hP⟩
  exact hex.trans (integralClosure_exists_degreeOne_prime_iff_fixed_coset A K L H p Q hI)

end ArithmeticFibers

end Laguerre.Effective
