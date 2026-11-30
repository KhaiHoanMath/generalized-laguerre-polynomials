import Laguerre.RungeEffectivePrimitive
import Laguerre.RungeLaguerreSpecializationPoints
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Actual integer primitive equations for the rational parameter field

The primitive-equation theorem is instantiated with the natural maps
`ℤ[T] → ℚ[T] → ℚ(T) → L`. Its output uses the same explicit coefficient
map as rational specialization, so the cover equation specializes to an
integer bivariate equation without changing algebra structures.
-/

noncomputable section
namespace Laguerre.RungeEffective

open Polynomial IntermediateField

attribute [local instance] Polynomial.algebra

theorem polynomialFractionAlgebra_map :
    letI := polynomialFractionAlgebra ℤ ℚ
    algebraMap ℤ[X] (RatFunc ℚ) = integerParameterMap (RatFunc ℚ) := by
  let := polynomialFractionAlgebra ℤ ℚ
  apply RingHom.ext
  intro P
  change algebraMap ℤ[X] (RatFunc ℚ) P =
    algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ))
  exact IsScalarTower.algebraMap_apply ℤ[X] ℚ[X] (RatFunc ℚ) P

/-- The actual integer parameter map into the rational function field
is injective. -/
theorem integerParameterMap_ratFunc_injective :
    Function.Injective (integerParameterMap (RatFunc ℚ)) :=
  (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

/-- A finite separable rational-function extension has an actual monic
integer primitive equation, using the natural integer coefficient map. -/
theorem exists_integer_primitive_equation (L : Type*) [Field L]
    [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] [Algebra.IsSeparable (RatFunc ℚ) L] :
    ∃ (a : L) (F : ℤ[X][X]),
      (integerParameterMap L).IsIntegralElem a ∧
      IntermediateField.adjoin (RatFunc ℚ) {a} = ⊤ ∧
      F.Monic ∧ F.eval₂ (integerParameterMap L) a = 0 ∧
      Irreducible (F.map (integerParameterMap (RatFunc ℚ))) ∧
      F.natDegree = Module.finrank (RatFunc ℚ) L := by
  let := polynomialFractionAlgebra ℤ ℚ
  let := isFractionRing_polynomial_ratFunc ℤ ℚ
  let : Algebra ℤ[X] L :=
    ((algebraMap (RatFunc ℚ) L).comp (algebraMap ℤ[X] (RatFunc ℚ))).toAlgebra
  let : IsScalarTower ℤ[X] (RatFunc ℚ) L := IsScalarTower.of_algebraMap_eq' rfl
  have hmap : algebraMap ℤ[X] L = integerParameterMap L := by
    apply RingHom.ext
    intro P
    change algebraMap (RatFunc ℚ) L (algebraMap ℤ[X] (RatFunc ℚ) P) =
      algebraMap ℚ[X] L (P.map (Int.castRingHom ℚ))
    rw [polynomialFractionAlgebra_map]
    exact (IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) L _).symm
  obtain ⟨a, F, ha, hgen, hmon, hroot, hirr, hdeg⟩ :=
    exists_integral_primitive_equation ℤ[X] (RatFunc ℚ) L
  refine ⟨a, F, ?_, hgen, hmon, ?_, ?_, hdeg⟩
  · change (algebraMap ℤ[X] L).IsIntegralElem a at ha
    rwa [hmap] at ha
  · change F.eval₂ (algebraMap ℤ[X] L) a = 0 at hroot
    rwa [hmap] at hroot
  · rwa [polynomialFractionAlgebra_map] at hirr

/-- Integrality over the explicit integer parameter map implies
integrality over the rational parameter ring. -/
theorem isIntegral_of_integerParameterMap {L : Type*} [CommRing L]
    [Algebra ℚ[X] L] {a : L} (ha : (integerParameterMap L).IsIntegralElem a) :
    IsIntegral ℚ[X] a := by
  let : Algebra ℤ[X] L := (integerParameterMap L).toAlgebra
  exact IsIntegral.map_of_comp_eq (Polynomial.mapRingHom (Int.castRingHom ℚ))
    (RingHom.id L) rfl ha

/-- The primitive generator belongs to the actual rational integral
closure, while retaining its integer equation and integer integrality. -/
theorem exists_integer_primitive_cover (L : Type*) [Field L]
    [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] [Algebra.IsSeparable (RatFunc ℚ) L] :
    ∃ (a : integralClosure ℚ[X] L) (F : ℤ[X][X]),
      (integerParameterMap (integralClosure ℚ[X] L)).IsIntegralElem a ∧
      IntermediateField.adjoin (RatFunc ℚ) {(a : L)} = ⊤ ∧ F.Monic ∧
      F.eval₂ (integerParameterMap (integralClosure ℚ[X] L)) a = 0 ∧
      Irreducible (F.map (integerParameterMap (RatFunc ℚ))) ∧
      F.natDegree = Module.finrank (RatFunc ℚ) L := by
  obtain ⟨a, F, ha, hgen, hmon, hroot, hirr, hdeg⟩ := exists_integer_primitive_equation L
  let b : integralClosure ℚ[X] L := ⟨a, isIntegral_of_integerParameterMap ha⟩
  refine ⟨b, F, ?_, hgen, hmon, ?_, hirr, hdeg⟩
  · apply RingHom.IsIntegralElem.of_map
      (g := (integralClosure ℚ[X] L).val.toRingHom) Subtype.val_injective
    exact ha
  · apply Subtype.val_injective
    change (integralClosure ℚ[X] L).val.toRingHom (F.eval₂
      (integerParameterMap (integralClosure ℚ[X] L)) b) = (0 : L)
    rw [Polynomial.hom_eval₂]
    exact hroot

end Laguerre.RungeEffective
