import Laguerre.RungeLaguerreSpecialization
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Rational specializations and integral values in the fixed-field cover

At the rational parameter prime `(T-s)`, a prime of residue degree one
is exactly a rational algebra specialization. For an integral parameter,
an element integral over the actual coefficient ring `ℤ[T]` specializes
to an integer. These statements supply the arithmetic input for evaluating
an integral Runge auxiliary function.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical

section ParameterAlgebra

variable (B : Type*) [CommRing B] [Algebra ℚ[X] B] [Algebra ℚ B]
  [IsScalarTower ℚ ℚ[X] B]

/-- A rational algebra specialization sending the parameter to `s`
agrees with ordinary evaluation on every polynomial in the parameter. -/
theorem rational_specialization_polynomial (s : ℚ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = s) (f : ℚ[X]) :
    ψ (algebraMap ℚ[X] B f) = f.eval s := by
  have he : ψ.comp (IsScalarTower.toAlgHom ℚ ℚ[X] B) = aeval s := by
    apply Polynomial.algHom_ext
    simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, aeval_X] using hψ
  exact AlgHom.congr_fun he f

omit [IsScalarTower ℚ ℚ[X] B] in
private theorem parameter_reduction (s : ℚ) (P : Ideal B)
    [P.LiesOver (laguerreParameterPrime s)] :
    Ideal.Quotient.mk P (algebraMap ℚ[X] B X) = algebraMap ℚ (B ⧸ P) s := by
  have hm : algebraMap ℚ[X] B (X - C s) ∈ P :=
    (Ideal.mem_of_liesOver P (laguerreParameterPrime s) _).mp
      (Ideal.mem_span_singleton_self _)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, map_sub, sub_eq_zero] at hz
  rw [hz]
  change algebraMap ℚ[X] (B ⧸ P) (algebraMap ℚ ℚ[X] s) = algebraMap ℚ _ s
  exact (IsScalarTower.algebraMap_apply ℚ ℚ[X] _ s).symm

variable (s : ℚ)

local instance : Field (ℚ[X] ⧸ laguerreParameterPrime s) :=
  Ideal.Quotient.field (laguerreParameterPrime s)

local instance : Algebra ℚ (ℚ[X] ⧸ laguerreParameterPrime s) :=
  Ideal.Quotient.algebra ℚ

private theorem parameter_finrank :
    Module.finrank ℚ (ℚ[X] ⧸ laguerreParameterPrime s) = 1 := by
  exact Module.finrank_of_bijective_algebraMap
    ⟨(algebraMap ℚ (ℚ[X] ⧸ laguerreParameterPrime s)).injective,
      laguerreParameter_algebraMap_surjective s⟩

/-- Degree one above the rational parameter prime is equivalent to an
actual rational algebra specialization of the integral parameter algebra. -/
theorem degreeOne_prime_iff_rational_specialization [Algebra.IsIntegral ℚ[X] B] :
    (∃ P : (laguerreParameterPrime s).primesOver B, P.1.inertiaDeg ℚ[X] = 1) ↔
      ∃ ψ : B →ₐ[ℚ] ℚ, ψ (algebraMap ℚ[X] B X) = s := by
  constructor
  · rintro ⟨P, hP⟩
    let : P.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.1 (laguerreParameterPrime s)
    let : Field (B ⧸ P.1) := Ideal.Quotient.field P.1
    let : Algebra ℚ (B ⧸ P.1) := Ideal.Quotient.algebra ℚ
    have hdeg : Module.finrank (ℚ[X] ⧸ laguerreParameterPrime s) (B ⧸ P.1) = 1 := by
      rwa [Ideal.inertiaDeg_eq_of_isMaximal (laguerreParameterPrime s) P.1] at hP
    have hmul := Module.finrank_mul_finrank ℚ (ℚ[X] ⧸ laguerreParameterPrime s) (B ⧸ P.1)
    have hdim : Module.finrank ℚ (B ⧸ P.1) = 1 := by
      simpa only [parameter_finrank s, hdeg, one_mul] using hmul.symm
    let e : ℚ ≃ₐ[ℚ] (B ⧸ P.1) := AlgEquiv.ofBijective (Algebra.ofId ℚ (B ⧸ P.1))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim)
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℚ P.1), ?_⟩
    change e.symm (Ideal.Quotient.mk P.1 (algebraMap ℚ[X] B X)) = s
    rw [parameter_reduction B s P.1]
    exact e.symm.commutes s
  · rintro ⟨ψ, hψ⟩
    have hsurj : Function.Surjective ψ := fun q ↦ ⟨algebraMap ℚ B q, ψ.commutes q⟩
    let P : Ideal B := RingHom.ker ψ
    let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hsurj
    let : P.LiesOver (laguerreParameterPrime s) := ⟨by
      ext f
      rw [mem_laguerreParameterPrime]
      change f.eval s = 0 ↔ ψ (algebraMap ℚ[X] B f) = 0
      rw [rational_specialization_polynomial B s ψ hψ]⟩
    let : Field (B ⧸ P) := Ideal.Quotient.field P
    let : Algebra ℚ (B ⧸ P) := Ideal.Quotient.algebra ℚ
    let e : (B ⧸ P) ≃ₐ[ℚ] ℚ := Ideal.quotientKerAlgEquivOfSurjective hsurj
    have hdim : Module.finrank ℚ (B ⧸ P) = 1 := by
      simpa using e.toLinearEquiv.finrank_eq
    refine ⟨⟨P, inferInstance, inferInstance⟩, ?_⟩
    rw [Ideal.inertiaDeg_eq_of_isMaximal (laguerreParameterPrime s) P]
    have hmul := Module.finrank_mul_finrank ℚ (ℚ[X] ⧸ laguerreParameterPrime s) (B ⧸ P)
    simpa only [parameter_finrank s, one_mul, hdim] using hmul

omit [IsScalarTower ℚ ℚ[X] B]

/-- The actual integer coefficient map `ℤ[T] → ℚ[T] → B`. -/
def integerParameterMap : ℤ[X] →+* B :=
  (algebraMap ℚ[X] B).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- On the actual integer parameter ring, rational specialization is
ordinary integer evaluation followed by the inclusion `ℤ → ℚ`. -/
theorem rational_specialization_integerParameterMap (t : ℤ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = t) :
    ψ.toRingHom.comp (integerParameterMap B) =
      (Int.castRingHom ℚ).comp (Polynomial.evalRingHom t) := by
  apply Polynomial.ringHom_ext
  · intro z
    simp
  · change ψ (integerParameterMap B X) = (((X : ℤ[X]).eval t : ℤ) : ℚ)
    rw [Polynomial.eval_X]
    simpa only [integerParameterMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X] using hψ

/-- At an integral parameter, a rational specialization takes every
element integral over `ℤ[T]` to an integer. -/
theorem rational_specialization_integral_value (t : ℤ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = t) (b : B)
    (hb : (integerParameterMap B).IsIntegralElem b) :
    ∃ y : ℤ, ψ b = y := by
  let : Algebra ℤ[X] B := (integerParameterMap B).toAlgebra
  have he : (algebraMap ℤ ℚ).comp (Polynomial.evalRingHom t) =
      ψ.toRingHom.comp (algebraMap ℤ[X] B) :=
    (rational_specialization_integerParameterMap B t ψ hψ).symm
  have hi : IsIntegral ℤ (ψ b) :=
    IsIntegral.map_of_comp_eq (Polynomial.evalRingHom t) ψ.toRingHom he hb
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨y, hy.symm⟩

/-- Evaluation of any integer bivariate polynomial commutes with the
rational specialization and its integral point coordinates. -/
theorem rational_specialization_evalEval (t y : ℤ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = t) (b : B) (hb : ψ b = y)
    (F : ℤ[X][X]) :
    ψ (F.eval₂ (integerParameterMap B) b) = ((F.evalEval t y : ℤ) : ℚ) := by
  have he : ψ.toRingHom.comp (Polynomial.eval₂RingHom (integerParameterMap B) b) =
      (Int.castRingHom ℚ).comp (Polynomial.evalEvalRingHom t y) := by
    apply Polynomial.ringHom_ext
    · intro f
      simpa using RingHom.congr_fun (rational_specialization_integerParameterMap B t ψ hψ) f
    · simpa using hb
  exact RingHom.congr_fun he F

/-- An actual annihilating equation over `ℤ[T]` specializes to its
integer bivariate equation. -/
theorem rational_specialization_evalEval_eq_zero (t y : ℤ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = t) (b : B) (hb : ψ b = y)
    (F : ℤ[X][X]) (hF : F.eval₂ (integerParameterMap B) b = 0) :
    F.evalEval t y = 0 := by
  have he := rational_specialization_evalEval B t y ψ hψ b hb F
  rw [hF, map_zero] at he
  exact_mod_cast he.symm

/-- A fixed-field element integral over `ℤ[T]`, together with any of
its integer polynomial equations, yields the actual integral point
needed to evaluate a Runge auxiliary function. -/
theorem rational_specialization_exists_integral_point (t : ℤ) (ψ : B →ₐ[ℚ] ℚ)
    (hψ : ψ (algebraMap ℚ[X] B X) = t) (b : B)
    (hb : (integerParameterMap B).IsIntegralElem b)
    (F : ℤ[X][X]) (hF : F.eval₂ (integerParameterMap B) b = 0) :
    ∃ y : ℤ, ψ b = y ∧ F.evalEval t y = 0 := by
  obtain ⟨y, hy⟩ := rational_specialization_integral_value B t ψ hψ b hb
  exact ⟨y, hy, rational_specialization_evalEval_eq_zero B t y ψ hψ b hy F hF⟩

end ParameterAlgebra

/-- The fixed-field cover has a rational specialization at `T=s`
exactly when the actual specialized Galois image lies in a conjugate of
its defining generic subgroup. -/
theorem laguerre_canonical_rationalSpecialization_iff_specialized_containment
    (n : ℕ) (s : ℚ) (hs : 0 < s)
    (U : Subgroup Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ)) :
    (∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
      ψ (algebraMap ℚ[X] (integralClosure ℚ[X] (IntermediateField.fixedField U)) X) = s) ↔
      ∃ g : Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ),
        (laguerreCanonicalSpecializationEmbedding n s hs).range ≤
          U.map (MulAut.conj g).toMonoidHom :=
  (degreeOne_prime_iff_rational_specialization
    (integralClosure ℚ[X] (IntermediateField.fixedField U)) s).symm.trans
    (laguerre_canonical_degreeOne_iff_specialized_containment n s hs U)

end Laguerre
