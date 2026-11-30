import Laguerre.RungeEffectiveLocalJets
import Laguerre.RungeEffectiveCover
import Laguerre.RungeLaguerreInfinityLocal
import Laguerre.RungeLaguerreInfinityFixed
import Mathlib.RingTheory.Localization.AsSubring

/-!
# A Runge auxiliary at every actual fixed-field infinity prime

The local dimension inequality is obtained from the proved multiple-prime
theorem for the Laguerre fixed fields. The intrinsic local construction
then supplies an integer polynomial of smaller degree whose value has a
zero at the chosen arithmetic infinity prime. The prime is arbitrary,
so the construction applies to every conjugate branch.
-/

noncomputable section
namespace Laguerre.RungeEffective

open Polynomial IntermediateField RungeInfinity IsLocalRing
open scoped Classical

attribute [local instance] fixedInfinityClosure_isDedekindDomain
  fixedInfinityClosure_isFractionRing fixedInfinityLocal_isDiscreteValuationRing

local instance : Algebra ℚ Base := RatFunc.instAlgebraOfPolynomial ℚ ℚ

variable {n : ℕ} (H : Subgroup (Gal(GenericField n / Base)))
  (P : inverseParameterPrime.primesOver (FixedInfinityClosure H))

local instance : SMul InfinityRing (FixedInfinityClosure H) :=
  (FixedInfinityClosure H).algebra.toSMul
local instance : Algebra (FixedInfinityClosure H) (FixedInfinityClosure H) := Algebra.id _
local instance : Algebra ℚ (IntermediateField.fixedField H) :=
  (IntermediateField.fixedField H).toSubalgebra.algebra'
local instance : Algebra ℚ (FixedInfinityClosure H) := (FixedInfinityClosure H).algebra'
local instance : SMul ℚ (FixedInfinityClosure H) :=
  (inferInstance : Algebra ℚ (FixedInfinityClosure H)).toSMul
local instance : Algebra (FixedInfinityClosure H) (Localization.AtPrime P.val) :=
  OreLocalization.instAlgebra
local instance : Algebra ℚ (Localization.AtPrime P.val) := OreLocalization.instAlgebra
local instance : Algebra InfinityRing (Localization.AtPrime P.val) := OreLocalization.instAlgebra
local instance : SMul (FixedInfinityClosure H) (Localization.AtPrime P.val) :=
  (inferInstance : Algebra (FixedInfinityClosure H) (Localization.AtPrime P.val)).toSMul
local instance : SMul (FixedInfinityClosure H) (IntermediateField.fixedField H) :=
  (inferInstance : Algebra (FixedInfinityClosure H) (IntermediateField.fixedField H)).toSMul

/-- The canonical inclusion of the actual local ring into its fixed field. -/
def fixedInfinityLocalToField : Localization.AtPrime P.val →ₐ[FixedInfinityClosure H]
    IntermediateField.fixedField H :=
  Localization.mapToFractionRing (IntermediateField.fixedField H) P.val.primeCompl
    (Localization.AtPrime P.val) P.val.primeCompl_le_nonZeroDivisors

theorem fixedInfinityLocalToField_parameter :
    fixedInfinityLocalToField H P
        (algebraMap InfinityRing (Localization.AtPrime P.val) inverseParameterElement) =
      algebraMap Base (IntermediateField.fixedField H) inverseParameter := by
  change fixedInfinityLocalToField H P
      (algebraMap (FixedInfinityClosure H) (Localization.AtPrime P.val)
        (algebraMap InfinityRing (FixedInfinityClosure H) inverseParameterElement)) = _
  exact (fixedInfinityLocalToField H P).commutes _

/-- The coefficient map for the cover is ordinary substitution at its
actual parameter element. -/
theorem integerParameterMap_eq_eval (K : Type*) [CommRing K] [Algebra ℚ[X] K] :
    integerParameterMap K =
      Polynomial.eval₂RingHom (Int.castRingHom K) (algebraMap ℚ[X] K X) := by
  apply Polynomial.ringHom_ext
  · intro z
    simp [integerParameterMap]
  · simp [integerParameterMap]

/-- At every arithmetic infinity prime of a transitive fixed-field cover
missing the alternating group, there is a genuine integral Runge auxiliary.
The final factor is an element of the actual local ring. -/
theorem exists_fixedField_Runge_auxiliary (hn : 5 ≤ n)
    [MulAction.IsPretransitive (H.map (rootAction (by omega : 0 < n))) (Nodes n)]
    (hmiss : ¬ alternatingGroup (Nodes n) ≤ H.map (rootAction (by omega : 0 < n)))
    (b : IntermediateField.fixedField H) :
    ∃ Q : ℤ[X][X], Q ≠ 0 ∧ Q.natDegree < Module.finrank Base (IntermediateField.fixedField H) ∧
      ∃ w : Localization.AtPrime P.val,
        Q.eval₂ (integerParameterMap (IntermediateField.fixedField H)) b =
          algebraMap Base (IntermediateField.fixedField H) inverseParameter *
            fixedInfinityLocalToField H P w := by
  let : Module.Finite InfinityRing (FixedInfinityClosure H) :=
    IsIntegralClosure.finite InfinityRing Base (IntermediateField.fixedField H) (FixedInfinityClosure H)
  let localMap : Localization.AtPrime P.val →+* IntermediateField.fixedField H :=
    (fixedInfinityLocalToField H P).toRingHom
  let : Algebra (Localization.AtPrime P.val) (IntermediateField.fixedField H) := localMap.toAlgebra
  let : SMul (Localization.AtPrime P.val) (IntermediateField.fixedField H) := localMap.toAlgebra.toSMul
  let : IsScalarTower (FixedInfinityClosure H) (Localization.AtPrime P.val)
      (IntermediateField.fixedField H) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((fixedInfinityLocalToField H P).commutes x).symm
  let : IsFractionRing (Localization.AtPrime P.val) (IntermediateField.fixedField H) :=
    IsFractionRing.isFractionRing_of_isLocalization P.val.primeCompl
      (Localization.AtPrime P.val) (IntermediateField.fixedField H)
      P.val.primeCompl_le_nonZeroDivisors
  let K := IntermediateField.fixedField H
  let B := FixedInfinityClosure H
  let O := Localization.AtPrime P.val
  let : FiniteDimensional ℚ (ResidueField O) := .of_finrank_pos (by
    rw [← infinity_inertiaDeg_eq_finrank_residue H P]
    exact P.val.inertiaDeg_pos InfinityRing)
  let u : O := algebraMap InfinityRing O inverseParameterElement
  have hu0 : u ≠ 0 := by
    have hi : Function.Injective (algebraMap InfinityRing O) := by
      change Function.Injective
        ((algebraMap B O).comp (algebraMap InfinityRing B))
      exact (IsLocalization.injective O P.val.primeCompl_le_nonZeroDivisors).comp
        (fixedInfinityClosure_algebraMap_injective H)
    simpa only [map_zero] using hi.ne inverseParameterElement_ne_zero
  have hum : u ∈ maximalIdeal O := by
    have hb : algebraMap InfinityRing B inverseParameterElement ∈ P.val :=
      (Ideal.mem_of_liesOver P.val inverseParameterPrime _).mp
      (by rw [inverseParameterPrime_eq_span]; exact Ideal.mem_span_singleton_self _)
    have hm := Ideal.mem_map_of_mem (algebraMap B O) hb
    rw [Localization.AtPrime.map_eq_maximalIdeal] at hm
    exact hm
  have hdeg : P.val.ramificationIdx InfinityRing * Module.finrank ℚ (ResidueField O) <
      Module.finrank Base K := by
    rw [← infinity_inertiaDeg_eq_finrank_residue H P]
    exact infinity_local_degree_lt hn H hmiss P
  obtain ⟨Q, hQ, hQdeg, w, hw⟩ := exists_local_Runge_polynomial u hu0 hum b
    (inverseParameter_local_ideal H P) hdeg
  refine ⟨Q, hQ, hQdeg, w, ?_⟩
  have huK : algebraMap O K u = algebraMap Base K inverseParameter :=
    fixedInfinityLocalToField_parameter H P
  rw [huK] at hw
  have hinv : (algebraMap Base K inverseParameter)⁻¹ = algebraMap ℚ[X] K X := by
    rw [← map_inv₀]
    change algebraMap Base K ((RatFunc.X : Base)⁻¹)⁻¹ = algebraMap ℚ[X] K X
    rw [inv_inv]
    rfl
  rw [hinv, ← integerParameterMap_eq_eval] at hw
  exact hw

theorem fixedConjugateEmbedding_integerParameterMap
    (σ : Gal(GenericField n / Base)) :
    (fixedConjugateEmbedding H σ).toRingHom.comp
        (integerParameterMap (IntermediateField.fixedField H)) =
      integerParameterMap (GenericField n) := by
  apply RingHom.ext
  intro p
  change fixedConjugateEmbedding H σ
      (algebraMap ℚ[X] (IntermediateField.fixedField H) (p.map (Int.castRingHom ℚ))) =
    algebraMap ℚ[X] (GenericField n) (p.map (Int.castRingHom ℚ))
  rw [IsScalarTower.algebraMap_apply ℚ[X] Base (IntermediateField.fixedField H),
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℚ[X] Base (GenericField n)]

/-- Every conjugate branch of the actual fixed-field cover has an
integral auxiliary with strictly positive order at the constructed
Laurent infinity place. -/
theorem exists_fixedField_conjugate_Runge_auxiliary (hn : 5 ≤ n)
    [MulAction.IsPretransitive (H.map (rootAction (by omega : 0 < n))) (Nodes n)]
    (hmiss : ¬ alternatingGroup (Nodes n) ≤ H.map (rootAction (by omega : 0 < n)))
    (b : IntermediateField.fixedField H) (σ : Gal(GenericField n / Base)) :
    ∃ Q : ℤ[X][X], Q ≠ 0 ∧ Q.natDegree < Module.finrank Base (IntermediateField.fixedField H) ∧
      infinityValuation (by omega : 0 < n)
        (Q.eval₂ (integerParameterMap (GenericField n)) (σ (b : GenericField n))) < 1 := by
  let hpos : 0 < n := by omega
  let P := fixedInfinityPrimeOver hpos H σ
  obtain ⟨Q, hQ, hdeg, w, heq⟩ := exists_fixedField_Runge_auxiliary H P hn hmiss b
  have hw : fixedInfinityValuation hpos H σ (fixedInfinityLocalToField H P w) ≤ 1 := by
    exact fixedInfinityLocal_value_mem_place hpos H σ w
  have hv : fixedInfinityValuation hpos H σ
      (Q.eval₂ (integerParameterMap (IntermediateField.fixedField H)) b) < 1 := by
    rw [heq]
    exact fixedInfinityValuation_inverseParameter_mul_lt_one hpos H σ _ hw
  refine ⟨Q, hQ, hdeg, ?_⟩
  change infinityValuation hpos ((fixedConjugateEmbedding H σ).toRingHom
    (Q.eval₂ (integerParameterMap (IntermediateField.fixedField H)) b)) < 1 at hv
  rw [Polynomial.hom_eval₂, fixedConjugateEmbedding_integerParameterMap H σ] at hv
  exact hv

end Laguerre.RungeEffective
