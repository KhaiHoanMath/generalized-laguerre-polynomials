import Laguerre.RungeLaguerreSpecializationBranches
import Laguerre.RungeEffectiveCover
import Laguerre.RungeLaguerreInfinityField

/-!
# Complete Laurent branches of the actual fixed-field cover

The integer primitive equation is constructed for the actual fixed
field of a subgroup of the generic Laguerre Galois group. Its distinct
coset conjugates are carried through the actual Laurent embedding. The
result is the full polynomial factorization, with precisely the cover
degree many branches; no factorization or branch-coverage premise is
introduced.
-/

noncomputable section

namespace Laguerre.RungeInfinity

open Polynomial MulAction
open scoped Classical

local instance (n : ℕ) : IsGalois Base (GenericField n) :=
  IsGalois.of_separable_splitting_field (genericLaguerrePolynomial_separable n)

variable {n : ℕ} (hn : 0 < n) (U : Subgroup Gal(GenericField n / Base))
  (a : IntermediateField.fixedField U)

/-- The actual Laurent image of the conjugate indexed by a generic
Galois coset. -/
def fixedFieldBranch (q : Gal(GenericField n / Base) ⧸ U) : LaurentField :=
  splittingEmbedding hn (fixedFieldConjugate Base (GenericField n) U a q)

/-- Primitive generation makes these actual Laurent branches distinct. -/
theorem fixedFieldBranch_injective (hgen : IntermediateField.adjoin Base {a} = ⊤) :
    Function.Injective (fixedFieldBranch hn U a) :=
  fixedField_embedded_conjugates_injective Base (GenericField n) U a LaurentField
    (splittingEmbedding hn) hgen

/-- The actual infinity automorphism permutes the branch family by
coset multiplication and acts on Laurent series by reflection. -/
theorem fixedFieldBranch_infinityAutomorphism
    (q : Gal(GenericField n / Base) ⧸ U) :
    fixedFieldBranch hn U a (infinityAutomorphism hn • q) =
      reflection ℂ (fixedFieldBranch hn U a q) := by
  simp only [fixedFieldBranch, fixedFieldConjugate_smul,
    splittingEmbedding_infinityAutomorphism]

/-- The integer primitive equation has the full finite factorization
in the concrete Laurent field used for the infinity analysis. -/
theorem fixedField_integer_laurent_factorization
    (hgen : IntermediateField.adjoin Base {a} = ⊤) (F : ℤ[X][X])
    (hm : F.Monic) (hi : Irreducible (F.map (integerParameterMap Base)))
    (ha : F.eval₂ (integerParameterMap (IntermediateField.fixedField U)) a = 0) :
    F.map (baseEmbedding.comp (integerParameterMap Base)) =
      ∏ q : Gal(GenericField n / Base) ⧸ U, (X - C (fixedFieldBranch hn U a q)) := by
  have hc : (algebraMap Base (IntermediateField.fixedField U)).comp
      (integerParameterMap Base) = integerParameterMap (IntermediateField.fixedField U) := by
    apply RingHom.ext
    intro f
    change algebraMap Base (IntermediateField.fixedField U)
        (algebraMap ℚ[X] Base (f.map (Int.castRingHom ℚ))) =
      algebraMap ℚ[X] (IntermediateField.fixedField U) (f.map (Int.castRingHom ℚ))
    exact (IsScalarTower.algebraMap_apply ℚ[X] Base (IntermediateField.fixedField U) _).symm
  have haroot : aeval a (F.map (integerParameterMap Base)) = 0 := by
    change (F.map (integerParameterMap Base)).eval₂
      (algebraMap Base (IntermediateField.fixedField U)) a = 0
    rw [Polynomial.eval₂_map, hc]
    exact ha
  have hp := fixedField_primitive_equation_factorization_map
    Base (GenericField n) U a LaurentField (splittingEmbedding hn) hgen
    (F.map (integerParameterMap Base)) (hm.map _) hi haroot
  have hb : algebraMap Base LaurentField = baseEmbedding := rfl
  simpa only [Polynomial.map_map, fixedFieldBranch, hb] using hp

/-- The same complete factorization in the actual generic splitting
field, with the explicit integer parameter map used by specialization
and analytic germ evaluation. -/
theorem fixedField_integer_generic_factorization
    (hgen : IntermediateField.adjoin Base {a} = ⊤) (F : ℤ[X][X])
    (hm : F.Monic) (hi : Irreducible (F.map (integerParameterMap Base)))
    (ha : F.eval₂ (integerParameterMap (IntermediateField.fixedField U)) a = 0) :
    F.map (integerParameterMap (GenericField n)) =
      ∏ q : Gal(GenericField n / Base) ⧸ U,
        (X - C (fixedFieldConjugate Base (GenericField n) U a q)) := by
  have hc : (algebraMap Base (IntermediateField.fixedField U)).comp
      (integerParameterMap Base) = integerParameterMap (IntermediateField.fixedField U) := by
    apply RingHom.ext
    intro f
    exact (IsScalarTower.algebraMap_apply ℚ[X] Base (IntermediateField.fixedField U) _).symm
  have haroot : aeval a (F.map (integerParameterMap Base)) = 0 := by
    change (F.map (integerParameterMap Base)).eval₂
      (algebraMap Base (IntermediateField.fixedField U)) a = 0
    rw [Polynomial.eval₂_map, hc]
    exact ha
  have hp := fixedField_primitive_equation_factorization_map
    Base (GenericField n) U a (GenericField n) (AlgHom.id Base (GenericField n)) hgen
    (F.map (integerParameterMap Base)) (hm.map _) hi haroot
  have hd : (algebraMap Base (GenericField n)).comp
      (integerParameterMap Base) = integerParameterMap (GenericField n) := by
    apply RingHom.ext
    intro f
    exact (IsScalarTower.algebraMap_apply ℚ[X] Base (GenericField n) _).symm
  simpa only [Polynomial.map_map, hd, AlgHom.id_apply] using hp

/-- Every root of the formal cover equation in the Laurent field is
one of the listed branches. -/
theorem fixedField_integer_laurent_root_iff
    (hgen : IntermediateField.adjoin Base {a} = ⊤) (F : ℤ[X][X])
    (hm : F.Monic) (hi : Irreducible (F.map (integerParameterMap Base)))
    (ha : F.eval₂ (integerParameterMap (IntermediateField.fixedField U)) a = 0)
    (z : LaurentField) :
    (F.map (baseEmbedding.comp (integerParameterMap Base))).IsRoot z ↔
      ∃ q : Gal(GenericField n / Base) ⧸ U, fixedFieldBranch hn U a q = z := by
  rw [Polynomial.IsRoot.def, fixedField_integer_laurent_factorization hn U a hgen F hm hi ha]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- The actual fixed-field cover has an integer primitive equation
and a complete, distinct Laurent branch family indexed by its Galois
cosets. Every item, including the equation and its factorization, is
constructed here from the fixed field. -/
theorem exists_fixedField_integer_laurent_branches :
    ∃ (a : IntermediateField.fixedField U) (F : ℤ[X][X]),
      (integerParameterMap (IntermediateField.fixedField U)).IsIntegralElem a ∧
      IntermediateField.adjoin Base {a} = ⊤ ∧
      F.Monic ∧ F.eval₂ (integerParameterMap (IntermediateField.fixedField U)) a = 0 ∧
      Irreducible (F.map (integerParameterMap Base)) ∧
      F.natDegree = Module.finrank Base (IntermediateField.fixedField U) ∧
      Fintype.card (Gal(GenericField n / Base) ⧸ U) = F.natDegree ∧
      Function.Injective (fixedFieldBranch hn U a) ∧
      F.map (baseEmbedding.comp (integerParameterMap Base)) =
        ∏ q : Gal(GenericField n / Base) ⧸ U, (X - C (fixedFieldBranch hn U a q)) := by
  obtain ⟨a, F, hint, hgen, hm, hroot, hi, hdegree⟩ :=
    RungeEffective.exists_integer_primitive_equation (IntermediateField.fixedField U)
  refine ⟨a, F, hint, hgen, hm, hroot, hi, hdegree, ?_,
    fixedFieldBranch_injective hn U a hgen,
    fixedField_integer_laurent_factorization hn U a hgen F hm hi hroot⟩
  exact (fixedField_coset_card_eq_finrank Base (GenericField n) U a hgen).trans hdegree.symm

/-- An actual integral-closure generator and its integer equation,
together with all distinct generic conjugates. This form feeds both
rational specialization and the analytic root-coverage theorem. -/
theorem exists_fixedField_integer_cover_branches :
    ∃ (a : integralClosure ℚ[X] (IntermediateField.fixedField U)) (F : ℤ[X][X]),
      (integerParameterMap (integralClosure ℚ[X] (IntermediateField.fixedField U))).IsIntegralElem a ∧
      IntermediateField.adjoin Base {(a : IntermediateField.fixedField U)} = ⊤ ∧
      F.Monic ∧ F.eval₂
        (integerParameterMap (integralClosure ℚ[X] (IntermediateField.fixedField U))) a = 0 ∧
      Irreducible (F.map (integerParameterMap Base)) ∧
      F.natDegree = Module.finrank Base (IntermediateField.fixedField U) ∧
      Fintype.card (Gal(GenericField n / Base) ⧸ U) = F.natDegree ∧
      Function.Injective (fixedFieldConjugate Base (GenericField n) U
        (a : IntermediateField.fixedField U)) ∧
      F.map (integerParameterMap (GenericField n)) =
        ∏ q : Gal(GenericField n / Base) ⧸ U,
          (X - C (fixedFieldConjugate Base (GenericField n) U
            (a : IntermediateField.fixedField U) q)) := by
  obtain ⟨a, F, hint, hgen, hm, hroot, hi, hdegree⟩ :=
    RungeEffective.exists_integer_primitive_cover (IntermediateField.fixedField U)
  have ha : F.eval₂ (integerParameterMap (IntermediateField.fixedField U))
      (a : IntermediateField.fixedField U) = 0 := by
    have he := congrArg
      (integralClosure ℚ[X] (IntermediateField.fixedField U)).val.toRingHom hroot
    rw [Polynomial.hom_eval₂, map_zero] at he
    exact he
  refine ⟨a, F, hint, hgen, hm, hroot, hi, hdegree, ?_,
    fixedFieldConjugate_injective Base (GenericField n) U _ hgen,
    fixedField_integer_generic_factorization U _ hgen F hm hi ha⟩
  exact (fixedField_coset_card_eq_finrank Base (GenericField n) U _ hgen).trans hdegree.symm

end Laguerre.RungeInfinity
