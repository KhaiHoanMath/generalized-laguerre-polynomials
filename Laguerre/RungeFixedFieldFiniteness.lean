import Laguerre.RungeAnalyticFiniteness
import Laguerre.RungeLaguerreSpecializationBranchesLaurent
import Laguerre.RungeEffectiveFixedField

/-!
# Finiteness of positive integral specializations of the fixed-field covers

The integral primitive equation and its complete conjugate factorization
are constructed for the actual fixed field. Local Runge auxiliaries on
the conjugate branches yield finitely many integral parameters on that
equation. Every rational specialization of the integral closure supplies
one of these integral points.
-/

noncomputable section
namespace Laguerre.RungeInfinity

open Polynomial RungeAnalytic RungeEffective
open scoped Classical

/-- Conjugate-branch auxiliaries give finiteness for the actual rational
specializations, after constructing an integer primitive equation. -/
theorem finite_fixedField_specializations_of_valuation_auxiliaries
    {n : ℕ} (hn : 0 < n) (U : Subgroup Gal(GenericField n / Base))
    (haux : ∀ a : IntermediateField.fixedField U, ∀ σ : Gal(GenericField n / Base),
      ∃ Q : ℤ[X][X], Q ≠ 0 ∧ Q.natDegree < Module.finrank Base (IntermediateField.fixedField U) ∧
        infinityValuation hn (Q.eval₂ (integerParameterMap (GenericField n))
          (σ (a : GenericField n))) < 1) :
    Set.Finite {s : ℕ | 0 < s ∧
      ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
        ψ (algebraMap ℚ[X] _ X) = (s : ℚ)} := by
  obtain ⟨a, F, hint, _hgen, _hm, hroot, hirr, hdegree, _hcard, _hinj, hfactor⟩ :=
    exists_fixedField_integer_cover_branches U
  let r := fixedFieldConjugate Base (GenericField n) U (a : IntermediateField.fixedField U)
  have haux' (q : Gal(GenericField n / Base) ⧸ U) :
      ∃ Q : ℤ[X][X], Q ≠ 0 ∧ Q.natDegree < F.natDegree ∧
        infinityValuation hn (Q.eval₂ (integerParameterMap (GenericField n)) (r q)) < 1 := by
    refine Quotient.inductionOn q ?_
    intro σ
    simpa only [hdegree, r, fixedFieldConjugate_mk] using
      haux (a : IntermediateField.fixedField U) σ
  have hfinite := finite_integral_parameters_of_valuation_auxiliaries hn F hirr r hfactor haux'
  apply hfinite.subset
  intro s hs
  obtain ⟨_hs, ψ, hψ⟩ := hs
  have hψ' : ψ (algebraMap ℚ[X] _ X) = ((s : ℤ) : ℚ) := by simpa using hψ
  obtain ⟨y, _hy, hyF⟩ := rational_specialization_exists_integral_point
    (integralClosure ℚ[X] (IntermediateField.fixedField U)) (s : ℤ) ψ hψ' a hint F hroot
  exact ⟨y, hyF⟩

/-- Every eligible actual fixed-field cover has only finitely many
positive integral parameters admitting a rational specialization.
All local Runge auxiliaries, branch coverage, and analytic decay are
constructed from the generic Laguerre field. -/
theorem fixedField_positive_specializations_finite {n : ℕ} (hn : 5 ≤ n)
    (U : Subgroup Gal(GenericField n / Base))
    [MulAction.IsPretransitive (U.map (rootAction (by omega : 0 < n))) (Nodes n)]
    (hmiss : ¬alternatingGroup (Nodes n) ≤ U.map (rootAction (by omega : 0 < n))) :
    Set.Finite {s : ℕ | 0 < s ∧
      ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
        ψ (algebraMap ℚ[X] _ X) = (s : ℚ)} :=
  finite_fixedField_specializations_of_valuation_auxiliaries (by omega) U
    (exists_fixedField_conjugate_Runge_auxiliary U hn hmiss)

end Laguerre.RungeInfinity
