import Laguerre.RungePositiveParameter

/-!
# Integral-parameter finiteness from the actual infinity valuations

Complete generic factorization supplies all analytic branches. An
integral auxiliary of smaller degree with positive valuation on each
branch then yields finiteness of the integral parameters. Both analytic
coverage and decay are derived here from the actual Laurent embedding.
-/

noncomputable section
namespace Laguerre.RungeInfinity

open Polynomial Filter RungeAnalytic RungeEffective
open scoped Topology Classical

theorem integerParameterMap_base_injective : Function.Injective (integerParameterMap Base) :=
  (IsFractionRing.injective ℚ[X] Base).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

/-- The actual finite factorization and positive valuations of integral
Runge auxiliaries imply integral-parameter finiteness. There is no assumed
analytic branch coverage or convergence estimate in this interface. -/
theorem finite_integral_parameters_of_valuation_auxiliaries {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (F : ℤ[X][X])
    (hF : Irreducible (F.map (integerParameterMap Base)))
    (r : ι → GenericField n)
    (hfactor : F.map (integerParameterMap (GenericField n)) = ∏ i, (X - C (r i)))
    (haux : ∀ i, ∃ Q : ℤ[X][X], Q ≠ 0 ∧ Q.natDegree < F.natDegree ∧
      infinityValuation hn (Q.eval₂ (integerParameterMap (GenericField n)) (r i)) < 1) :
    Set.Finite {t : ℕ | ∃ y : ℤ, F.evalEval (t : ℤ) y = 0} := by
  choose Q hQ hdegree hv using haux
  have hrep (i : ι) : ∃ f : ℂ → ℂ, Represents (splittingEmbedding hn (r i)) f :=
    exists_represents (splittingEmbedding_mem_convergent hn (r i))
  choose f hf using hrep
  exact finite_integral_parameters_of_finite_branches
    (integerParameterMap Base) integerParameterMap_base_injective F hF Q hQ hdegree
    (fun i t => f i (inverseSqrtParameter t))
    (eventual_integer_root_coverage hn F r hfactor f hf)
    (fun i => integer_polynomial_tendsto_zero_atTop hn (r i) (hf i) (Q i) (hv i))

end Laguerre.RungeInfinity
