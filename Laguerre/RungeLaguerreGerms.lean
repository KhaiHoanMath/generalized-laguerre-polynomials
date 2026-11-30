import Laguerre.RungeAnalyticGerms
import Laguerre.RungeLaguerreAnalytic
import Laguerre.RungeLaguerreSpecializationPoints

/-!
# The generic Laguerre field in actual analytic function germs

The coefficient map is the original parameter substitution `T=v⁻²`.
The construction realizes every generic field element as a punctured
analytic germ and proves that integer polynomial evaluation commutes
with this realization.
-/

noncomputable section
namespace Laguerre.RungeInfinity

open Polynomial Filter RungeAnalytic
open scoped Topology LaurentSeries

def integerLaurentMap : ℤ[X] →+* LaurentField :=
  Polynomial.eval₂RingHom (Int.castRingHom LaurentField) (HahnSeries.single (-2 : ℤ) 1)

def parameterFunctions : ℤ[X] →+* (ℂ → ℂ) :=
  Polynomial.eval₂RingHom (Int.castRingHom (ℂ → ℂ)) (fun z => z⁻¹ ^ 2)

theorem parameterFunctions_eval (z : ℂ) :
    (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp parameterFunctions =
      Polynomial.eval₂RingHom (Int.castRingHom ℂ) (z⁻¹ ^ 2) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [parameterFunctions]
  · simp [parameterFunctions]

theorem represents_parameterFunctions (P : ℤ[X]) :
    Represents (integerLaurentMap P) (parameterFunctions P) := by
  apply Represents.eval₂ (Int.castRingHom LaurentField) (Int.castRingHom (ℂ → ℂ))
    (fun r => ?_) represents_inverse_square P
  have hc : (HahnSeries.single (0 : ℤ) (r : ℂ) : LaurentField) = (r : LaurentField) := by
    change HahnSeries.C (r : ℂ) = (r : LaurentField)
    exact map_intCast HahnSeries.C r
  change Represents (r : LaurentField) (fun _ : ℂ => (r : ℂ))
  simpa only [hc] using represents_const (r : ℂ)

theorem integerLaurentMap_eq :
    integerLaurentMap = basePolynomialEmbedding.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [integerLaurentMap, basePolynomialEmbedding, inverseSquareSubstitution]
  · simp [integerLaurentMap, basePolynomialEmbedding]

theorem splittingEmbedding_integerParameterMap {n : ℕ} (hn : 0 < n) :
    (splittingEmbedding hn).toRingHom.comp (integerParameterMap (GenericField n)) =
      integerLaurentMap := by
  apply RingHom.ext
  intro P
  rw [integerLaurentMap_eq]
  change splittingEmbedding hn
    (algebraMap ℚ[X] (GenericField n) (P.map (Int.castRingHom ℚ))) =
      basePolynomialEmbedding (P.map (Int.castRingHom ℚ))
  rw [IsScalarTower.algebraMap_apply ℚ[X] Base (GenericField n),
    (splittingEmbedding hn).commutes]
  exact baseEmbedding_polynomial _

def genericConvergentHom {n : ℕ} (hn : 0 < n) :
    GenericField n →+* convergentLaurent where
  toFun x := ⟨splittingEmbedding hn x, splittingEmbedding_mem_convergent hn x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

/-- The actual analytic germ of an element of the canonical generic
splitting field. -/
def genericGermHom {n : ℕ} (hn : 0 < n) : GenericField n →+* PuncturedGerm :=
  realizationHom.comp (genericConvergentHom hn)

theorem genericGermHom_eq {n : ℕ} (hn : 0 < n) (x : GenericField n)
    {f : ℂ → ℂ} (hf : Represents (splittingEmbedding hn x) f) :
    genericGermHom hn x = (f : PuncturedGerm) :=
  realizationHom_eq (splittingEmbedding_mem_convergent hn x) hf

theorem genericGermHom_integerParameterMap {n : ℕ} (hn : 0 < n) :
    (genericGermHom hn).comp (integerParameterMap (GenericField n)) =
      (Germ.coeRingHom (𝓝[≠] (0 : ℂ))).comp parameterFunctions := by
  apply RingHom.ext
  intro P
  apply genericGermHom_eq hn
  have he := RingHom.congr_fun (splittingEmbedding_integerParameterMap hn) P
  change splittingEmbedding hn (integerParameterMap (GenericField n) P) =
    integerLaurentMap P at he
  rw [he]
  exact represents_parameterFunctions P

theorem represents_integer_polynomial {n : ℕ} (hn : 0 < n) (x : GenericField n)
    {f : ℂ → ℂ} (hf : Represents (splittingEmbedding hn x) f) (P : ℤ[X][X]) :
    Represents (splittingEmbedding hn (P.eval₂ (integerParameterMap (GenericField n)) x))
      (P.eval₂ parameterFunctions f) := by
  change Represents ((splittingEmbedding hn).toRingHom
    (P.eval₂ (integerParameterMap (GenericField n)) x)) _
  rw [Polynomial.hom_eval₂, splittingEmbedding_integerParameterMap]
  exact Represents.eval₂ integerLaurentMap parameterFunctions represents_parameterFunctions hf P

/-- The formal positive valuation of an auxiliary implies actual decay
along the selected analytic branch. -/
theorem integer_polynomial_tendsto_zero {n : ℕ} (hn : 0 < n) (x : GenericField n)
    {f : ℂ → ℂ} (hf : Represents (splittingEmbedding hn x) f) (P : ℤ[X][X])
    (hv : infinityValuation hn (P.eval₂ (integerParameterMap (GenericField n)) x) < 1) :
    Tendsto (P.eval₂ parameterFunctions f) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  apply (represents_integer_polynomial hn x hf P).tendsto_zero_of_valuation_lt_one
  · exact splittingEmbedding_mem_convergent hn _
  · exact hv

/-- A complete generic factorization becomes a complete factorization
of the actual complex specializations on one punctured neighborhood.
The neighborhood works simultaneously for every root coordinate. -/
theorem eventual_factorization {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (F : ℤ[X][X]) (r : ι → GenericField n)
    (hfactor : F.map (integerParameterMap (GenericField n)) =
      ∏ i, (X - C (r i)))
    (f : ι → ℂ → ℂ) (hf : ∀ i, Represents (splittingEmbedding hn (r i)) (f i)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      F.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (z⁻¹ ^ 2)) =
        ∏ i, (X - C (f i z)) := by
  have he : (F.map parameterFunctions).map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) =
      (∏ i, (X - C (f i) : (ℂ → ℂ)[X])).map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) := by
    have h := congrArg (Polynomial.map (genericGermHom hn)) hfactor
    rw [Polynomial.map_map, genericGermHom_integerParameterMap] at h
    simpa only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, genericGermHom_eq hn _ (hf _),
      Germ.coe_coeRingHom] using h
  have he' := polynomial_eq_eventually he
  filter_upwards [he'] with z hz
  simpa only [Polynomial.map_map, parameterFunctions_eval,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Pi.evalRingHom_apply] using hz

/-- Every specialized root is supplied by the analytic conjugate family;
no additional branch can appear near infinity. -/
theorem eventual_root_coverage {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (F : ℤ[X][X]) (r : ι → GenericField n)
    (hfactor : F.map (integerParameterMap (GenericField n)) =
      ∏ i, (X - C (r i)))
    (f : ι → ℂ → ℂ) (hf : ∀ i, Represents (splittingEmbedding hn (r i)) (f i)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ y : ℂ,
      (F.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (z⁻¹ ^ 2))).eval y = 0 →
        ∃ i, f i z = y := by
  filter_upwards [eventual_factorization hn F r hfactor f hf] with z hz
  intro y hy
  rw [hz, Polynomial.eval_prod] at hy
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hy
  refine ⟨i, ?_⟩
  simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    eq_comm] using hi

end Laguerre.RungeInfinity
