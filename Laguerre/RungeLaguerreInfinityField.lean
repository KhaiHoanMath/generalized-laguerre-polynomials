import Laguerre.RungeLaguerreInfinityRoots
import Laguerre.GenericGalois
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# An actual place above infinity of the generic splitting field

The complete formal factorization embeds the canonical generic Laguerre
splitting field in Laurent series under `S=v⁻²`. Restricting the actual
Laurent reflection gives a generic Galois automorphism. The Laurent
valuation pulls back to a concrete place above the infinity parameter.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries Classical Pointwise

abbrev Base := RatFunc ℚ

/-- The Laurent ambient field with the inverse-square parameter algebra structure. -/
abbrev LaurentField := ℂ⸨X⸩

def basePolynomialEmbedding : ℚ[X] →+* LaurentField :=
  (inverseSquareSubstitution ℂ).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))

theorem basePolynomialEmbedding_injective : Function.Injective basePolynomialEmbedding :=
  (inverseSquareSubstitution_injective ℂ).comp
    (Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective)

def baseEmbedding : Base →+* LaurentField :=
  IsFractionRing.lift basePolynomialEmbedding_injective

instance : Algebra Base LaurentField := baseEmbedding.toAlgebra

@[simp] theorem baseEmbedding_polynomial (P : ℚ[X]) :
    baseEmbedding (algebraMap ℚ[X] Base P) = basePolynomialEmbedding P :=
  IsFractionRing.lift_algebraMap _ P

@[simp] theorem baseEmbedding_X :
    baseEmbedding (algebraMap ℚ[X] Base Polynomial.X) =
      (HahnSeries.single (-2 : ℤ) (1 : ℂ) : ℂ⸨X⸩) := by
  rw [baseEmbedding_polynomial]
  change inverseSquareSubstitution ℂ (Polynomial.map (algebraMap ℚ ℂ) Polynomial.X) = _
  simp

theorem reflection_baseEmbedding (x : Base) :
    reflection ℂ (baseEmbedding x) = baseEmbedding x := by
  have he : (reflection ℂ).toRingHom.comp baseEmbedding = baseEmbedding := by
    apply IsFractionRing.ringHom_ext (A := ℚ[X])
    intro P
    change reflection ℂ (baseEmbedding (algebraMap ℚ[X] Base P)) = _
    change reflection ℂ (baseEmbedding (algebraMap ℚ[X] Base P)) =
      baseEmbedding (algebraMap ℚ[X] Base P)
    rw [baseEmbedding_polynomial]
    change reflection ℂ (inverseSquareSubstitution ℂ (Polynomial.map (algebraMap ℚ ℂ) P)) = _
    exact reflection_inverseSquareSubstitution ℂ _
  exact RingHom.congr_fun he x

def reflectionOverBase : LaurentField ≃ₐ[Base] LaurentField :=
  { reflection ℂ with
    commutes' := reflection_baseEmbedding }

theorem generic_splits {n : ℕ} (hn : 0 < n) :
    ((genericLaguerrePolynomial ℚ n).map (algebraMap Base LaurentField)).Splits := by
  rw [genericLaguerrePolynomial, map_H]
  change (H n (baseEmbedding (algebraMap ℚ[X] Base Polynomial.X))).Splits
  rw [baseEmbedding_X]
  exact laurent_splits hn

abbrev GenericField (n : ℕ) := (genericLaguerrePolynomial ℚ n).SplittingField

/-- A concrete embedding of the canonical splitting field, with no
splitting or field-identification assumption. -/
def splittingEmbedding {n : ℕ} (hn : 0 < n) : GenericField n →ₐ[Base] LaurentField :=
  Polynomial.SplittingField.lift (genericLaguerrePolynomial ℚ n) (generic_splits hn)

/-- The actual generic Galois automorphism induced by the ramified
uniformizer reflection. -/
def infinityAutomorphism {n : ℕ} (hn : 0 < n) : Gal(GenericField n / Base) := by
  let : Fact (((genericLaguerrePolynomial ℚ n).map
    (algebraMap Base LaurentField)).Splits) := ⟨generic_splits hn⟩
  exact Polynomial.Gal.restrict (genericLaguerrePolynomial ℚ n) LaurentField reflectionOverBase

theorem splittingEmbedding_infinityAutomorphism {n : ℕ} (hn : 0 < n)
    (x : GenericField n) :
    splittingEmbedding hn (infinityAutomorphism hn x) =
      reflection ℂ (splittingEmbedding hn x) := by
  let : Fact (((genericLaguerrePolynomial ℚ n).map
    (algebraMap Base LaurentField)).Splits) := ⟨generic_splits hn⟩
  exact AlgEquiv.restrictNormal_commutes reflectionOverBase (GenericField n) x

theorem infinityAutomorphism_sq {n : ℕ} (hn : 0 < n) :
    infinityAutomorphism hn ^ 2 = 1 := by
  ext x
  apply (splittingEmbedding hn).injective
  change splittingEmbedding hn (infinityAutomorphism hn (infinityAutomorphism hn x)) = _
  rw [splittingEmbedding_infinityAutomorphism, splittingEmbedding_infinityAutomorphism]
  exact reflection_involutive ℂ _

/-- The pullback of the Laurent valuation to the actual generic splitting field. -/
def infinityValuation {n : ℕ} (hn : 0 < n) :
    Valuation (GenericField n) (WithZero (Multiplicative ℤ)) :=
  (Valued.v : Valuation LaurentField (WithZero (Multiplicative ℤ))).comap
    (splittingEmbedding hn).toRingHom

def infinityPlace {n : ℕ} (hn : 0 < n) : ValuationSubring (GenericField n) :=
  (infinityValuation hn).valuationSubring

/-- The rational parameter has a double pole, so this is a place above infinity. -/
theorem infinityValuation_parameter {n : ℕ} (hn : 0 < n) :
    infinityValuation hn (algebraMap Base (GenericField n)
      (algebraMap ℚ[X] Base Polynomial.X)) = WithZero.exp (2 : ℤ) := by
  change Valued.v (splittingEmbedding hn (algebraMap Base (GenericField n)
    (algebraMap ℚ[X] Base Polynomial.X))) = _
  rw [(splittingEmbedding hn).commutes]
  change Valued.v (baseEmbedding (algebraMap ℚ[X] Base Polynomial.X)) = _
  rw [baseEmbedding_X]
  exact LaurentSeries.valuation_single_zpow ℂ (-2)

end Laguerre.RungeInfinity
