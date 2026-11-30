import Laguerre.RungeLaguerreInfinityLocal

/-!
# The Laurent place on an actual fixed field

The canonical Laurent embedding restricts to each intermediate fixed field.
Every Galois conjugate gives a valuation ring equal to the localization at the contracted
arithmetic infinity prime. The construction keeps the field inclusion,
prime contraction, and valuation pullback in the statements.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped Classical Pointwise LaurentSeries

local instance : Algebra ℚ Base := RatFunc.instAlgebraOfPolynomial ℚ ℚ

variable {n : ℕ} (hn : 0 < n) (H : Subgroup (Gal(GenericField n / Base)))
    (σ : Gal(GenericField n / Base))

local instance : SMul InfinityRing (FixedInfinityClosure H) :=
  (FixedInfinityClosure H).algebra.toSMul
local instance : Algebra (FixedInfinityClosure H) (FixedInfinityClosure H) := Algebra.id _
local instance : Algebra ℚ (IntermediateField.fixedField H) :=
  (IntermediateField.fixedField H).toSubalgebra.algebra'
local instance : Algebra ℚ (FixedInfinityClosure H) := (FixedInfinityClosure H).algebra'
local instance : SMul ℚ (FixedInfinityClosure H) :=
  (inferInstance : Algebra ℚ (FixedInfinityClosure H)).toSMul

def fixedConjugateEmbedding : IntermediateField.fixedField H →ₐ[Base] GenericField n :=
  σ.toAlgHom.comp (IntermediateField.fixedField H).val

def fixedSplittingEmbedding : IntermediateField.fixedField H →ₐ[Base] LaurentField :=
  (splittingEmbedding hn).comp (fixedConjugateEmbedding H σ)

def fixedInfinityValuation :
    Valuation (IntermediateField.fixedField H) (WithZero (Multiplicative ℤ)) :=
  (infinityValuation hn).comap (fixedConjugateEmbedding H σ).toRingHom

def fixedInfinityPlace : ValuationSubring (IntermediateField.fixedField H) :=
  (fixedInfinityValuation hn H σ).valuationSubring

theorem fixedInfinityValuation_eq_laurent (x : IntermediateField.fixedField H) :
    fixedInfinityValuation hn H σ x = Valued.v (fixedSplittingEmbedding hn H σ x) := rfl

def fixedIntegralClosureInclusion : FixedInfinityClosure H →ₐ[InfinityRing] InfinityClosure n where
  toFun b := ⟨fixedConjugateEmbedding H σ b.val,
    b.property.map (fixedConjugateEmbedding H σ)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  commutes' a := Subtype.ext (((fixedConjugateEmbedding H σ).restrictScalars InfinityRing).commutes a)

def fixedInfinityPrime : Ideal (FixedInfinityClosure H) :=
  (infinityPrime hn).comap (fixedIntegralClosureInclusion H σ).toRingHom

instance fixedInfinityPrime_isPrime : (fixedInfinityPrime hn H σ).IsPrime := by
  dsimp only [fixedInfinityPrime]
  infer_instance

instance fixedInfinityPrime_liesOver :
    (fixedInfinityPrime hn H σ).LiesOver inverseParameterPrime :=
  Ideal.LiesOver.of_eq_comap inverseParameterPrime (fixedIntegralClosureInclusion H σ) rfl

def fixedInfinityPrimeOver : inverseParameterPrime.primesOver (FixedInfinityClosure H) :=
  ⟨fixedInfinityPrime hn H σ, inferInstance, inferInstance⟩

theorem mem_fixedInfinityPrime_iff (b : FixedInfinityClosure H) :
    b ∈ fixedInfinityPrime hn H σ ↔ fixedInfinityValuation hn H σ b.val < 1 :=
  mem_infinityPrime_iff hn (fixedIntegralClosureInclusion H σ b)

theorem fixedInfinityClosure_mem_place (b : FixedInfinityClosure H) :
    b.val ∈ fixedInfinityPlace hn H σ :=
  infinityClosure_mem_place hn (fixedIntegralClosureInclusion H σ b)

theorem fixedInfinityPlace_ne_top : fixedInfinityPlace hn H σ ≠ ⊤ := by
  intro he
  let s : IntermediateField.fixedField H := algebraMap Base _ (RatFunc.X : Base)
  have hs : s ∈ fixedInfinityPlace hn H σ := by rw [he]; trivial
  change infinityValuation hn (fixedConjugateEmbedding H σ
    (algebraMap Base (IntermediateField.fixedField H) (algebraMap ℚ[X] Base Polynomial.X))) ≤ 1 at hs
  rw [AlgHom.commutes, infinityValuation_parameter] at hs
  have hbad : (2 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hs
  omega

local instance : IsDedekindDomain (FixedInfinityClosure H) :=
  fixedInfinityClosure_isDedekindDomain H
local instance : IsFractionRing (FixedInfinityClosure H) (IntermediateField.fixedField H) :=
  fixedInfinityClosure_isFractionRing H

def fixedInfinityHeightOne : IsDedekindDomain.HeightOneSpectrum (FixedInfinityClosure H) :=
  ⟨fixedInfinityPrime hn H σ, inferInstance, fixedInfinityPrime_ne_bot H (fixedInfinityPrimeOver hn H σ)⟩

/-- The Laurent pullback and the local ring of the contracted arithmetic
prime are the same subring of the actual fixed field. -/
theorem fixedInfinityLocalization_eq_place :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
      (IntermediateField.fixedField H) (fixedInfinityHeightOne hn H σ) = fixedInfinityPlace hn H σ := by
  apply ValuationSubring.eq_of_le_of_ne_top _ _ (fixedInfinityPlace_ne_top hn H σ)
  rintro x ⟨a, s, hs, rfl⟩
  change fixedInfinityValuation hn H σ (a.val * s.val⁻¹) ≤ 1
  rw [map_mul, map_inv₀]
  have ha : fixedInfinityValuation hn H σ a.val ≤ 1 := fixedInfinityClosure_mem_place hn H σ a
  have hsn : s ∉ fixedInfinityPrime hn H σ := hs
  have hsl : fixedInfinityValuation hn H σ s.val ≤ 1 := fixedInfinityClosure_mem_place hn H σ s
  have hse : fixedInfinityValuation hn H σ s.val = 1 :=
    le_antisymm hsl (le_of_not_gt (fun h => hsn ((mem_fixedInfinityPrime_iff hn H σ s).mpr h)))
  simpa only [hse, inv_one, mul_one] using ha


local instance : Algebra (FixedInfinityClosure H)
    (Localization.AtPrime (fixedInfinityPrime hn H σ)) := OreLocalization.instAlgebra

/-- Every element of the actual local ring is integral for the Laurent
valuation of the chosen conjugate branch. -/
theorem fixedInfinityLocal_value_mem_place
    (w : Localization.AtPrime (fixedInfinityPrime hn H σ)) :
    Localization.mapToFractionRing (IntermediateField.fixedField H)
      (fixedInfinityPrime hn H σ).primeCompl
      (Localization.AtPrime (fixedInfinityPrime hn H σ))
      (fixedInfinityPrime hn H σ).primeCompl_le_nonZeroDivisors w ∈
        fixedInfinityPlace hn H σ := by
  rw [← fixedInfinityLocalization_eq_place]
  exact (Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField
    (IntermediateField.fixedField H) (fixedInfinityPrime hn H σ).primeCompl
    (fixedInfinityPrime hn H σ).primeCompl_le_nonZeroDivisors
    (Localization.AtPrime (fixedInfinityPrime hn H σ)) _).mp ⟨w, rfl⟩

theorem fixedInfinityValuation_inverseParameter :
    fixedInfinityValuation hn H σ
      (algebraMap Base (IntermediateField.fixedField H) inverseParameter) =
        WithZero.exp (-2 : ℤ) := by
  change infinityValuation hn (fixedConjugateEmbedding H σ
    (algebraMap Base (IntermediateField.fixedField H) inverseParameter)) = _
  rw [AlgHom.commutes]
  exact infinityValuation_inverseParameter hn

/-- A multiple of the inverse parameter by an element integral at the
chosen conjugate place has strictly positive additive order there. -/
theorem fixedInfinityValuation_inverseParameter_mul_lt_one
    (w : IntermediateField.fixedField H) (hw : w ∈ fixedInfinityPlace hn H σ) :
    fixedInfinityValuation hn H σ
      (algebraMap Base (IntermediateField.fixedField H) inverseParameter * w) < 1 := by
  rw [map_mul, fixedInfinityValuation_inverseParameter]
  have hw' : fixedInfinityValuation hn H σ w ≤ 1 := hw
  calc
    WithZero.exp (-2 : ℤ) * fixedInfinityValuation hn H σ w ≤
        WithZero.exp (-2 : ℤ) * 1 := by gcongr
    _ = WithZero.exp (-2 : ℤ) := mul_one _
    _ < 1 := WithZero.exp_lt_exp.mpr (by omega : (-2 : ℤ) < 0)

end Laguerre.RungeInfinity
