import Laguerre.RungeLaguerreInfinityInertia
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.Integral

/-!
# The arithmetic prime underlying the infinity place

We use the actual inverse-parameter ring `ℚ[S⁻¹]` inside `ℚ(S)`. Its
integral closure in the canonical generic splitting field maps into the
constructed valuation ring. Contracting the maximal ideal produces an
arithmetic prime, and localizing at that prime recovers the valuation ring.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries Classical Pointwise

local instance : Algebra ℚ Base := RatFunc.instAlgebraOfPolynomial ℚ ℚ

def inverseParameter : Base := (RatFunc.X : Base)⁻¹

abbrev inverseParameterRing : Subalgebra ℚ Base := Algebra.adjoin ℚ {inverseParameter}
abbrev InfinityRing := inverseParameterRing

theorem inverseParameter_transcendental : Transcendental ℚ inverseParameter := by
  intro h
  exact RatFunc.transcendental_X (by simpa [inverseParameter] using h.inv)

def inversePolynomialEquiv : ℚ[X] ≃ₐ[ℚ] InfinityRing :=
  Polynomial.algEquivOfTranscendental ℚ inverseParameter inverseParameter_transcendental

instance : IsPrincipalIdealRing InfinityRing :=
  IsPrincipalIdealRing.of_surjective inversePolynomialEquiv.toRingHom
    inversePolynomialEquiv.surjective

instance : IsDedekindDomain InfinityRing := inferInstance

theorem inverseParameter_field_adjoin : IntermediateField.adjoin ℚ {inverseParameter} = ⊤ := by
  have hX : IntermediateField.adjoin ℚ {(RatFunc.X : Base)} = ⊤ :=
    eq_top_iff.mpr fun g _ => (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨g.num, g.denom, by simp⟩
  apply top_unique
  rw [← hX]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hx' : x = RatFunc.X := Set.mem_singleton_iff.mp hx
  subst x
  have hi := (IntermediateField.adjoin ℚ {inverseParameter}).inv_mem
    (IntermediateField.subset_adjoin ℚ {inverseParameter} (Set.mem_singleton inverseParameter))
  simp only [inverseParameter, inv_inv] at hi
  exact hi

instance : IsFractionRing InfinityRing Base := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ {inverseParameter} := by
    rw [inverseParameter_field_adjoin]
    trivial
  obtain ⟨a, ha, b, hb, h⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

abbrev InfinityClosure (n : ℕ) := integralClosure InfinityRing (GenericField n)

instance (n : ℕ) : IsFractionRing (InfinityClosure n) (GenericField n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    InfinityRing Base (GenericField n) (InfinityClosure n)

instance (n : ℕ) : IsDedekindDomain (InfinityClosure n) :=
  integralClosure.isDedekindDomain InfinityRing Base (GenericField n)

@[simp] theorem baseEmbedding_rat (c : ℚ) :
    baseEmbedding (algebraMap ℚ Base c) = HahnSeries.C (c : ℂ) := by
  have hc : algebraMap ℚ Base c = algebraMap ℚ[X] Base (Polynomial.C c) := rfl
  rw [hc]
  change baseEmbedding (algebraMap ℚ[X] Base (Polynomial.C c)) = _
  rw [baseEmbedding_polynomial]
  change inverseSquareSubstitution ℂ (Polynomial.map (algebraMap ℚ ℂ) (Polynomial.C c)) = _
  simp

@[simp] theorem baseEmbedding_inverseParameter :
    baseEmbedding inverseParameter = HahnSeries.single (2 : ℤ) (1 : ℂ) := by
  change baseEmbedding ((algebraMap ℚ[X] Base Polynomial.X)⁻¹) = _
  rw [map_inv₀, baseEmbedding_X, HahnSeries.inv_single]
  simp

/-- Polynomial substitution at the inverse parameter has only nonnegative
even Laurent exponents. -/
def inversePolynomialSeries : ℚ[X] →+* ℂ⟦X⟧ :=
  Polynomial.eval₂RingHom ((PowerSeries.C).comp (algebraMap ℚ ℂ)) (PowerSeries.X ^ 2)

theorem inversePolynomialSeries_embedding (P : ℚ[X]) :
    (inversePolynomialSeries P : ℂ⸨X⸩) =
      baseEmbedding (inversePolynomialEquiv P).val := by
  have he : (HahnSeries.ofPowerSeries ℤ ℂ).comp inversePolynomialSeries =
      baseEmbedding.comp (inverseParameterRing.val.toRingHom.comp
        inversePolynomialEquiv.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro c
      change ((inversePolynomialSeries (Polynomial.C c) : ℂ⟦X⟧) : ℂ⸨X⸩) = _
      change ((inversePolynomialSeries (Polynomial.C c) : ℂ⟦X⟧) : ℂ⸨X⸩) =
        baseEmbedding (inversePolynomialEquiv (Polynomial.C c)).val
      change ((inversePolynomialSeries (Polynomial.C c) : ℂ⟦X⟧) : ℂ⸨X⸩) =
        baseEmbedding ((aeval (⟨inverseParameter, Algebra.subset_adjoin
          (Set.mem_singleton inverseParameter)⟩ : InfinityRing)) (Polynomial.C c)).val
      simp [inversePolynomialSeries, Polynomial.coe_eval₂RingHom]
    · change ((inversePolynomialSeries Polynomial.X : ℂ⟦X⟧) : ℂ⸨X⸩) = _
      change ((inversePolynomialSeries Polynomial.X : ℂ⟦X⟧) : ℂ⸨X⸩) =
        baseEmbedding ((aeval (⟨inverseParameter, Algebra.subset_adjoin
          (Set.mem_singleton inverseParameter)⟩ : InfinityRing)) Polynomial.X).val
      erw [Polynomial.aeval_X]
      simp [inversePolynomialSeries, Polynomial.coe_eval₂RingHom,
        HahnSeries.ofPowerSeries_X_pow]
  exact RingHom.congr_fun he P

theorem inverseRing_mem_place {n : ℕ} (hn : 0 < n) (a : InfinityRing) :
    algebraMap InfinityRing (GenericField n) a ∈ infinityPlace hn := by
  obtain ⟨P, rfl⟩ := inversePolynomialEquiv.surjective a
  change Valued.v (splittingEmbedding hn
    (algebraMap Base (GenericField n) (inversePolynomialEquiv P).val)) ≤ 1
  rw [AlgHom.commutes]
  change Valued.v (baseEmbedding (inversePolynomialEquiv P).val) ≤ 1
  rw [← inversePolynomialSeries_embedding]
  exact (LaurentSeries.val_le_one_iff_eq_coe ℂ _).mpr ⟨_, rfl⟩

def inverseRingToPlace {n : ℕ} (hn : 0 < n) : InfinityRing →+* infinityPlace hn where
  toFun a := ⟨algebraMap InfinityRing (GenericField n) a, inverseRing_mem_place hn a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem infinityClosure_mem_place {n : ℕ} (hn : 0 < n) (b : InfinityClosure n) :
    b.val ∈ infinityPlace hn := by
  have hi : IsIntegral (infinityPlace hn) b.val :=
    b.property.map_of_comp_eq (inverseRingToPlace hn) (RingHom.id (GenericField n))
      (by ext a; rfl)
  exact (Valuation.valuationSubring.integers (infinityValuation hn)).isIntegral_iff_v_le_one.mp hi

def integralClosureToPlace {n : ℕ} (hn : 0 < n) : InfinityClosure n →+* infinityPlace hn where
  toFun b := ⟨b.val, infinityClosure_mem_place hn b⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The actual prime obtained by contracting the infinity maximal ideal. -/
def infinityPrime {n : ℕ} (hn : 0 < n) : Ideal (InfinityClosure n) :=
  (IsLocalRing.maximalIdeal (infinityPlace hn)).comap (integralClosureToPlace hn)

instance infinityPrime_isPrime {n : ℕ} (hn : 0 < n) : (infinityPrime hn).IsPrime := by
  dsimp only [infinityPrime]
  infer_instance

theorem mem_infinityPrime_iff {n : ℕ} (hn : 0 < n) (b : InfinityClosure n) :
    b ∈ infinityPrime hn ↔ infinityValuation hn b.val < 1 := by
  exact Valuation.mem_maximalIdeal_iff (K := GenericField n) (v := infinityValuation hn)

def inverseParameterElement : InfinityRing :=
  ⟨inverseParameter, Algebra.subset_adjoin (Set.mem_singleton inverseParameter)⟩

theorem infinityValuation_inverseParameter {n : ℕ} (hn : 0 < n) :
    infinityValuation hn (algebraMap InfinityRing (GenericField n) inverseParameterElement) =
      WithZero.exp (-2 : ℤ) := by
  change Valued.v (splittingEmbedding hn (algebraMap Base (GenericField n) inverseParameter)) = _
  rw [AlgHom.commutes]
  change Valued.v (baseEmbedding inverseParameter) = _
  rw [baseEmbedding_inverseParameter]
  exact LaurentSeries.valuation_single_zpow ℂ 2

theorem infinityPrime_ne_bot {n : ℕ} (hn : 0 < n) : infinityPrime hn ≠ ⊥ := by
  intro he
  let b := algebraMap InfinityRing (InfinityClosure n) inverseParameterElement
  have hb : b ∈ infinityPrime hn := by
    rw [mem_infinityPrime_iff]
    change infinityValuation hn
      (algebraMap InfinityRing (GenericField n) inverseParameterElement) < 1
    rw [infinityValuation_inverseParameter]
    exact (WithZero.exp_lt_exp).mpr (by omega : (-2 : ℤ) < 0)
  have hb0 : b = 0 := by simpa only [he, Ideal.mem_bot] using hb
  have hv := infinityValuation_inverseParameter hn
  change infinityValuation hn b.val = _ at hv
  rw [hb0] at hv
  change infinityValuation hn 0 = WithZero.exp (-2 : ℤ) at hv
  rw [map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

def infinityHeightOne {n : ℕ} (hn : 0 < n) :
    IsDedekindDomain.HeightOneSpectrum (InfinityClosure n) :=
  ⟨infinityPrime hn, inferInstance, infinityPrime_ne_bot hn⟩

theorem infinityPlace_ne_top {n : ℕ} (hn : 0 < n) : infinityPlace hn ≠ ⊤ := by
  intro he
  have hm : parameter n ∈ infinityPlace hn := by rw [he]; trivial
  change infinityValuation hn (parameter n) ≤ 1 at hm
  change infinityValuation hn (algebraMap Base (GenericField n)
    (algebraMap ℚ[X] Base Polynomial.X)) ≤ 1 at hm
  rw [infinityValuation_parameter] at hm
  have hbad : (2 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hm
  omega

theorem infinityLocalization_le_place {n : ℕ} (hn : 0 < n) :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
      (GenericField n) (infinityHeightOne hn) ≤ infinityPlace hn := by
  rintro x ⟨a, s, hs, rfl⟩
  change infinityValuation hn (a.val * s.val⁻¹) ≤ 1
  rw [map_mul, map_inv₀]
  have ha : infinityValuation hn a.val ≤ 1 := infinityClosure_mem_place hn a
  have hsn : s ∉ infinityPrime hn := hs
  have hsl : infinityValuation hn s.val ≤ 1 := infinityClosure_mem_place hn s
  have hse : infinityValuation hn s.val = 1 :=
    le_antisymm hsl (le_of_not_gt (fun h => hsn ((mem_infinityPrime_iff hn s).mpr h)))
  simpa only [hse, inv_one, mul_one] using ha

/-- The prime localization and the constructed Laurent valuation ring are
the same subring of the actual canonical splitting field. -/
theorem infinityLocalization_eq_place {n : ℕ} (hn : 0 < n) :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
      (GenericField n) (infinityHeightOne hn) = infinityPlace hn :=
  ValuationSubring.eq_of_le_of_ne_top _ (infinityLocalization_le_place hn)
    (infinityPlace_ne_top hn)

theorem inversePolynomialSeries_constant (P : ℚ[X]) :
    PowerSeries.constantCoeff (inversePolynomialSeries P) = (P.coeff 0 : ℂ) := by
  have he : PowerSeries.constantCoeff.comp inversePolynomialSeries =
      (algebraMap ℚ ℂ).comp Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [inversePolynomialSeries, Polynomial.coe_eval₂RingHom]
    · simp [inversePolynomialSeries, Polynomial.coe_eval₂RingHom]
  exact RingHom.congr_fun he P

theorem powerSeries_valuation_lt_one_iff (f : ℂ⟦X⟧) :
    Valued.v (f : ℂ⸨X⸩) < (1 : WithZero (Multiplicative ℤ)) ↔
      PowerSeries.constantCoeff f = 0 := by
  change (PowerSeries.idealX ℂ).valuation ℂ⸨X⸩
    (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ f) < 1 ↔ _
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  change f ∈ Ideal.span {PowerSeries.X} ↔ _
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- The point `S⁻¹=0` in the inverse-parameter affine chart. -/
def inverseParameterPrime : Ideal InfinityRing :=
  RingHom.ker (Polynomial.constantCoeff.comp inversePolynomialEquiv.symm.toRingHom)

instance inverseParameterPrime_isPrime : inverseParameterPrime.IsPrime := RingHom.ker_isPrime _

theorem inverseParameterPrime_mem_iff (a : InfinityRing) :
    a ∈ inverseParameterPrime ↔ (inversePolynomialEquiv.symm a).coeff 0 = 0 := Iff.rfl

theorem infinityPrime_liesOver {n : ℕ} (hn : 0 < n) :
    (infinityPrime hn).LiesOver inverseParameterPrime := by
  constructor
  ext a
  rw [Ideal.mem_under, mem_infinityPrime_iff, inverseParameterPrime_mem_iff]
  obtain ⟨P, rfl⟩ := inversePolynomialEquiv.surjective a
  symm
  change infinityValuation hn (algebraMap InfinityRing (GenericField n)
    (inversePolynomialEquiv P)) < 1 ↔ _
  change Valued.v (splittingEmbedding hn (algebraMap Base (GenericField n)
    (inversePolynomialEquiv P).val)) < 1 ↔ _
  rw [AlgHom.commutes]
  change Valued.v (baseEmbedding (inversePolynomialEquiv P).val) < 1 ↔ _
  rw [← inversePolynomialSeries_embedding, powerSeries_valuation_lt_one_iff,
    inversePolynomialSeries_constant, AlgEquiv.symm_apply_apply]
  exact Rat.cast_eq_zero

instance {n : ℕ} (hn : 0 < n) : (infinityPrime hn).LiesOver inverseParameterPrime :=
  infinityPrime_liesOver hn

theorem primeStabilizer_mem_iff {n : ℕ} (hn : 0 < n)
    (g : Gal(GenericField n / Base))
    (hg : g ∈ MulAction.stabilizer (Gal(GenericField n / Base)) (infinityPrime hn))
    (b : InfinityClosure n) : g • b ∈ infinityPrime hn ↔ b ∈ infinityPrime hn := by
  have he : g • infinityPrime hn = infinityPrime hn := hg
  have hm : g • b ∈ g • infinityPrime hn ↔ b ∈ infinityPrime hn :=
    Ideal.smul_mem_pointwise_smul_iff
  simpa only [he] using hm

theorem primeStabilizer_preserves_place {n : ℕ} (hn : 0 < n)
    (g : Gal(GenericField n / Base))
    (hg : g ∈ MulAction.stabilizer (Gal(GenericField n / Base)) (infinityPrime hn))
    (x : GenericField n) (hx : x ∈ infinityPlace hn) : g x ∈ infinityPlace hn := by
  rw [← infinityLocalization_eq_place] at hx ⊢
  obtain ⟨a, s, hs, h⟩ := hx
  refine ⟨g • a, g • s, ?_, ?_⟩
  · change g • s ∉ infinityPrime hn
    exact (primeStabilizer_mem_iff hn g hg s).not.mpr hs
  · change g x = g a.val * (g s.val)⁻¹
    rw [h, map_mul, map_inv₀]
    rfl

/-- The ideal-theoretic decomposition group is exactly the stabilizer of
the concrete valuation ring. -/
theorem primeStabilizer_eq_decomposition {n : ℕ} (hn : 0 < n) :
    MulAction.stabilizer (Gal(GenericField n / Base)) (infinityPrime hn) =
      (infinityPlace hn).decompositionSubgroup Base := by
  apply le_antisymm
  · intro g hg
    change g • infinityPlace hn = infinityPlace hn
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · intro hx
      have h := primeStabilizer_preserves_place hn g hg (g⁻¹ x) hx
      simpa using h
    · intro hx
      exact primeStabilizer_preserves_place hn g⁻¹
        ((MulAction.stabilizer (Gal(GenericField n / Base)) (infinityPrime hn)).inv_mem hg) x hx
  · intro g hg
    have hv : ((infinityValuation hn).comap g.toRingHom).IsEquiv (infinityValuation hn) :=
      Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => decomposition_mem_iff hn ⟨g, hg⟩ x)
    have hm (b : InfinityClosure n) : g • b ∈ infinityPrime hn ↔ b ∈ infinityPrime hn := by
      rw [mem_infinityPrime_iff, mem_infinityPrime_iff]
      exact hv.lt_one_iff_lt_one (x := b.val)
    change g • infinityPrime hn = infinityPrime hn
    ext b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hh := hm (g⁻¹ • b)
    simpa only [smul_inv_smul] using hh.symm

end Laguerre.RungeInfinity
