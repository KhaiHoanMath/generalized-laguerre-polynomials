import Laguerre.PolynomialAtInfinity
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.Normal.Basic

/-!
# The ramified Laurent coordinate at Laguerre infinity

The substitution `S = v⁻²` extends injectively from polynomials to the
rational function field. The coordinate reflection `v ↦ -v` is an actual
Laurent-field automorphism fixing that image. It preserves the valuation
ring and induces the identity on its residue field, expressed here by
the strict valuation bound on its difference from the identity.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries

variable (F : Type*) [Field F]

/-- Reflection of the uniformizer, extended from power series to their
fraction field. -/
def reflectionHom : F⸨X⸩ →+* F⸨X⸩ :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ F).comp
      (PowerSeries.rescale (-1 : F)))
    ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)).comp
      (PowerSeries.rescale_injective (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))))

@[simp] theorem reflectionHom_coe (f : F⟦X⟧) :
    reflectionHom F (f : F⸨X⸩) = (PowerSeries.rescale (-1 : F) f : F⸨X⸩) := by
  exact IsFractionRing.lift_algebraMap _ f

theorem reflectionHom_involutive : Function.Involutive (reflectionHom F) := by
  have he : (reflectionHom F).comp (reflectionHom F) = RingHom.id F⸨X⸩ := by
    apply IsFractionRing.ringHom_ext (A := F⟦X⟧)
    intro f
    change reflectionHom F (reflectionHom F (f : F⸨X⸩)) = (f : F⸨X⸩)
    simp only [reflectionHom_coe]
    rw [PowerSeries.rescale_rescale]
    simp
  exact fun x => RingHom.congr_fun he x

/-- The Laurent-field automorphism induced by `v ↦ -v`. -/
def reflection : F⸨X⸩ ≃+* F⸨X⸩ :=
  { reflectionHom F with
    invFun := reflectionHom F
    left_inv := reflectionHom_involutive F
    right_inv := reflectionHom_involutive F }

@[simp] theorem reflection_coe (f : F⟦X⟧) :
    reflection F (f : F⸨X⸩) = (PowerSeries.rescale (-1 : F) f : F⸨X⸩) :=
  reflectionHom_coe F f

@[simp] theorem reflection_involutive (x : F⸨X⸩) :
    reflection F (reflection F x) = x := reflectionHom_involutive F x

@[simp] theorem reflection_C (c : F) :
    reflection F (HahnSeries.C c) = HahnSeries.C c := by
  have hc : HahnSeries.C c = (PowerSeries.C c : F⸨X⸩) := by simp
  rw [hc, reflection_coe]
  congr 1
  ext k
  by_cases hk : k = 0 <;> simp [PowerSeries.coeff_C, hk]

@[simp] theorem reflection_single_one :
    reflection F (HahnSeries.single (1 : ℤ) (1 : F)) =
      -HahnSeries.single (1 : ℤ) (1 : F) := by
  have hx : (HahnSeries.single (1 : ℤ) (1 : F) : F⸨X⸩) =
      (PowerSeries.X : F⟦X⟧) := by simp
  rw [hx, reflection_coe, PowerSeries.rescale_neg_one_X]
  simp

@[simp] theorem reflection_single_neg_one :
    reflection F (HahnSeries.single (-1 : ℤ) (1 : F)) =
      -HahnSeries.single (-1 : ℤ) (1 : F) := by
  have hx : (HahnSeries.single (-1 : ℤ) (1 : F) : F⸨X⸩) =
      (HahnSeries.single (1 : ℤ) (1 : F))⁻¹ := by simp [HahnSeries.inv_single]
  rw [hx, map_inv₀, reflection_single_one, inv_neg]

@[simp] theorem reflection_single_neg_two :
    reflection F (HahnSeries.single (-2 : ℤ) (1 : F)) =
      HahnSeries.single (-2 : ℤ) (1 : F) := by
  have hx : (HahnSeries.single (-2 : ℤ) (1 : F) : F⸨X⸩) =
      (HahnSeries.single (-1 : ℤ) (1 : F))^2 := by simp [HahnSeries.single_pow]
  rw [hx, map_pow, reflection_single_neg_one, neg_sq]

theorem reflection_inverseSquareSubstitution (P : F[X]) :
    reflection F (inverseSquareSubstitution F P) = inverseSquareSubstitution F P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial k c =>
    simp only [inverseSquareSubstitution, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial, map_mul,
      map_pow, reflection_C, reflection_single_neg_two]

/-- The actual inverse-square embedding of the rational parameter field. -/
def parameterEmbedding : RatFunc F →+* F⸨X⸩ :=
  IsFractionRing.lift (inverseSquareSubstitution_injective F)

@[simp] theorem parameterEmbedding_algebraMap (P : F[X]) :
    parameterEmbedding F (algebraMap F[X] (RatFunc F) P) =
      inverseSquareSubstitution F P := IsFractionRing.lift_algebraMap _ P

theorem reflection_parameterEmbedding (x : RatFunc F) :
    reflection F (parameterEmbedding F x) = parameterEmbedding F x := by
  have he : (reflection F).toRingHom.comp (parameterEmbedding F) = parameterEmbedding F := by
    apply IsFractionRing.ringHom_ext (A := F[X])
    intro P
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      parameterEmbedding_algebraMap] using reflection_inverseSquareSubstitution F P
  exact RingHom.congr_fun he x

theorem reflection_preserves_integer (x : F⸨X⸩) :
    Valued.v (reflection F x) ≤ (1 : WithZero (Multiplicative ℤ)) ↔
      Valued.v x ≤ (1 : WithZero (Multiplicative ℤ)) := by
  have hforward (x : F⸨X⸩) (hx : Valued.v x ≤ (1 : WithZero (Multiplicative ℤ))) :
      Valued.v (reflection F x) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe F x).mp hx
    rw [reflection_coe, LaurentSeries.val_le_one_iff_eq_coe]
    exact ⟨_, rfl⟩
  exact ⟨fun h => by simpa using hforward _ h, hforward x⟩

/-- Reflection acts trivially on the residue of every integral Laurent
series. This is a strict valuation statement, not a residue-action input. -/
theorem reflection_sub_valuation_lt_one (x : F⸨X⸩)
    (hx : Valued.v x ≤ (1 : WithZero (Multiplicative ℤ))) :
    Valued.v (reflection F x - x) < (1 : WithZero (Multiplicative ℤ)) := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe F x).mp hx
  rw [reflection_coe, ← map_sub]
  have hbound := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero F
    (d := 1) (PowerSeries.rescale (-1 : F) f - f)).mpr
    (fun k hk => by
      have hk0 : k = 0 := by omega
      simp only [hk0, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul, sub_self])
  apply lt_of_le_of_lt hbound
  change WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ)
  exact WithZero.exp_lt_exp.mpr (by norm_num)

end Laguerre.RungeInfinity
