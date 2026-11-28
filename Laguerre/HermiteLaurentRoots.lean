import Laguerre.HermiteScalingField
import Laguerre.PolynomialAtInfinity
import Laguerre.SymmetricPairProduct

/-!
# The actual Laguerre roots in formal Laurent series

Every formal root of the regular Hermite scaling gives a Laguerre root
at the inverse-square parameter. A complete family with distinct
constant terms gives the full linear factorization. The derivative
scales by the exact monomial of degree `n-1`.
-/

noncomputable section
namespace Laguerre
open Polynomial
open scoped PowerSeries LaurentSeries

/-- Scaling a formal centered root back to the original root coordinate. -/
def hermiteLaurentRoot {F : Type*} [Field F] (t : F⟦X⟧) : F⸨X⸩ :=
  (t : F⸨X⸩)*HahnSeries.single (-1:ℤ) 1-HahnSeries.single (-2:ℤ) 1

theorem hermiteLaurentRoot_injective {F : Type*} [Field F] :
    Function.Injective (hermiteLaurentRoot (F:=F)) := by
  intro t u h
  apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (R:=F)
  have hn : (HahnSeries.single (-1:ℤ) (1:F) : F⸨X⸩)≠0 :=
    HahnSeries.single_ne_zero one_ne_zero
  apply mul_right_cancel₀ hn
  have hh := congrArg (fun z : F⸨X⸩=>z+HahnSeries.single (-2:ℤ) 1) h
  simpa only [hermiteLaurentRoot,sub_add_cancel] using hh

/-- Distinct constant terms imply distinct unscaled Laurent roots. -/
theorem hermiteLaurentRoots_injective {F ι : Type*} [Field F]
    (t : ι→F⟦X⟧)
    (ht : Function.Injective (fun i=>PowerSeries.constantCoeff (t i))) :
    Function.Injective (fun i=>hermiteLaurentRoot (t i)) := by
  intro i j h
  apply ht
  exact congrArg PowerSeries.constantCoeff (hermiteLaurentRoot_injective h)

/-- Change of coefficients preserves the complete scaled polynomial. -/
theorem map_scaledHermitePolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (n : ℕ) (v : R) :
    (scaledHermitePolynomial n v).map f=scaledHermitePolynomial n (f v) := by
  change (Polynomial.mapRingHom f)
    (scaledHermiteValue n Polynomial.X (Polynomial.C v))=_
  rw [map_scaledHermiteValue]
  simp [scaledHermitePolynomial]

/-- A formal scaled root is an actual root of the Laurent specialization. -/
theorem hermiteLaurentRoot_eval_H {F : Type*} [Field F]
    (n : ℕ) (t : F⟦X⟧)
    (ht : (hermiteFormalPolynomial (R:=F) n).eval t=0) :
    (H n (HahnSeries.single (-2:ℤ) (1:F))).eval (hermiteLaurentRoot t)=0 := by
  have hs : scaledHermiteValue n (t:F⸨X⸩) (HahnSeries.single (1:ℤ) 1)=0 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ F) ht
    simpa only [hermiteFormalPolynomial,eval_scaledHermitePolynomial,
      map_scaledHermiteValue,HahnSeries.ofPowerSeries_X,map_zero] using h
  have hv : (HahnSeries.single (1:ℤ) (1:F) : F⸨X⸩)≠0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have he := scaledHermiteValue_eq_scaled_H n hv (t:F⸨X⸩)
  rw [hs] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero n hv)
  simpa [hermiteLaurentRoot,div_eq_mul_inv,HahnSeries.inv_single,
    HahnSeries.single_pow,nsmul_eq_mul] using hz

/-- All roots are supplied by the formal family, with no omitted factor. -/
theorem H_inverseSquare_eq_prod_hermiteLaurentRoots
    {F : Type*} [Field F] {n : ℕ} (t : Fin n→F⟦X⟧)
    (ht : Function.Injective (fun i=>PowerSeries.constantCoeff (t i)))
    (hroot : ∀i,(hermiteFormalPolynomial (R:=F) n).eval (t i)=0) :
    (H n (Polynomial.X:F[X])).map (inverseSquareSubstitution F)=
      ∏i, (Polynomial.X-Polynomial.C (hermiteLaurentRoot (t i))) := by
  rw [map_H,inverseSquareSubstitution_X]
  exact monic_eq_prod_X_sub_C_of_injective _ (monic_H _ _) (natDegree_H _ _)
    _ (hermiteLaurentRoots_injective t ht) (fun i=>hermiteLaurentRoot_eval_H n _ (hroot i))

/-- Exact Laurent clearing of the formal derivative at a centered root.
The identity itself does not require the point to be a root. -/
theorem hermiteFormalDerivative_laurent {F : Type*} [Field F]
    {n : ℕ} (hn : 1≤n) (t : F⟦X⟧) :
    (((hermiteFormalPolynomial (R:=F) n).derivative.eval t : F⟦X⟧):F⸨X⸩)=
      HahnSeries.single ((n-1:ℕ):ℤ) 1 *
        (H n (HahnSeries.single (-2:ℤ) (1:F))).derivative.eval
          (hermiteLaurentRoot t) := by
  change (HahnSeries.ofPowerSeries ℤ F)
    ((scaledHermitePolynomial n PowerSeries.X).derivative.eval t)=_
  rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,
    map_scaledHermitePolynomial,HahnSeries.ofPowerSeries_X]
  rw [eval_derivative_scaledHermitePolynomial hn (HahnSeries.single_ne_zero one_ne_zero)]
  simp [hermiteLaurentRoot,div_eq_mul_inv,HahnSeries.inv_single,
    HahnSeries.single_pow]

end Laguerre
