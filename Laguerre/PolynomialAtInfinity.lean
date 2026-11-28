import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring

/-!
# A polynomial cannot vanish at the inverse-square infinity parameter

The substitution `S = v⁻²` sends the coefficient of `S^k` to the
Laurent coefficient of `v^(-2*k)`. Consequently, if a cleared
specialization of a polynomial vanishes to more than the clearing
order, that polynomial is zero. The statement uses exact formal
coefficients and requires no analytic limiting argument.
-/

noncomputable section
namespace Laguerre
open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries

variable (F : Type*) [Field F]

/-- Substitution of the inverse square of the Laurent parameter. -/
def inverseSquareSubstitution : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-2 : ℤ) 1)

@[simp] theorem inverseSquareSubstitution_C (c : F) :
    inverseSquareSubstitution F (Polynomial.C c) = HahnSeries.C c :=
  Polynomial.eval₂_C _ _

@[simp] theorem inverseSquareSubstitution_X :
    inverseSquareSubstitution F Polynomial.X = HahnSeries.single (-2:ℤ) 1 :=
  Polynomial.eval₂_X _ _

/-- Clearing a weighted monomial is an exact Laurent monomial identity. -/
theorem inverseSquare_monomial_clear (q a j e : ℕ) (hweight : a+2*j+e=q)
    (c : F) (t : F⸨X⸩) :
    HahnSeries.single (q:ℤ) 1 *
      (HahnSeries.C c * (HahnSeries.single (-2:ℤ) 1)^j *
        (t*HahnSeries.single (-1:ℤ) 1)^a) =
      HahnSeries.C c * HahnSeries.single (e:ℤ) 1 * t^a := by
  have hm : (HahnSeries.single (q:ℤ) 1 : F⸨X⸩) *
      (HahnSeries.single (-2:ℤ) 1)^j * (HahnSeries.single (-1:ℤ) 1)^a =
        HahnSeries.single (e:ℤ) 1 := by
    simp only [HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul,
      nsmul_eq_mul]
    have hw : (a:ℤ)+2*(j:ℤ)+(e:ℤ)=(q:ℤ) := by exact_mod_cast hweight
    have he : (q:ℤ)+(j:ℤ)*(-2)+(a:ℤ)*(-1)=(e:ℤ) := by omega
    rw [he]
  rw [mul_pow]
  calc
    _ = HahnSeries.C c *
      (HahnSeries.single (q:ℤ) 1 * (HahnSeries.single (-2:ℤ) 1)^j *
        (HahnSeries.single (-1:ℤ) 1)^a) * t^a := by ring
    _ = _ := by rw [hm]

/-- The original coefficients occur at the nonpositive even powers. -/
theorem inverseSquareSubstitution_coeff (P : F[X]) (k : ℕ) :
    (inverseSquareSubstitution F P).coeff (-2*(k:ℤ)) = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, ihP, ihQ]
  | monomial i a =>
    change ((Polynomial.monomial i a).eval₂ HahnSeries.C
      (HahnSeries.single (-2:ℤ) 1)).coeff (-2*(k:ℤ)) = _
    simp only [Polynomial.eval₂_monomial, HahnSeries.C_apply, HahnSeries.single_pow,
      HahnSeries.single_mul_single, one_pow, mul_one, zero_add, nsmul_eq_mul]
    rw [HahnSeries.coeff_single, Polynomial.coeff_monomial]
    have he' : (-2*(k:ℤ) = (i:ℤ)*(-2)) ↔ i = k := by omega
    simp only [he']

theorem inverseSquareSubstitution_injective :
    Function.Injective (inverseSquareSubstitution F) := by
  intro P Q h
  ext k
  have hc := congrArg (fun f : F⸨X⸩ => f.coeff (-2*(k:ℤ))) h
  simpa only [inverseSquareSubstitution_coeff] using hc

/-- A polynomial in `v⁻²` cannot equal a power series divisible by `v`,
unless the polynomial vanishes identically. -/
theorem polynomial_eq_zero_of_inverseSquare_positive
    (P : F[X]) (R : F⟦X⟧)
    (h : inverseSquareSubstitution F P =
      HahnSeries.single (1:ℤ) 1 * (R : F⸨X⸩)) : P = 0 := by
  ext k
  have hc := congrArg (fun f : F⸨X⸩ => f.coeff (-2*(k:ℤ))) h
  rw [inverseSquareSubstitution_coeff, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, if_pos (by omega : -2*(k:ℤ)-1 < 0)] at hc
  simpa only [Polynomial.coeff_zero] using hc

/-- The form needed for a product of cleared pair numerators: a
clearing order `M` is incompatible with vanishing to order `M+1`. -/
theorem polynomial_eq_zero_of_cleared_inverseSquare
    (P : F[X]) (Q : F⟦X⟧) (M : ℕ)
    (hclear : (Q : F⸨X⸩) =
      HahnSeries.single (M:ℤ) 1 * inverseSquareSubstitution F P)
    (hdiv : PowerSeries.X^(M+1) ∣ Q) : P = 0 := by
  obtain ⟨R,hR⟩ := hdiv
  apply polynomial_eq_zero_of_inverseSquare_positive F P R
  have he : (HahnSeries.single (M:ℤ) 1 : F⸨X⸩) * inverseSquareSubstitution F P =
      HahnSeries.single (M:ℤ) 1 * (HahnSeries.single (1:ℤ) 1 * (R : F⸨X⸩)) := by
    rw [← hclear, hR, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
      HahnSeries.single_pow]
    simp only [nsmul_eq_mul, mul_one, one_pow, ← mul_assoc, HahnSeries.single_mul_single,
      Nat.cast_add, Nat.cast_one]
  exact mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) he

end Laguerre
