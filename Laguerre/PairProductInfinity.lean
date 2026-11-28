import Laguerre.SymmetricPairProduct
import Laguerre.PolynomialAtInfinity

/-!
# Clearing the ordered-pair product at infinity

This file keeps track of every clearing exponent in the symmetric
product argument. The two families may be arbitrary formal power
series; no root or cancellation property is built into the definitions.
-/

noncomputable section
namespace Laguerre
open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries

variable (F : Type*) [Field F]

/-- The exact common clearing exponent of a pair product. -/
theorem symmetricPairProduct_laurent_clear {ι : Type*} [Fintype ι]
    (u d : ι → F⟦X⟧) (a b : ι → F⸨X⸩) (c e : ℕ)
    (hu : ∀ i, (u i : F⸨X⸩) = HahnSeries.single (c:ℤ) 1*a i)
    (hd : ∀ i, (d i : F⸨X⸩) = HahnSeries.single (e:ℤ) 1*b i) :
    ((symmetricPairProduct u d : F⟦X⟧) : F⸨X⸩) =
      HahnSeries.single (((c+e)*(Fintype.card ι*(Fintype.card ι-1)):ℕ):ℤ) 1 *
        symmetricPairProduct a b := by
  change (HahnSeries.ofPowerSeries ℤ F) (symmetricPairProduct u d) = _
  rw [map_symmetricPairProduct]
  simp only [Function.comp_def]
  simp_rw [hu, hd]
  rw [symmetricPairProduct_mul, HahnSeries.single_mul_single, one_mul,
    HahnSeries.single_pow]
  simp only [nsmul_eq_mul, one_pow, Nat.cast_mul, Nat.cast_add]
  congr 2
  simp only [mul_comm]

/-- Sufficient cancellation in a cleared symmetric pair product forces
the corresponding parameter polynomial to be zero. -/
theorem polynomial_eq_zero_of_pairProduct_order {ι : Type*} [Fintype ι]
    (P : F[X]) (u d : ι → F⟦X⟧) (a b : ι → F⸨X⸩) (c e : ℕ)
    (hP : inverseSquareSubstitution F P = symmetricPairProduct a b)
    (hu : ∀ i, (u i : F⸨X⸩) = HahnSeries.single (c:ℤ) 1*a i)
    (hd : ∀ i, (d i : F⸨X⸩) = HahnSeries.single (e:ℤ) 1*b i)
    (hdiv : PowerSeries.X^((c+e)*(Fintype.card ι*(Fintype.card ι-1))+1) ∣
      symmetricPairProduct u d) : P = 0 := by
  apply polynomial_eq_zero_of_cleared_inverseSquare F P (symmetricPairProduct u d)
    ((c+e)*(Fintype.card ι*(Fintype.card ι-1)))
  · rw [symmetricPairProduct_laurent_clear F u d a b c e hu hd, hP]
  · exact hdiv

/-- With `D=2*n^2`, the cancellation order from the opposite pairs
strictly exceeds the clearing order. The surplus is `5*n^2`. -/
theorem pairProduct_clearing_lt_jet_order {n : ℕ} (hn : 3 ≤ n) :
    ((n-2)+(n-1))*(n*(n-1))+1 ≤ n*(2*n^2+3) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  rw [show k+3-2=k+1 by omega, show k+3-1=k+2 by omega]
  nlinarith

end Laguerre
