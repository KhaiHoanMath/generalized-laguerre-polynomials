import Laguerre.FullJetNumerator
import Laguerre.PolynomialAtInfinity

/-!
# Exact infinity scaling of the reconstructed dual numerator

The finite weighted-monomial identity turns the reconstructed centered
polynomial into its actual cleared power series under `S=v⁻²` and
`Z=t/v`. Translation then returns the original Laguerre root coordinate.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial HahnSeries Finset
open scoped Classical PowerSeries LaurentSeries

variable {F : Type*} [Field F] {b D : ℕ}

/-- The formal numerator is exactly the original weighted polynomial
after clearing `v^(n-2)`, with no estimated or truncated identity. -/
theorem clearedDualNumerator_laurent (hD : Even D)
    (y : {r : FullRow b D // ¬GoodRow r} → F)
    (t : Fin (2*b) → F⟦X⟧) (i : Fin (2*b)) :
    (clearedDualNumerator y t i : F⸨X⸩) =
      HahnSeries.single ((2*b-2:ℕ):ℤ) 1 *
        (dualNumerator y).eval₂ (inverseSquareSubstitution F)
          ((t i : F⸨X⸩)*HahnSeries.single (-1:ℤ) 1) := by
  change (HahnSeries.ofPowerSeries ℤ F) (clearedDualNumerator y t i) = _
  simp only [clearedDualNumerator, dualNumerator, map_sum, map_mul, map_pow,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, inverseSquareSubstitution_C,
    inverseSquareSubstitution_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [inverseSquare_monomial_clear F _ _ _ _ (dual_weight_identity hD r)]
  rw [HahnSeries.single_pow]
  simp

/-- The same identity after translating the centered polynomial back
to the original root coordinate `X=Z-S`. -/
theorem clearedDualNumerator_laurent_translated (hD : Even D)
    (y : {r : FullRow b D // ¬GoodRow r} → F)
    (t : Fin (2*b) → F⟦X⟧) (i : Fin (2*b)) :
    (clearedDualNumerator y t i : F⸨X⸩) =
      HahnSeries.single ((2*b-2:ℕ):ℤ) 1 *
        ((dualNumerator y).comp (Polynomial.X+Polynomial.C (Polynomial.X:F[X]))).eval₂
          (inverseSquareSubstitution F)
          ((t i : F⸨X⸩)*HahnSeries.single (-1:ℤ) 1-HahnSeries.single (-2:ℤ) 1) := by
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C, inverseSquareSubstitution_X, sub_add_cancel]
  exact clearedDualNumerator_laurent hD y t i

end Laguerre.JetDuality
