import Laguerre.GenericPairNonvanishing
import Laguerre.PairProductInfinity
import Laguerre.FullJetNumeratorScaling
import Laguerre.HermiteLaurentRoots

/-!
# The unconditional obstruction to an odd-jet annihilator

A nonzero complementary-row vector reconstructs a centered polynomial
of root degree below `n`. Its ordered-pair numerator is a nonzero
polynomial in the parameter, by the actual generic Galois action.
After `S=v⁻²`, the `n` opposite ordered pairs would force a vanishing
order larger than the exact clearing order. This contradicts the
coefficient support of a polynomial in `v⁻²`.

The pairing is required to have no fixed points: all designated factors
must occur in the off-diagonal ordered-pair product.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries

/-- No nonzero dual numerator can have the cancellation demanded by
an odd-jet annihilator, for any complete formal Hermite root family. -/
theorem dualNumerator_no_paired_high_cancellation
    {F : Type*} [Field F] [CharZero F] {b : ℕ} (hb : 2≤b)
    (t : Fin (2*b)→F⟦X⟧)
    (ht : Function.Injective (fun i=>PowerSeries.constantCoeff (t i)))
    (hroot : ∀i,(hermiteFormalPolynomial (R:=F) (2*b)).eval (t i)=0)
    (e : Fin (2*b)→Fin (2*b)) (he : ∀i,e i≠i)
    (y : {r : FullRow b (2*(2*b)^2) // ¬GoodRow r}→F) (hy : y≠0) :
    ¬∀i,PowerSeries.X^(2*(2*b)^2+3)∣
      clearedDualNumerator y t i*
        (hermiteFormalPolynomial (2*b)).derivative.eval (t (e i))+
      clearedDualNumerator y t (e i)*
        (hermiteFormalPolynomial (2*b)).derivative.eval (t i) := by
  intro hcancel
  let W := (dualNumerator y).comp (Polynomial.X+Polynomial.C (Polynomial.X:F[X]))
  let P := integralPairProduct (2*b) (H (2*b) (Polynomial.X:F[X])) W
    (H (2*b) (Polynomial.X:F[X])).derivative
  let u := clearedDualNumerator y t
  let d := fun i=>(hermiteFormalPolynomial (R:=F) (2*b)).derivative.eval (t i)
  let a := fun i=>W.eval₂ (inverseSquareSubstitution F) (hermiteLaurentRoot (t i))
  let c := fun i=>(H (2*b) (HahnSeries.single (-2:ℤ) (1:F))).derivative.eval
    (hermiteLaurentRoot (t i))
  have hn : 3≤2*b := by omega
  have hPne : P≠0 := integralPairProduct_centered_ne_zero F hn (dualNumerator y)
    (dualNumerator_ne_zero (even_two_mul _) hy)
    (dualNumerator_natDegree_lt (by omega) y)
  have hP : inverseSquareSubstitution F P=symmetricPairProduct a c := by
    have hh := integralPairProduct_specialize (inverseSquareSubstitution F) (2*b)
      (H (2*b) (Polynomial.X:F[X])) W (H (2*b) (Polynomial.X:F[X])).derivative
      (fun i=>hermiteLaurentRoot (t i))
      (H_inverseSquare_eq_prod_hermiteLaurentRoots t ht hroot)
    simpa only [P,a,c,←Polynomial.eval_map,←Polynomial.derivative_map,map_H,
      inverseSquareSubstitution_X] using hh
  have hu (i) : (u i:F⸨X⸩)=HahnSeries.single ((2*b-2:ℕ):ℤ) 1*a i :=
    clearedDualNumerator_laurent_translated (even_two_mul _) y t i
  have hd (i) : (d i:F⸨X⸩)=HahnSeries.single ((2*b-1:ℕ):ℤ) 1*c i :=
    hermiteFormalDerivative_laurent (by omega) (t i)
  have hbig : PowerSeries.X^((2*b)*(2*(2*b)^2+3))∣symmetricPairProduct u d := by
    have hh := pow_card_dvd_symmetricPairProduct u d e he
      (PowerSeries.X^(2*(2*b)^2+3)) hcancel
    simpa only [Fintype.card_fin,←pow_mul,Nat.mul_comm] using hh
  have hdiv : PowerSeries.X^(((2*b-2)+(2*b-1))*((2*b)*(2*b-1))+1)∣
      symmetricPairProduct u d :=
    (pow_dvd_pow PowerSeries.X (pairProduct_clearing_lt_jet_order hn)).trans hbig
  apply hPne
  apply polynomial_eq_zero_of_pairProduct_order F P u d a c (2*b-2) (2*b-1)
    hP hu hd
  simpa only [Fintype.card_fin] using hdiv

end Laguerre.JetDuality
