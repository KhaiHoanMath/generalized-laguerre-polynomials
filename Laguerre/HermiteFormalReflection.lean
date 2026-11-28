import Laguerre.HermiteScalingField
import Laguerre.HermiteTaylorParity

/-!
# Reflection of the actual formal derivative and its reciprocal

Opposite Hermite branches satisfy the simultaneous root/parameter
reflection. In even degree their polynomial derivatives, and therefore
their reciprocal derivatives, change sign under parameter reflection.
All inverse identities use the proved nonzero constant derivative.
-/

noncomputable section
namespace Laguerre
open Polynomial
open scoped PowerSeries

namespace HermiteDiskBranch
variable {n : ℕ} {z : ℂ} (f : HermiteDiskBranch n z)

theorem opposite_formalSeries (hn : 0 < n) (g : HermiteDiskBranch n (-z)) :
    g.formalSeries = -PowerSeries.rescale (-1:ℂ) f.formalSeries := by
  ext k
  rw [map_neg,PowerSeries.coeff_rescale]
  have h := f.opposite_powerCoefficient hn g 1 k
  rw [←g.formalSeries_power_coefficient,←f.formalSeries_power_coefficient] at h
  simpa only [pow_one,pow_add,neg_one_mul,neg_mul,one_mul] using h

private theorem rescale_eval_formalPolynomial_derivative :
    PowerSeries.rescale (-1:ℂ)
        ((hermiteFormalPolynomial n).derivative.eval f.formalSeries) =
      (scaledHermitePolynomial n (-PowerSeries.X)).derivative.eval
        (PowerSeries.rescale (-1:ℂ) f.formalSeries) := by
  rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map]
  have hP : (hermiteFormalPolynomial (R:=ℂ) n).map (PowerSeries.rescale (-1:ℂ)) =
      scaledHermitePolynomial n (-PowerSeries.X) := by
    unfold hermiteFormalPolynomial scaledHermitePolynomial
    change (Polynomial.mapRingHom (PowerSeries.rescale (-1:ℂ)))
      (scaledHermiteValue n Polynomial.X (Polynomial.C PowerSeries.X))=_
    rw [map_scaledHermiteValue]
    simp only [Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C,
      PowerSeries.rescale_neg_one_X]
  rw [hP]

/-- Derivative reflection for the two actual opposite branches in even degree. -/
theorem opposite_formalPolynomial_derivative (hn : 0 < n) (heven : Even n)
    (g : HermiteDiskBranch n (-z)) :
    (hermiteFormalPolynomial n).derivative.eval g.formalSeries =
      -PowerSeries.rescale (-1:ℂ)
        ((hermiteFormalPolynomial n).derivative.eval f.formalSeries) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hs : (-1:ℂ⟦X⟧)^k = -1 := by
    have h : (-1:ℂ⟦X⟧)^(k+1)=1 := heven.neg_one_pow
    simpa only [pow_succ,mul_neg_one,neg_neg] using congrArg Neg.neg h
  rw [f.opposite_formalSeries hn g,f.rescale_eval_formalPolynomial_derivative]
  change (scaledHermitePolynomial (k+1) PowerSeries.X).derivative.eval
      (-PowerSeries.rescale (-1:ℂ) f.formalSeries)=_
  simpa only [neg_neg,hs,neg_one_mul] using
    eval_derivative_scaledHermitePolynomial_neg_neg k (-PowerSeries.X)
      (PowerSeries.rescale (-1:ℂ) f.formalSeries)

/-- The reflected reciprocal is identified by its product with the derivative. -/
theorem opposite_formalPolynomial_derivative_inverse (hn : 0 < n) (heven : Even n)
    (g : HermiteDiskBranch n (-z)) (hz : aeval z (Hermite.hermite n)=0) :
    ((hermiteFormalPolynomial n).derivative.eval g.formalSeries)⁻¹ =
      -PowerSeries.rescale (-1:ℂ)
        (((hermiteFormalPolynomial n).derivative.eval f.formalSeries)⁻¹) := by
  let δf := (hermiteFormalPolynomial n).derivative.eval f.formalSeries
  let δg := (hermiteFormalPolynomial n).derivative.eval g.formalSeries
  let σ := PowerSeries.rescale (-1:ℂ)
  have hfg : δg = -σ δf := f.opposite_formalPolynomial_derivative hn heven g
  have hunit : σ δf * σ (δf⁻¹)=1 := by
    have h := congrArg σ (f.eval_formalPolynomial_derivative_mul_inv hz)
    simpa only [map_mul,map_one] using h
  have hprod : δg * (-σ (δf⁻¹))=1 := by
    rw [hfg,neg_mul_neg]
    exact hunit
  have hconst : PowerSeries.constantCoeff δg≠0 := by
    intro hzero
    have h := congrArg PowerSeries.constantCoeff hprod
    rw [map_mul,map_one,hzero,zero_mul] at h
    exact zero_ne_one h
  apply (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
  simpa only [mul_comm] using hprod

end HermiteDiskBranch
end Laguerre
