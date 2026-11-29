import Laguerre.SlabHalfExtrapolation

/-!
# Logarithmic budgets for pure-torus extrapolation

When the additive degree is zero, the entire coefficient and derivative
cost can be placed in one logarithmic budget. The phase contribution then
scales as the product of the radius and the shrinking slab width.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

theorem pure_mixedGrowth_le_exp {T N : ℕ} {H G E R K : ℝ}
    (hbase : (N:ℝ)*Real.exp H*G^T≤Real.exp K) :
    mixedGrowth 0 T N H G E R≤Real.exp (K+R*E) := by
  simpa only [mixedGrowth,Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one,
    Real.exp_add] using mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg (R*E))

theorem pure_projectedGrowth_le_exp {T N : ℕ} {H G E R K δ : ℝ}
    (hbase : (N:ℝ)*Real.exp H*G^T≤Real.exp K) (hnear : R*δ≤1) :
    mixedGrowth 0 T N H G (E+δ) R≤Real.exp (K+R*E+1) := by
  apply (pure_mixedGrowth_le_exp hbase).trans
  apply Real.exp_le_exp.mpr
  nlinarith

theorem pure_perturbationGrowth_le_exp {T N : ℕ} {H G E R K δ Z : ℝ}
    (hbase : (N:ℝ)*Real.exp H*G^T≤Real.exp K)
    (hR : 0<R) (hδ : 0≤δ) (hsmall : δ≤Real.exp (-Z)) :
    mixedGrowth 0 T N H G E R*(2*R*δ)≤
      Real.exp (K+R*E+Real.log (2*R)-Z) := by
  calc
    _ ≤ Real.exp (K+R*E)*(2*R*Real.exp (-Z)) := by
      apply mul_le_mul
      · exact pure_mixedGrowth_le_exp hbase
      · exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      · positivity
      · positivity
    _ = _ := by
      simp only [sub_eq_add_neg,Real.exp_add,
        Real.exp_log (by positivity : 0<2*R)]
      ring

theorem pure_taylorGrowth_le_exp {T N Tp : ℕ} {H G E R K δ Z A A' : ℝ}
    (hbase : (N:ℝ)*Real.exp H*G^T≤Real.exp K)
    (hG : 0≤G) (hR : 0<R) (hδ : 0≤δ) (hsmall : δ≤Real.exp (-Z))
    (hA' : 0≤A') (hAA : A'≤A) (hA : 0<A) :
    A'^Tp*(mixedGrowth 0 T N H G E R*(2*R*δ))≤
      Real.exp (K+R*E+Real.log (2*R)+(Tp:ℝ)*Real.log A-Z) := by
  have hp : A'^Tp≤Real.exp ((Tp:ℝ)*Real.log A) := by
    rw [Real.exp_nat_mul,Real.exp_log hA]
    exact pow_le_pow_left₀ hA' hAA _
  calc
    _ ≤ Real.exp ((Tp:ℝ)*Real.log A)*Real.exp (K+R*E+Real.log (2*R)-Z) := by
      apply mul_le_mul hp (pure_perturbationGrowth_le_exp hbase hR hδ hsmall)
      · exact mul_nonneg
          (mixedGrowth_nonneg _ _ _ _ _ hG hR.le)
          (by positivity)
      · positivity
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end Laguerre.Slab
