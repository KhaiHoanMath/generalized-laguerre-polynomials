import Laguerre.HermiteTaylorParity

/-!
# The finite linear formula for the actual odd Laurent jets

After clearing the weighted degree, every required Taylor coefficient is
a finite linear combination of the actual branch-power coefficients.
For odd indices it is exactly the coefficient of the cleared odd part.
This is the analytic-to-finite-matrix identification needed by the
interpolation construction.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Complex Finset
open scoped PowerSeries

namespace WeightedJetPolynomial
variable {n D : ℕ} (W : WeightedJetPolynomial n D)

theorem coefficient_cleared_eq {z : ℂ} (f : HermiteDiskBranch n z) (ℓ : ℕ) :
    AnalyticTaylor.coefficient (W.cleared f.value) ℓ=
      ∑ i,∑ j,(W.coefficient i j:ℂ)*
        if D-(i.val+2*j.val)≤ℓ then
          f.powerCoefficient i.val (ℓ-(D-(i.val+2*j.val))) else 0 := by
  let a : analyticAtZero := ⟨f.value,f.analytic 0 (zero_mem_hermiteBranchDisk n)⟩
  let A : analyticAtZero := ⟨W.cleared f.value,W.analyticAt_cleared a.property⟩
  have hA : A=∑ i,∑ j,
      AnalyticTaylor.constant (W.coefficient i j:ℂ)*a^i.val*
        AnalyticTaylor.identity^(D-(i.val+2*j.val)) := by
    apply Subtype.ext
    funext v
    simp [A,a,cleared,AnalyticTaylor.constant,AnalyticTaylor.identity]
  have hseries : AnalyticTaylor.seriesHom A=
      ∑ i,∑ j,PowerSeries.C (W.coefficient i j:ℂ)*f.formalSeries^i.val*
        PowerSeries.X^(D-(i.val+2*j.val)) := by
    rw [hA]
    simp only [map_sum,map_mul,map_pow,AnalyticTaylor.seriesHom_constant,
      AnalyticTaylor.seriesHom_identity]
    rfl
  have hc := congrArg (PowerSeries.coeff ℓ) hseries
  simp only [AnalyticTaylor.coeff_seriesHom,map_sum,PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C_mul,f.formalSeries_power_coefficient] at hc
  simpa only [A,mul_ite,mul_zero] using hc

theorem coefficient_clearedOdd_eq {z : ℂ} (f : HermiteDiskBranch n z)
    {ℓ : ℕ} (hℓ : Odd ℓ) :
    AnalyticTaylor.coefficient (W.clearedOdd f.value) ℓ=
      AnalyticTaylor.coefficient (W.cleared f.value) ℓ := by
  have hA := W.analyticAt_cleared (f.analytic 0 (zero_mem_hermiteBranchDisk n))
  have hAn : AnalyticAt ℂ (fun v : ℂ => W.cleared f.value (-v)) 0 := by
    have hh : AnalyticAt ℂ (W.cleared f.value) (-(0:ℂ)) := by simpa using hA
    exact hh.comp analyticAt_id.neg
  unfold AnalyticTaylor.coefficient
  change iteratedDeriv ℓ (fun v => (W.cleared f.value v-W.cleared f.value (-v))/2) 0 /
    (ℓ.factorial:ℂ)=_
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_sub hA.contDiffAt hAn.contDiffAt]
  rw [iteratedDeriv_comp_neg]
  simp only [neg_zero,hℓ.neg_one_pow,smul_eq_mul]
  ring

/-- The actual negative and first positive odd Laurent coefficients are
given by a finite linear combination, with no formal coefficient
compatibility assumed. -/
theorem coefficient_clearedOdd_formula {z : ℂ} (f : HermiteDiskBranch n z)
    {ℓ : ℕ} (hℓ : Odd ℓ) :
    AnalyticTaylor.coefficient (W.clearedOdd f.value) ℓ=
      ∑ i,∑ j,(W.coefficient i j:ℂ)*
        if D-(i.val+2*j.val)≤ℓ then
          f.powerCoefficient i.val (ℓ-(D-(i.val+2*j.val))) else 0 := by
  rw [W.coefficient_clearedOdd_eq f hℓ,W.coefficient_cleared_eq f]

end WeightedJetPolynomial
end Laguerre.Interpolation
