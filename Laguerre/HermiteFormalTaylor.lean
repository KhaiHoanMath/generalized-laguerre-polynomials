import Laguerre.AnalyticTaylorSeries

/-!
# Formal equations for the actual Hermite Taylor series

The scaled recurrence is defined over an arbitrary commutative ring, and
the analytic Taylor homomorphism transports the actual root identity to
that recurrence in complex formal power series. The derivative inverse
has the explicit integral certificate with denominator `n!`.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter
open scoped Topology PowerSeries

/-- The scaled recurrence evaluated in any commutative ring. The arguments
are the centered root coordinate and the scaling parameter, in that order. -/
def scaledHermiteValue {R : Type*} [CommRing R] : ℕ→R→R→R
  | 0,_,_ => 1
  | 1,t,_ => t
  | n+2,t,v => (t+(n+1:ℕ)*v)*scaledHermiteValue (n+1) t v+
      (n+1:ℕ)*(1-v*t)*scaledHermiteValue n t v

theorem map_scaledHermiteValue {R S : Type*} [CommRing R] [CommRing S]
    (φ : R→+*S) (n : ℕ) (t v : R) :
    φ (scaledHermiteValue n t v)=scaledHermiteValue n (φ t) (φ v) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteValue]
  | one => simp [scaledHermiteValue]
  | more n ih ih' => simp [scaledHermiteValue,ih,ih']

theorem scaledHermiteValue_eq_eval (n : ℕ) (t v : ℂ) :
    scaledHermiteValue n t v=(hermiteScaling n v).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteValue]
  | one => simp [scaledHermiteValue]
  | more n ih ih' => simp [scaledHermiteValue,hermiteScaling_add_two,ih,ih']

theorem scaledHermiteValue_apply (n : ℕ) (f g : analyticAtZero) (v : ℂ) :
    (scaledHermiteValue n f g).val v=scaledHermiteValue n (f.val v) (g.val v) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih' =>
    change (f.val v+(n+1:ℕ)*g.val v)*(scaledHermiteValue (n+1) f g).val v+
      (n+1:ℕ)*(1-g.val v*f.val v)*(scaledHermiteValue n f g).val v=_
    rw [ih,ih']
    rfl

namespace HermiteDiskBranch
variable {n : ℕ} {z : ℂ} (f : HermiteDiskBranch n z)

/-- The formal Taylor series comes from the actual analytic branch. -/
def formalSeries : ℂ⟦X⟧ :=
  AnalyticTaylor.seriesHom ⟨f.value,f.analytic 0 (zero_mem_hermiteBranchDisk n)⟩

@[simp] theorem coeff_formalSeries (k : ℕ) :
    PowerSeries.coeff k f.formalSeries=AnalyticTaylor.coefficient f.value k :=
  AnalyticTaylor.coeff_seriesHom _ _

@[simp] theorem constantCoeff_formalSeries : PowerSeries.constantCoeff f.formalSeries=z := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_formalSeries]
  simp [AnalyticTaylor.coefficient,f.at_zero]

/-- The complete implicit equation is satisfied by the actual Taylor
series, with no coefficient recursion assumed as an additional input. -/
theorem formalSeries_isRoot : scaledHermiteValue n f.formalSeries PowerSeries.X=0 := by
  let a : analyticAtZero := ⟨f.value,f.analytic 0 (zero_mem_hermiteBranchDisk n)⟩
  let g : analyticAtZero := scaledHermiteValue n a AnalyticTaylor.identity
  have hg : g.val=ᶠ[𝓝 (0:ℂ)] (0:analyticAtZero).val := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0<1/((n:ℝ)+1) by positivity)] with v hv
    change (scaledHermiteValue n a AnalyticTaylor.identity).val v=0
    rw [scaledHermiteValue_apply]
    change scaledHermiteValue n (f.value v) v=0
    rw [scaledHermiteValue_eq_eval]
    exact (f.isRoot v hv).eq_zero
  have he := AnalyticTaylor.seriesHom_eq_of_eventuallyEq hg
  rw [map_zero] at he
  change AnalyticTaylor.seriesHom (scaledHermiteValue n a AnalyticTaylor.identity)=0 at he
  rw [map_scaledHermiteValue,AnalyticTaylor.seriesHom_identity] at he
  exact he

theorem formalSeries_power_coefficient (i k : ℕ) :
    PowerSeries.coeff k (f.formalSeries^i)=f.powerCoefficient i k := by
  let a : analyticAtZero := ⟨f.value,f.analytic 0 (zero_mem_hermiteBranchDisk n)⟩
  change PowerSeries.coeff k ((AnalyticTaylor.seriesHom a)^i)=_
  rw [←map_pow,AnalyticTaylor.coeff_seriesHom]
  rfl

end HermiteDiskBranch

namespace Hermite

/-- An explicit inverse-derivative certificate with denominator `n!`,
uniform over every commutative characteristic-zero coefficient field. -/
theorem factorial_inverse_derivative {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {z : K} (hz : aeval z (hermite n)=0) :
    aeval z (derivativeQuotient n n)=
      (n.factorial:K)/aeval z (derivative (hermite n)) := by
  apply (eq_div_iff (derivative_hermite_ne_zero_of_aeval_eq_zero hz)).mpr
  have he := aeval_iterate_derivative_hermite hz n
  rw [top_derivative_hermite,map_natCast] at he
  simpa only [mul_comm] using he.symm

/-- The derivative inverse is the value of an integer polynomial divided
by the explicitly bounded nonzero integer `n!`. -/
theorem inverse_derivative_eq_quotient {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {z : K} (hz : aeval z (hermite n)=0) :
    (aeval z (derivative (hermite n)))⁻¹=
      aeval z (derivativeQuotient n n)/(n.factorial:K) := by
  rw [factorial_inverse_derivative hz]
  have hn : (n.factorial:K)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end Hermite
end Laguerre
