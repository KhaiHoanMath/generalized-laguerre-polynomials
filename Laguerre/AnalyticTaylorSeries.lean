import Laguerre.HermiteJetCoefficients
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Actual analytic Taylor series as a ring homomorphism

The coefficient convention is the usual derivative divided by factorial.
The ring-homomorphism statement connects analytic branch identities with
formal power-series algebra without assuming that their coefficients
already satisfy a symbolic implicit equation.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter
open scoped Topology PowerSeries

/-- Complex functions analytic at zero, with pointwise ring operations. -/
def analyticAtZero : Subring (ℂ→ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

namespace AnalyticTaylor

/-- Actual Taylor coefficients at zero. -/
def coefficient (f : ℂ→ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0/(k.factorial:ℂ)

theorem coefficient_add {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) : coefficient (fun v => f v+g v) k=coefficient f k+coefficient g k := by
  rw [coefficient,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]
  rfl

theorem coefficient_mul {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) : coefficient (fun v => f v*g v) k=
      ∑ i ∈ Finset.range (k+1),coefficient f i*coefficient g (k-i) := by
  rw [coefficient,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i≤k := by have := Finset.mem_range.mp hi; omega
  have hchoose : (k.choose i:ℂ)*(i.factorial:ℂ)*((k-i).factorial:ℂ)=(k.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hi0 : (i.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hk0 : ((k-i).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (k-i)
  have hkf : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold coefficient
  field_simp
  linear_combination iteratedDeriv i f 0*iteratedDeriv (k-i) g 0*hchoose

/-- Taking actual Taylor series preserves all polynomial identities. -/
def seriesHom : analyticAtZero →+* ℂ⟦X⟧ where
  toFun f := PowerSeries.mk (coefficient f.val)
  map_zero' := by
    ext k
    rw [PowerSeries.coeff_mk]
    change coefficient (fun _ : ℂ => 0) k=PowerSeries.coeff k 0
    cases k <;> simp [coefficient]
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk]
    change coefficient (fun _ : ℂ => 1) k=PowerSeries.coeff k 1
    cases k <;> simp [coefficient,iteratedDeriv_const]
  map_add' f g := by
    ext k
    simpa only [PowerSeries.coeff_mk,map_add] using! coefficient_add f.property g.property k
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [PowerSeries.coeff_mk,Nat.succ_eq_add_one] using!
      coefficient_mul f.property g.property k

@[simp] theorem coeff_seriesHom (f : analyticAtZero) (k : ℕ) :
    PowerSeries.coeff k (seriesHom f)=coefficient f.val k := by
  change PowerSeries.coeff k (PowerSeries.mk (coefficient f.val))=coefficient f.val k
  exact PowerSeries.coeff_mk k _

/-- Functions that agree as analytic germs have identical formal series. -/
theorem seriesHom_eq_of_eventuallyEq {f g : analyticAtZero}
    (h : f.val=ᶠ[𝓝 (0:ℂ)] g.val) : seriesHom f=seriesHom g := by
  ext k
  simp only [coeff_seriesHom,coefficient,h.iteratedDeriv_eq k]

def constant (c : ℂ) : analyticAtZero := ⟨fun _ => c,analyticAt_const⟩

def identity : analyticAtZero := ⟨id,analyticAt_id⟩

@[simp] theorem seriesHom_constant (c : ℂ) : seriesHom (constant c)=PowerSeries.C c := by
  ext k
  cases k <;> simp [coefficient,constant,iteratedDeriv_const]

@[simp] theorem seriesHom_identity : seriesHom identity=(PowerSeries.X:ℂ⟦X⟧) := by
  ext k
  simp [coefficient,identity,iteratedDeriv_id,PowerSeries.coeff_X]
  split_ifs <;> simp_all

end AnalyticTaylor
end Laguerre
