import Laguerre.HermiteDiskFamily
import Mathlib.Analysis.Analytic.Order

/-!
# Removing the canceled negative odd Laurent terms

After multiplying an evaluated weighted polynomial by an even power of
the parameter, its odd part is analytic. Vanishing of its finite initial
jet gives a canonical analytic quotient. This file proves the removable
singularity, its derivative, and its odd symmetry; these are consequences
of finite Taylor conditions, not additional analytic branch assumptions.
-/

noncomputable section
namespace Laguerre.Interpolation
open Filter Set Complex
open scoped Topology

/-- The zero-valued extension of a quotient whose numerator has a zero of
order strictly greater than the denominator degree. -/
def regularizedOddQuotient (A : ℂ → ℂ) (D : ℕ) (v : ℂ) : ℂ :=
  if v=0 then 0 else A v/v^D

@[simp] theorem regularizedOddQuotient_zero (A : ℂ → ℂ) (D : ℕ) :
    regularizedOddQuotient A D 0 = 0 := by simp [regularizedOddQuotient]

theorem regularizedOddQuotient_of_ne (A : ℂ → ℂ) (D : ℕ) {v : ℂ} (hv : v≠0) :
    regularizedOddQuotient A D v = A v/v^D := by simp [regularizedOddQuotient,hv]

/-- Finite cancellation supplies both holomorphy of the quotient and its
first derivative, with the exact factorial normalization. -/
theorem regularizedOddQuotient_analytic_derivative {A : ℂ → ℂ} {D : ℕ}
    (hA : AnalyticAt ℂ A 0) (hvan : ∀ k≤D, iteratedDeriv k A 0=0) :
    AnalyticAt ℂ (regularizedOddQuotient A D) 0 ∧
      HasDerivAt (regularizedOddQuotient A D)
        (iteratedDeriv (D+1) A 0 / ((D+1).factorial:ℂ)) 0 := by
  obtain ⟨R,hR,hT⟩ := hA.exists_eventuallyEq_sum_add_pow_mul (D+1+1)
  let a : ℂ := iteratedDeriv (D+1) A 0 / ((D+1).factorial:ℂ)
  have hsum (v : ℂ) :
      (∑ k ∈ Finset.range (D+1), (v^k/(k.factorial:ℂ)) • iteratedDeriv k A 0)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [hvan k (by have := Finset.mem_range.mp hk; omega), smul_zero]
  have hform : ∀ᶠ v : ℂ in 𝓝 0, A v=v^(D+1)*a+v^(D+2)*R v := by
    filter_upwards [hT] with v hv
    rw [Finset.sum_range_succ, hsum, zero_add] at hv
    simp only [smul_eq_mul] at hv
    dsimp [a]
    convert hv using 1
    ring
  have heq : regularizedOddQuotient A D =ᶠ[𝓝 (0:ℂ)]
      (fun v => v*a+v^2*R v) := by
    filter_upwards [hform] with v hv
    by_cases hv0 : v=0
    · simp [hv0]
    · rw [regularizedOddQuotient_of_ne A D hv0, hv]
      simp only [pow_add, pow_one]
      field_simp
  have hanalytic : AnalyticAt ℂ (fun v : ℂ => v*a+v^2*R v) 0 :=
    (analyticAt_id.mul analyticAt_const).add ((analyticAt_id.pow 2).mul hR)
  refine ⟨hanalytic.congr heq.symm, ?_⟩
  have hd : HasDerivAt (fun v : ℂ => v*a+v^2*R v) a 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const a).add
      (((hasDerivAt_id (0:ℂ)).pow 2).mul hR.differentiableAt.hasDerivAt)
  exact hd.congr_of_eventuallyEq heq

/-- The local quotient extends analytically across zero on the full
domain where the cleared numerator is analytic. -/
theorem regularizedOddQuotient_analyticOnNhd {A : ℂ → ℂ} {D : ℕ} {U : Set ℂ}
    (hA : AnalyticOnNhd ℂ A U) (hvan : ∀ k≤D, iteratedDeriv k A 0=0) :
    AnalyticOnNhd ℂ (regularizedOddQuotient A D) U := by
  intro v hv
  by_cases hv0 : v=0
  · subst v
    exact (regularizedOddQuotient_analytic_derivative (hA 0 hv) hvan).1
  · apply ((hA v hv).div (analyticAt_id.pow D) (pow_ne_zero _ hv0)).congr
    filter_upwards [eventually_ne_nhds hv0] with w hw
    exact (regularizedOddQuotient_of_ne A D hw).symm

/-- Dividing an odd numerator by an even power preserves oddness,
including the explicitly defined value at the removable singularity. -/
theorem regularizedOddQuotient_odd {A : ℂ → ℂ} {D : ℕ}
    (hD : Even D) (hodd : ∀ v, A (-v)=-A v) :
    ∀ v, regularizedOddQuotient A D (-v)=-regularizedOddQuotient A D v := by
  intro v
  by_cases hv : v=0
  · simp [hv]
  · rw [regularizedOddQuotient_of_ne A D (neg_ne_zero.mpr hv),
      regularizedOddQuotient_of_ne A D hv, hodd, hD.neg_pow]
    exact neg_div _ _

/-- Even Taylor coefficients of an odd analytic germ vanish. -/
theorem iteratedDeriv_even_eq_zero_of_odd {A : ℂ → ℂ} (hodd : ∀ v, A (-v)=-A v)
    {k : ℕ} (hk : Even k) : iteratedDeriv k A 0=0 := by
  have he : (fun v : ℂ => A (-v))=(fun v : ℂ => -A v) := funext hodd
  have hd := iteratedDeriv_comp_neg k A (0:ℂ)
  rw [he, iteratedDeriv_fun_neg] at hd
  simp only [neg_zero, hk.neg_one_pow, one_smul] at hd
  linear_combination -hd/2

/-- Only the negative odd Laurent coefficients must be supplied: the
even part of the finite cancellation condition follows from oddness. -/
theorem odd_jet_vanishes_of_negative_coefficients {A : ℂ → ℂ} {D : ℕ}
    (hD : Even D) (hodd : ∀ v, A (-v)=-A v)
    (hvan : ∀ k<D, Odd k → iteratedDeriv k A 0=0) :
    ∀ k≤D, iteratedDeriv k A 0=0 := by
  intro k hk
  rcases Nat.even_or_odd k with he | ho
  · exact iteratedDeriv_even_eq_zero_of_odd hodd he
  · apply hvan k _ ho
    have hne : k≠D := by rintro rfl; exact (Nat.not_odd_iff_even.mpr hD) ho
    omega

end Laguerre.Interpolation
