import Laguerre.SlabInitialParameters
import Laguerre.SlabStageBounds
import Laguerre.ExponentialPrimeLogarithms

/-!
# Final arithmetic assembly of a scalar prime logarithm bound

The dyadic argument supplies a bound with an explicit stage error exponent.
This file absorbs that exponent into an absolute constant to the power of the
rank, proves the elementary zero- and one-prime cases, and transfers a
finite-indexed bound to the finite-prime-set interface used by the arithmetic
application. The rank-at-least-two estimate remains an explicit premise of
these assembly lemmas until the analytic construction is invoked.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

/-- A single absolute exponential absorbs both the rank and the stage factor. -/
theorem stage_error_coefficient_le {r : ℕ} (hr : 1≤r) :
    1024*(2 : ℝ)^r*(r : ℝ)+2≤(8192 : ℝ)^r := by
  have hrpow : (r : ℝ)≤(2 : ℝ)^r := by
    have hh := rank_add_one_le_two_pow r
    linarith
  have htwo : (1 : ℝ)≤2^r := one_le_pow₀ (by norm_num)
  have hfour : (1 : ℝ)≤4^r := one_le_pow₀ (by norm_num)
  have hstep : 1024*(2 : ℝ)^r*(r : ℝ)+2≤2048*(4 : ℝ)^r := by
    have hm := mul_le_mul_of_nonneg_left hrpow (show 0≤1024*(2 : ℝ)^r by positivity)
    have he : (2 : ℝ)^r*2^r=4^r := by rw [←mul_pow]; norm_num
    nlinarith only [hm,he,hfour]
  have hc : (2048 : ℝ)≤2048^r := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2048) hr
  calc
    _≤2048*(4 : ℝ)^r := hstep
    _≤(2048 : ℝ)^r*4^r := mul_le_mul_of_nonneg_right hc (by positivity)
    _=(8192 : ℝ)^r := by rw [←mul_pow]; norm_num

/-- The actual stage budget is controlled by the product of the initial scales. -/
theorem stage_error_budget_le_exponential {r : ℕ} (hr : 1≤r)
    {L X0 D Ω H : ℝ} (hL : 0≤L) (hX0 : 1≤X0)
    (hprod : L*X0≤D^r*Ω*H^4) :
    stageErrorBudget r (L*X0)+2*L≤(8192*D)^r*Ω*H^4 := by
  have hLX : 0≤L*X0 := mul_nonneg hL (zero_le_one.trans hX0)
  have hLle : L≤L*X0 := le_mul_of_one_le_right hL hX0
  have hm := mul_le_mul_of_nonneg_right (stage_error_coefficient_le hr) hLX
  have hc := mul_le_mul_of_nonneg_left hprod (show 0≤(8192 : ℝ)^r by positivity)
  unfold stageErrorBudget
  rw [mul_pow]
  nlinarith only [hm,hc,hLle]

/-- Convert the strict analytic lower bound to its logarithmic arithmetic form. -/
theorem log_form_lower_bound_of_initial_budget {r : ℕ} (hr : 1≤r)
    {L X0 D Ω H Λ : ℝ} (hL : 0≤L) (hX0 : 1≤X0)
    (hprod : L*X0≤D^r*Ω*H^4)
    (hform : Real.exp (-(stageErrorBudget r (L*X0)+2*L)) < |Λ|) :
    -((8192*D)^r*Ω*H^4)<Real.log |Λ| := by
  have habs : 0 < |Λ| := (Real.exp_pos _).trans hform
  have hh := (Real.lt_log_iff_exp_lt habs).mpr hform
  have hcost := stage_error_budget_le_exponential hr hL hX0 hprod
  linarith

/-- The single-prime case follows from integrality of its nonzero coefficient. -/
theorem prime_logarithm_rank_one {C B : ℝ} (hC : 2≤C) (hB : 1≤B)
    (p : ℕ) (hp : p.Prime) (b : ℤ) (hb : b≠0) :
    -(C*Real.log p*(1+Real.log B+Real.log p)^4)<
      Real.log |(b : ℝ)*Real.log p| := by
  have hpHalf := prime_log_ge_half p hp
  have hp0 : 0<Real.log p := by linarith
  have hb1 : (1 : ℝ)≤|(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
  have habs : (1 : ℝ)/2≤|(b : ℝ)*Real.log p| := by
    rw [abs_mul,abs_of_pos hp0]
    nlinarith only [hb1,hpHalf]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ)<1/2) habs
  have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ)<2) (by norm_num : (2 : ℝ)≠1)
  have hhalf : Real.log ((1 : ℝ)/2)= -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [hhalf] at hlog
  have hB0 := Real.log_nonneg hB
  have hH : 1≤1+Real.log B+Real.log p := by linarith
  have hH4 : 1≤(1+Real.log B+Real.log p)^4 := one_le_pow₀ hH
  have hprod : 1≤C*Real.log p := by nlinarith only [hC,hpHalf]
  have hprod4 : 1≤C*Real.log p*(1+Real.log B+Real.log p)^4 :=
    one_le_mul_of_one_le_of_one_le hprod hH4
  linarith

/-- Add the empty- and single-prime cases to an estimate for higher ranks. -/
theorem fin_prime_logarithm_estimate_of_rank_ge_two {C : ℝ} (hC : 2≤C)
    (hlarge : ∀ (r : ℕ),2≤r → ∀ (p : Fin r → ℕ),
      (∀ i,(p i).Prime) → Function.Injective p → ∀ (b : Fin r → ℤ) (B : ℝ),
      1≤B → (∀ i,|(b i : ℝ)|≤B) →
      (∑ i,(b i : ℝ)*Real.log (p i))≠0 →
      -(C^r*primeHeightProduct p*(primeHeightBudget p B)^4)<
        Real.log |∑ i,(b i : ℝ)*Real.log (p i)|)
    (r : ℕ) (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (b : Fin r → ℤ) (B : ℝ) (hB : 1≤B) (hb : ∀ i,|(b i : ℝ)|≤B)
    (hne : (∑ i,(b i : ℝ)*Real.log (p i))≠0) :
    -(C^r*primeHeightProduct p*(primeHeightBudget p B)^4)<
      Real.log |∑ i,(b i : ℝ)*Real.log (p i)| := by
  rcases r with _|r
  · simp at hne
  rcases r with _|r
  · have hsum : (∑ i,(b i : ℝ)*Real.log (p i))=(b 0 : ℝ)*Real.log (p 0) :=
      Fin.sum_univ_one _
    have hsum' : (∑ i,Real.log (p i))=Real.log (p 0) := Fin.sum_univ_one _
    have hprod : (∏ i,Real.log (p i))=Real.log (p 0) := Fin.prod_univ_one _
    rw [hsum] at hne
    have hb0 : b 0≠0 := by
      intro hz
      simp only [hz,Int.cast_zero,zero_mul,ne_eq,not_true_eq_false] at hne
    simpa only [primeHeightProduct,primeHeightBudget,hsum,hsum',hprod,Nat.zero_add,pow_one]
      using prime_logarithm_rank_one hC hB (p 0) (hp 0) (b 0) hb0
  · exact hlarge (r+1+1) (by omega) p hp hinj b B hB hb hne

/-- Reindex the distinct primes in an arbitrary finite set by `Fin P.card`. -/
theorem exponential_prime_logarithm_estimate_of_fin_rank_ge_two {C : ℝ} (hC : 2≤C)
    (hlarge : ∀ (r : ℕ),2≤r → ∀ (p : Fin r → ℕ),
      (∀ i,(p i).Prime) → Function.Injective p → ∀ (b : Fin r → ℤ) (B : ℝ),
      1≤B → (∀ i,|(b i : ℝ)|≤B) →
      (∑ i,(b i : ℝ)*Real.log (p i))≠0 →
      -(C^r*primeHeightProduct p*(primeHeightBudget p B)^4)<
        Real.log |∑ i,(b i : ℝ)*Real.log (p i)|) :
    Laguerre.ExponentialPrimeLogarithmEstimate C 4 := by
  intro P b B hp hB hb hne
  let e : Fin P.card ≃ P := P.equivFin.symm
  let p : Fin P.card → ℕ := fun i=>e i
  have hsum : (∑ i,(b (p i) : ℝ)*Real.log (p i))=
      ∑ j∈P,(b j : ℝ)*Real.log j := by
    exact (e.sum_comp (fun j : P=>(b j : ℝ)*Real.log j)).trans
      (Finset.sum_coe_sort P (fun j=>(b j : ℝ)*Real.log j))
  have hprod : primeHeightProduct p=∏ j∈P,Real.log j := by
    exact (e.prod_comp (fun j : P=>Real.log j)).trans
      (Finset.prod_coe_sort P (fun j=>Real.log j))
  have hheight : primeHeightBudget p B=1+Real.log B+∑ j∈P,Real.log j := by
    unfold primeHeightBudget
    congr 1
    exact (e.sum_comp (fun j : P=>Real.log j)).trans
      (Finset.sum_coe_sort P (fun j=>Real.log j))
  have h := fin_prime_logarithm_estimate_of_rank_ge_two hC hlarge P.card p
    (fun i=>hp (e i) (e i).property)
    (fun i j hij=>e.injective (Subtype.ext hij))
    (fun i=>b (p i)) B hB (fun i=>hb (e i) (e i).property) (by rwa [hsum])
  rwa [hsum,hprod,hheight] at h

end Laguerre.Slab
