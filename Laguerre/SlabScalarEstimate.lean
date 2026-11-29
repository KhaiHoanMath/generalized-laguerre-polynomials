import Laguerre.SlabInitialState
import Laguerre.SlabInitialParameters
import Laguerre.SlabDescentIteration
import Laguerre.SlabStageBounds
import Laguerre.SlabScalarCycle
import Laguerre.SlabPrimeEstimateAssembly

/-!
# Absolute parameters for the scalar prime logarithm descent

The slab base and all numerical margins are absolute. The rank enters only
through powers of these fixed constants and through the actual dimension
of the multiquadratic field. This module assembles the constructive scalar
descent with the initial polynomial and the terminal constant contradiction.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

def scalarSlabBase : ℝ := (2 : ℝ)^40
def scalarDegreeBase : ℝ := 512*scalarSlabBase

theorem scalarSlabBase_ge_two : 2≤scalarSlabBase := by norm_num [scalarSlabBase]
theorem scalarDegreeBase_ge_two : 2≤scalarDegreeBase := by
  norm_num [scalarDegreeBase,scalarSlabBase]

theorem scalarSlabBase_rank_bounds {r : ℕ} (hr : 1≤r) :
    2≤scalarSlabBase^r ∧
    20*(r : ℝ)≤Real.log (scalarSlabBase^r) ∧
    Real.log (scalarSlabBase^r)≤40*(r : ℝ) := by
  have hloglo : (1 : ℝ)/2≤Real.log 2 := prime_log_ge_half 2 Nat.prime_two
  have hloghi : Real.log (2 : ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hbase := scalarSlabBase_ge_two
  have hp : scalarSlabBase≤scalarSlabBase^r := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤scalarSlabBase) hr
  refine ⟨hbase.trans hp,?_,?_⟩
  · simp only [scalarSlabBase,Real.log_pow,Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left hloglo (show 0≤40*(r : ℝ) by positivity)
    nlinarith only [hm]
  · simp only [scalarSlabBase,Real.log_pow,Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left hloghi (show 0≤40*(r : ℝ) by positivity)
    nlinarith only [hm]

theorem initialDerivativeScale_ge_four {B L : ℝ} (hB : 0≤B) (hL : 0≤L) :
    4*B*L ≤ initialDerivativeScale B L := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log (2 : ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ hlog).mpr
  exact mul_le_of_le_one_right (by positivity) hlog1

theorem initial_hyperplane_eigenvalue_bound {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (b : Fin r → ℤ)
    (k j : Fin r) {B L : ℝ} (hB : 0≤B) (hL : 0≤L)
    (hb : ∀ i,|(b i : ℝ)|≤B) (v : Fin r → ℤ)
    (hv : ∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) :
    |(integerEulerValue (hyperplaneDirection b k j) v : ℝ)|≤
      initialDerivativeScale B L := by
  rw [integerEulerValue_hyperplaneDirection]
  apply (abs_orthogonalMoment_prime_slab_le p hp b k j v hB hL hb hv).trans
  apply le_trans _ (le_max_right _ _)
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  nlinarith only [mul_nonneg hB hL]

/-- One absolute scalar constant, deliberately larger than the analytic
construction requires. It is independent of rank, primes and coefficients. -/
def scalarEstimateConstant : ℝ :=
  8192*(8*scalarDegreeBase*(initialScaleRoot scalarDegreeBase)^4)

theorem scalarDegreeBase_eq_two_pow : scalarDegreeBase=(2 : ℝ)^49 := by
  norm_num [scalarDegreeBase,scalarSlabBase]

/-- A closed expression makes the independence from every input explicit. -/
theorem scalarEstimateConstant_closed_form :
    scalarEstimateConstant=(2 : ℝ)^65*(1000*(1+49*Real.log 2))^4 := by
  rw [scalarEstimateConstant,scalarDegreeBase_eq_two_pow,initialScaleRoot,Real.log_pow]
  norm_num
  ring

theorem scalarEstimateConstant_ge_two : 2≤scalarEstimateConstant := by
  have ha := scalarDegreeBase_ge_two
  have hlog : 0≤Real.log scalarDegreeBase := Real.log_nonneg (by linarith)
  have hR : 1 ≤ initialScaleRoot scalarDegreeBase := by
    unfold initialScaleRoot
    linarith
  have hR4 : 1≤(initialScaleRoot scalarDegreeBase)^4 := one_le_pow₀ hR
  have hm := mul_le_mul ha hR4 (by norm_num : (0 : ℝ)≤1) (by linarith : 0≤scalarDegreeBase)
  unfold scalarEstimateConstant
  nlinarith only [hm]

set_option maxHeartbeats 1200000 in
/-- The actual initial polynomial and complete cycle exclude an excessively
small scalar form. Every analytic and algebraic hypothesis is discharged. -/
theorem scalar_form_lower_bound_of_parameters {n L X0 : ℕ}
    (hr : 2≤n+1) (hL : 1≤L) (hX0 : 1≤X0)
    (p : Fin (n+1) → ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (b : Fin (n+1) → ℤ) (k : Fin (n+1)) (hk : b k≠0)
    {B : ℝ} (hB : 1≤B) (hb : ∀ i,|(b i : ℝ)|≤B)
    (hscale : scalarDegreeBase^(n+1)*primeHeightProduct p*(X0 : ℝ)≤L)
    (hlogG : Real.log (initialDerivativeScale B L)≤(X0 : ℝ)/100)
    (hlogL : Real.log (2*(L : ℝ)+1)≤(X0 : ℝ)/100)
    (hlogA : Real.log (1+∑ i,Real.log (p i))≤X0) :
    Real.exp (-(stageErrorBudget (n+1) ((L : ℝ)*X0)+2*L)) <
      |∑ i,(b i : ℝ)*Real.log (p i)| := by
  let ℓ : Fin (n+1) → ℂ := fun i=>(Real.log (p i) : ℂ)
  let c : Fin n → Fin (n+1) → ℤ := fun j=>hyperplaneDirection b k (k.succAbove j)
  let M : Fin (n+1) → ℕ := fun i=>2*⌊(L : ℝ)/(2*Real.log (p i))⌋₊
  let E : ℝ := 2*((L : ℝ)/scalarSlabBase^(n+1))
  let H : ℝ := 3*(n+1 : ℝ)*L*X0
  have hLr : (1 : ℝ)≤L := by exact_mod_cast hL
  have hXr : (1 : ℝ)≤X0 := by exact_mod_cast hX0
  have hbase : 1≤scalarSlabBase := by linarith [scalarSlabBase_ge_two]
  have hbasepos : 0<scalarSlabBase := zero_lt_one.trans_le hbase
  have hG : 1 ≤ initialDerivativeScale B L := le_max_left _ _
  have hinit := exists_prime_torus_descent_state
    (X:=2*X0) (T:=10*((n+1)+2)*L) hr scalarSlabBase hbase p hp c
    hLr hXr hG (by push_cast; exact le_rfl) (by push_cast; exact le_rfl)
    hlogG hlogL (by
      intro v hv j
      exact initial_hyperplane_eigenvalue_bound p hp b k (k.succAbove j)
        (zero_le_one.trans hB) (Nat.cast_nonneg L) hb v hv)
    (by simpa only [scalarDegreeBase,primeHeightProduct] using hscale)
  have hheight : 3*((n+1 : ℕ) : ℝ)*(L : ℝ)*(X0 : ℝ)=H := by
    simp only [H,Nat.cast_add,Nat.cast_one]
  rw [hheight] at hinit
  obtain ⟨D,hD⟩ := hinit
  have hM (i) : M i≤2*L := initial_prime_degree_le (hp i)
  have hz0 : OddGridJets ℓ c D.polynomial X0 (10*((n+1)+2)*L) := by
    intro a x _ hx t₀ t ht
    exact hD a x hx t₀ t ht
  apply lt_of_not_ge
  intro hsmall
  have hscalar : scalarLogForm b ℓ=((∑ i,(b i : ℝ)*Real.log (p i) : ℝ) : ℂ) := by
    simp only [scalarLogForm,ℓ,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  have hsmall' : ‖scalarLogForm b ℓ‖≤
      Real.exp (-(stageErrorBudget (n+1) ((L : ℝ)*X0)+2*L)) := by
    rw [hscalar,Complex.norm_real,Real.norm_eq_abs]
    exact hsmall
  apply dyadic_descent_contradiction hL hX0 ℓ c M hM E H D hz0
  intro s hs S hS
  have hMs (i) : M i/2^s≤2*L := (Nat.div_le_self _ _).trans (hM i)
  have hweight : (∑ i,((M i/2^s : ℕ) : ℝ)*Real.log (p i))≤
      (n+1 : ℝ)*((L : ℝ)/(2 : ℝ)^s) := by
    have hh := dyadic_weighted_degree_bound (s:=s) M (fun i=>Real.log (p i))
      (fun i=>(Real.log_pos (by exact_mod_cast (hp i).one_lt)).le)
      (fun i=>initial_prime_degree_weight (hp i) (Nat.cast_nonneg L))
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  obtain ⟨hβ,hβlo,hβhi⟩ := scalarSlabBase_rank_bounds (r:=n+1) (by omega)
  have hstep := scalar_descent_cycle hr hL hX0 hs p (fun i=>M i/2^s) hp hinj b k hk
    hB hb hG (initialDerivativeScale_ge_four (zero_le_one.trans hB) (Nat.cast_nonneg L))
    hlogG hlogL hMs
    (by simpa only [Nat.add_assoc] using stageOrder_le (n+1) L s)
    (by simpa only [Nat.add_assoc] using stageOrder_enough hL (n+1) hs)
    hβ (by simpa only [Nat.cast_add,Nat.cast_one] using hβlo)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hβhi)
    (le_of_eq (dyadic_slab_phase_budget (L : ℝ) scalarSlabBase hbasepos (n+1) s))
    hweight hlogA hsmall' S hS
  have hcaps : (fun i=>M i/2^s/2)=(fun i=>M i/2^(s+1)) := by
    funext i
    exact dyadic_next_degree (M i) s
  have hphase : (E/(2 : ℝ)^s)/2=E/(2 : ℝ)^(s+1) := dyadic_next_phase E s
  have horder : stageOrder (n+1) L s-(n+3)*dyadicLoss L s=
      stageOrder (n+1) L (s+1) := by
    simpa only [Nat.add_assoc] using (stageOrder_next hL (n+1) hs).symm
  rw [hcaps,hphase,horder] at hstep
  exact hstep

set_option maxHeartbeats 1200000 in
/-- An absolute exponential-rank lower bound for every nonzero integral
form in at least two distinct prime logarithms. -/
theorem prime_scalar_logarithm_bound_rank_ge_two
    (r : ℕ) (hr : 2≤r) (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    (hinj : Function.Injective p) (b : Fin r → ℤ) (B : ℝ)
    (hB : 1≤B) (hb : ∀ i,|(b i : ℝ)|≤B)
    (hne : (∑ i,(b i : ℝ)*Real.log (p i))≠0) :
    -(scalarEstimateConstant^r*primeHeightProduct p*(primeHeightBudget p B)^4)<
      Real.log |∑ i,(b i : ℝ)*Real.log (p i)| := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  obtain ⟨k,hk⟩ : ∃ k,b k≠0 := by
    by_contra h
    push Not at h
    apply hne
    simp only [h,Int.cast_zero,zero_mul,Finset.sum_const_zero]
  obtain ⟨X0,L,hX0,hL,hXlo,hXhi,hscale,hLhi,hlogG,hlogL,hprod⟩ :=
    exists_slab_initial_parameters (by omega : 1≤n+1) p hp hB scalarDegreeBase_ge_two
  have hlogA := log_projection_weight_le_initial_radius p hp hB scalarDegreeBase_ge_two hXlo
  have hform := scalar_form_lower_bound_of_parameters hr hL hX0 p hp hinj b k hk
    hB hb hscale hlogG hlogL hlogA
  exact log_form_lower_bound_of_initial_budget (by omega : 1≤n+1)
    (Nat.cast_nonneg L) (by exact_mod_cast hX0) hprod hform

/-- The varying-rank prime estimate used by the Laguerre arithmetic is
proved for every finite prime set, with no analytic premise. -/
theorem exponential_prime_logarithm_estimate_proved :
    Laguerre.ExponentialPrimeLogarithmEstimate scalarEstimateConstant 4 :=
  exponential_prime_logarithm_estimate_of_fin_rank_ge_two scalarEstimateConstant_ge_two
    prime_scalar_logarithm_bound_rank_ge_two

end Laguerre.Slab
