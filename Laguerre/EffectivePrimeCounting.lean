import Laguerre.EffectivePrimeIntervals
import Laguerre.NearbyBlockWitness
import Laguerre.PrimitiveHeightPrimes

/-! Explicit prime-counting and width budgets from one numerical theta bound.
This module retains that analytic input as a hypothesis. -/

namespace Laguerre.EffectiveCutoff
open Real Finset

/-- Split primes at an arbitrary positive power of the upper endpoint. -/
theorem primeCounting_le_rpow_add_theta_div_log {n : ℕ} (hn : 2≤n)
    {a : ℝ} (ha : 0<a) :
    (n.primeCounting : ℝ) ≤ (n : ℝ)^a + Chebyshev.theta n/(a*Real.log n) := by
  classical
  let S := n.primesLE
  let U := S.filter (fun p : ℕ => (p : ℝ)≤(n : ℝ)^a)
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsmall : U.card≤⌊(n : ℝ)^a⌋₊ := by
    have hsub : U⊆Icc 1 ⌊(n : ℝ)^a⌋₊ := by
      intro p hp
      obtain ⟨hpS,hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpS).2.one_le,Nat.le_floor hp⟩
    simpa using card_le_card hsub
  have hsmall' : (U.card : ℝ)≤(n : ℝ)^a :=
    (show (U.card : ℝ)≤(⌊(n : ℝ)^a⌋₊ : ℝ) by exact_mod_cast hsmall).trans
      (Nat.floor_le (Real.rpow_nonneg hn0.le a))
  have hpoint (p : ℕ) (hp : p∈S) :
      a*Real.log n≤Real.log p +
        (if (p : ℝ)≤(n : ℝ)^a then a*Real.log n else 0) := by
    have hpprime := (Nat.mem_primesLE.mp hp).2
    by_cases h : (p : ℝ)≤(n : ℝ)^a
    · rw [if_pos h]
      linarith [Real.log_nonneg (show (1 : ℝ)≤p by exact_mod_cast hpprime.one_le)]
    · rw [if_neg h,add_zero]
      have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 a) (le_of_not_ge h)
      simpa only [Real.log_rpow hn0] using hh
  have hsum := sum_le_sum (s:=S) hpoint
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at hsum
  change (S.card : ℝ)*(a*Real.log n)≤
    (∑ p∈S,Real.log p)+(U.card : ℝ)*(a*Real.log n) at hsum
  have htheta : (∑ p∈S,Real.log p)=Chebyshev.theta n := by
    simp only [Chebyshev.theta_eq_sum_primesLE_log,S]
  rw [htheta] at hsum
  have hsmallmul := mul_le_mul_of_nonneg_right hsmall' (mul_pos ha hlog).le
  have hmul : (S.card : ℝ)*(a*Real.log n)≤
      ((n : ℝ)^a+Chebyshev.theta n/(a*Real.log n))*(a*Real.log n) := by
    rw [add_mul,div_mul_cancel₀ _ (mul_pos ha hlog).ne']
    linarith
  simpa only [S,Nat.primesLE_card_eq_primeCounting] using
    le_of_mul_le_mul_right hmul (mul_pos ha hlog)

/-- Above this explicit degree, the theta relative error is at most 1/1000. -/
def thetaRelativeCutoff (T : ℕ) : ℕ := 3^(max T 100)

theorem theta_error_le_thousandth {T n : ℕ} (hθ : ThetaLogSquareBound T)
    (hn : thetaRelativeCutoff T≤n) :
    100≤Real.log (n : ℝ) ∧ |Chebyshev.theta n-(n : ℝ)|≤(n : ℝ)/1000 := by
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlog := log_ge_of_three_pow hn
  have h100 : (100 : ℝ)≤Real.log n :=
    (by exact_mod_cast (le_max_right T 100) : (100 : ℝ)≤(max T 100 : ℕ)).trans hlog
  have hT : (T : ℝ)≤Real.log n :=
    (by exact_mod_cast (le_max_left T 100) : (T : ℝ)≤(max T 100 : ℕ)).trans hlog
  refine ⟨h100,(hθ n ((Real.le_log_iff_exp_le hnr).mp hT)).trans ?_⟩
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ)<(Real.log n)^2)
    (by norm_num : (0 : ℝ)<1000)).mpr
  have hu : (5000 : ℝ)≤(Real.log n)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hu hnr.le]

/-- Natural cutoff for the sharp coefficient needed in the node allocations. -/
def primeCountingCutoff (T : ℕ) : ℕ :=
  max (thetaRelativeCutoff T) (logPowerThreshold 1000 1 201)

theorem primeCounting_le_one_hundred_one_percent {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : primeCountingCutoff T≤n) :
    (n.primeCounting : ℝ)≤(101/100 : ℝ)*(n : ℝ)/Real.log n := by
  obtain ⟨hlog,hθn⟩ := theta_error_le_thousandth hθ
    ((le_max_left _ _).trans hn)
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le
    ((le_max_left _ _).trans hn)
  have hn2 : 2≤n := by
    by_contra! h
    have heq : n=1 := by omega
    simp only [heq,Nat.cast_one,Real.log_one] at hlog
    norm_num at hlog
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hu : 0<Real.log (n : ℝ) := by linarith
  have hslow := constant_log_pow_lt_rpow_of_threshold 1000 1 201 n
    (by decide) ((le_max_right _ _).trans hn)
  norm_num only [Nat.cast_ofNat,pow_one] at hslow
  have hrpow : (n : ℝ)^(200/201 : ℝ)*(n : ℝ)^(1/201 : ℝ)=n := by
    rw [←Real.rpow_add hnr]
    norm_num
  have hsmall : (n : ℝ)^(200/201 : ℝ)<(n : ℝ)/(1000*Real.log n) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ)<1000*Real.log n)).mpr
    have hh := mul_lt_mul_of_pos_left hslow (Real.rpow_pos_of_pos hnr (200/201 : ℝ))
    simpa only [hrpow] using hh
  have htheta : Chebyshev.theta n≤(1001/1000 : ℝ)*(n : ℝ) := by
    have hh := (abs_le.mp hθn).2
    linarith
  have hbase := primeCounting_le_rpow_add_theta_div_log hn2
    (show (0 : ℝ)<200/201 by norm_num)
  have hquot := div_le_div_of_nonneg_right htheta
    (show (0 : ℝ)≤(200/201)*Real.log n by positivity)
  calc
    (n.primeCounting : ℝ) ≤ (n : ℝ)^(200/201 : ℝ)+
        ((1001/1000 : ℝ)*(n : ℝ))/((200/201)*Real.log n) :=
      hbase.trans (add_le_add le_rfl hquot)
    _ ≤ (n : ℝ)/(1000*Real.log n)+
        ((1001/1000 : ℝ)*(n : ℝ))/((200/201)*Real.log n) :=
      add_le_add hsmall.le le_rfl
    _ = (201401/200000 : ℝ)*((n : ℝ)/Real.log n) := by ring
    _ ≤ (101/100 : ℝ)*((n : ℝ)/Real.log n) :=
      mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnr.le hu.le)
    _ = _ := by ring

/-- A relative theta budget transfers to a finite prime-counting interval. -/
theorem prime_interval_card_lower_of_relative {m M n : ℕ} {c : ℝ}
    (hn : 2≤n) (hM : 0<M) (hmM : m≤M) (hMn : M≤n)
    (hθm : |Chebyshev.theta m-(m : ℝ)|≤(m : ℝ)/1000)
    (hθM : |Chebyshev.theta M-(M : ℝ)|≤(M : ℝ)/1000)
    (hgap : c*(n : ℝ)≤(M : ℝ)-(m : ℝ)-((M : ℝ)+(m : ℝ))/1000) :
    c*(n : ℝ)/Real.log n≤((M.primeCounting-m.primeCounting : ℕ) : ℝ) := by
  have hu : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have htheta : c*(n : ℝ)≤Chebyshev.theta M-Chebyshev.theta m := by
    have h₁ := (abs_le.mp hθM).1
    have h₂ := (abs_le.mp hθm).2
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmM
  have hlog := Real.log_le_log (show (0 : ℝ)<M by exact_mod_cast hM)
    (show (M : ℝ)≤n by exact_mod_cast hMn)
  have hcmp := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (M.primeCounting-m.primeCounting) :
      (0 : ℝ)≤(M.primeCounting-m.primeCounting : ℕ))
  exact (div_le_iff₀ hu).mpr (htheta.trans (hcount.trans hcmp))

/-- One cutoff supplies all three width intervals and the upper allocation budget. -/
def widthPrimeCutoff (T : ℕ) : ℕ :=
  max 1000 (max (3*thetaRelativeCutoff T) (primeCountingCutoff T))

theorem width_prime_cutoff_bounds {T n : ℕ} (hn : widthPrimeCutoff T≤n) :
    1000≤n ∧ thetaRelativeCutoff T≤n/3 ∧ primeCountingCutoff T≤n := by
  have h := (max_le_iff.mp hn).2
  refine ⟨(max_le_iff.mp hn).1,?_,(max_le_iff.mp h).2⟩
  have hmul := (max_le_iff.mp h).1
  omega

theorem nearbyBlockNodes_card_lower_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : widthPrimeCutoff T≤n) :
    (2 : ℝ)*(n : ℝ)/(5*Real.log n)≤(nearbyBlockNodes n).card := by
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hn
  have hnθ := hthird.trans (Nat.div_le_self n 3)
  have hmθ : thetaRelativeCutoff T≤n/2 := hthird.trans (by omega)
  have hnerror := (theta_error_le_thousandth hθ hnθ).2
  have hmerror := (theta_error_le_thousandth hθ hmθ).2
  have hhalf : ((n/2 : ℕ) : ℝ)≤(n : ℝ)/2 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (m:=n) (n:=2) (α:=ℝ))
  have hgap : (2/5 : ℝ)*(n : ℝ)≤(n : ℝ)-((n/2 : ℕ) : ℝ)-
      ((n : ℝ)+((n/2 : ℕ) : ℝ))/1000 := by
    have hn0 : (0 : ℝ)≤n := by positivity
    linarith
  have hh := prime_interval_card_lower_of_relative (by omega : 2≤n)
    (by omega : 0<n) (Nat.div_le_self n 2) le_rfl hmerror hnerror hgap
  rw [←nearbyBlockNodes_card] at hh
  convert hh using 1; ring

theorem blockHeightPrimes_card_lower_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : widthPrimeCutoff T≤n) :
    (3 : ℝ)*(n : ℝ)/(20*Real.log n)≤(blockHeightPrimes n).card := by
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hn
  have hhalf : thetaRelativeCutoff T≤n/2 := hthird.trans (by omega)
  have hmerror := (theta_error_le_thousandth hθ hthird).2
  have hMerror := (theta_error_le_thousandth hθ hhalf).2
  have hM : (n : ℝ)/2-1≤((n/2 : ℕ) : ℝ) := by
    have h := Nat.lt_mul_div_succ n (by decide : 0<2)
    have h' : (n : ℝ)<2*(((n/2 : ℕ) : ℝ)+1) := by exact_mod_cast h
    linarith
  have hm : ((n/3 : ℕ) : ℝ)≤(n : ℝ)/3 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (m:=n) (n:=3) (α:=ℝ))
  have hMn : ((n/2 : ℕ) : ℝ)≤n := by exact_mod_cast Nat.div_le_self n 2
  have hmn : ((n/3 : ℕ) : ℝ)≤n := by exact_mod_cast Nat.div_le_self n 3
  have hnr : (1000 : ℝ)≤n := by exact_mod_cast hn1000
  have hgap : (3/20 : ℝ)*(n : ℝ)≤((n/2 : ℕ) : ℝ)-((n/3 : ℕ) : ℝ)-
      (((n/2 : ℕ) : ℝ)+((n/3 : ℕ) : ℝ))/1000 := by linarith
  have hh := prime_interval_card_lower_of_relative (by omega : 2≤n)
    (by omega : 0<n/2) (by omega : n/3≤n/2) (Nat.div_le_self n 2)
    hmerror hMerror hgap
  rw [←blockHeightPrimes_card] at hh
  convert hh using 1; ring

theorem primitiveHeightPrimes_card_lower_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : widthPrimeCutoff T≤n) :
    (3 : ℝ)*(n : ℝ)/(20*Real.log n)≤(primitiveHeightPrimes n).card := by
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hn
  have htrim : thetaRelativeCutoff T≤49*n/100 := hthird.trans (by omega)
  have hmerror := (theta_error_le_thousandth hθ hthird).2
  have hMerror := (theta_error_le_thousandth hθ htrim).2
  have hM : (49 : ℝ)*(n : ℝ)/100-1≤((49*n/100 : ℕ) : ℝ) := by
    have h := Nat.lt_mul_div_succ (49*n) (by decide : 0<100)
    have h' : (49 : ℝ)*(n : ℝ)<100*(((49*n/100 : ℕ) : ℝ)+1) := by exact_mod_cast h
    linarith
  have hm : ((n/3 : ℕ) : ℝ)≤(n : ℝ)/3 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (m:=n) (n:=3) (α:=ℝ))
  have hMn : ((49*n/100 : ℕ) : ℝ)≤n := by
    exact_mod_cast (show 49*n/100≤n by omega)
  have hmn : ((n/3 : ℕ) : ℝ)≤n := by exact_mod_cast Nat.div_le_self n 3
  have hnr : (1000 : ℝ)≤n := by exact_mod_cast hn1000
  have hgap : (3/20 : ℝ)*(n : ℝ)≤((49*n/100 : ℕ) : ℝ)-((n/3 : ℕ) : ℝ)-
      (((49*n/100 : ℕ) : ℝ)+((n/3 : ℕ) : ℝ))/1000 := by linarith
  have hh := prime_interval_card_lower_of_relative (by omega : 2≤n)
    (by omega : 0<49*n/100) (by omega : n/3≤49*n/100) (by omega : 49*n/100≤n)
    hmerror hMerror hgap
  rw [←primitiveHeightPrimes_card] at hh
  convert hh using 1; ring

private theorem width_selection_budget_of_counts {n : ℕ} {A : ℝ}
    (hn : 2≤n) (hπ : (n.primeCounting : ℝ)≤(101/100 : ℝ)*(n : ℝ)/Real.log n)
    (hA : (3 : ℝ)*(n : ℝ)/(20*Real.log n)≤A) :
    (n.primeCounting : ℝ)/7+(n : ℝ)/(1000*Real.log n)<A := by
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hπ' := div_le_div_of_nonneg_right hπ (by norm_num : (0 : ℝ)≤7)
  have hstrict : ((101/100 : ℝ)*(n : ℝ)/Real.log n)/7+
      (n : ℝ)/(1000*Real.log n)<3*(n : ℝ)/(20*Real.log n) := by
    calc
      _ = (1017/7000 : ℝ)*((n : ℝ)/Real.log n) := by ring
      _ < (3/20 : ℝ)*((n : ℝ)/Real.log n) :=
        mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
      _ = _ := by ring
  exact (add_le_add hπ' le_rfl).trans_lt (hstrict.trans_le hA)

theorem blockHeightPrimes_selection_budget_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : widthPrimeCutoff T≤n) :
    (n.primeCounting : ℝ)/7+(n : ℝ)/(1000*Real.log n)<(blockHeightPrimes n).card :=
  width_selection_budget_of_counts (by have := (width_prime_cutoff_bounds hn).1; omega)
    (primeCounting_le_one_hundred_one_percent hθ (width_prime_cutoff_bounds hn).2.2)
    (blockHeightPrimes_card_lower_explicit hθ hn)

theorem primitiveHeightPrimes_selection_budget_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : widthPrimeCutoff T≤n) :
    (n.primeCounting : ℝ)/7+(n : ℝ)/(1000*Real.log n)<(primitiveHeightPrimes n).card :=
  width_selection_budget_of_counts (by have := (width_prime_cutoff_bounds hn).1; omega)
    (primeCounting_le_one_hundred_one_percent hθ (width_prime_cutoff_bounds hn).2.2)
    (primitiveHeightPrimes_card_lower_explicit hθ hn)

/-- Explicit degree cutoff for the nine-node independent witness. -/
def nearbyWitnessCutoff (T : ℕ) : ℕ :=
  max (widthPrimeCutoff T) (logPowerThreshold (20*(5^8+1)) 1 1)

theorem nearbyBlockWitness_budget_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : nearbyWitnessCutoff T≤n) :
    (5^8 : ℕ)+(n.primeCounting : ℝ)/3+
      (n : ℝ)*Real.log n/(1000*(Real.log n)^2)<(nearbyBlockNodes n).card := by
  have hwidth := (le_max_left _ _).trans hn
  obtain ⟨hn1000,hthird,hpi⟩ := width_prime_cutoff_bounds hwidth
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 2≤n by omega))
  have hslow := constant_log_pow_lt_rpow_of_threshold (20*(5^8+1)) 1 1 n
    (by decide) ((le_max_right _ _).trans hn)
  norm_num only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_div_one,Real.rpow_one,pow_one] at hslow
  have hK : ((5^8 : ℕ) : ℝ)<(n : ℝ)/(20*Real.log n) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ)<20*Real.log n)).mpr
    norm_num only [Nat.cast_pow,Nat.cast_ofNat]
    nlinarith
  have hπ := primeCounting_le_one_hundred_one_percent hθ hpi
  have hπ' := div_le_div_of_nonneg_right hπ (by norm_num : (0 : ℝ)≤3)
  have hnodes := nearbyBlockNodes_card_lower_explicit hθ hwidth
  have hratio : (n : ℝ)*Real.log n/(1000*(Real.log n)^2)=
      (n : ℝ)/(1000*Real.log n) := by field_simp
  rw [hratio]
  calc
    ((5^8 : ℕ) : ℝ)+(n.primeCounting : ℝ)/3+(n : ℝ)/(1000*Real.log n)
        < (n : ℝ)/(20*Real.log n)+((101/100 : ℝ)*(n : ℝ)/Real.log n)/3+
          (n : ℝ)/(1000*Real.log n) := by linarith
    _ = (1163/3000 : ℝ)*((n : ℝ)/Real.log n) := by ring
    _ < (2/5 : ℝ)*((n : ℝ)/Real.log n) :=
      mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
    _ = (2 : ℝ)*(n : ℝ)/(5*Real.log n) := by ring
    _ ≤ _ := hnodes

/-- Actual independent nearby nodes at the displayed degree, conditional
only on the numerical theta estimate. The parameter is arbitrary within
the exact lower logarithmic window used by the main Galois proof. -/
theorem nearbyBlockWitness_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : nearbyWitnessCutoff T≤n) (hs : 0<s)
    (hheight : (Real.log n)^6≤Real.log s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ))) :
    Nonempty (NearbyBlockWitness n s) := by
  have hwidth := (le_max_left _ _).trans hn
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hwidth
  have hlog := (theta_error_le_thousandth hθ (hthird.trans (Nat.div_le_self n 3))).1
  exact B.nearbyBlockWitness_of_budget hf (by omega)
    (twice_degree_sq_lt_of_log_six (by omega) hs (by linarith) hheight)
    (nearbyBlockWitness_budget_explicit hθ hn)

end Laguerre.EffectiveCutoff
