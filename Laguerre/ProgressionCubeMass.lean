import Laguerre.ProgressionCubeCounting
import Laguerre.PrimeSupportSharp
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Logarithmic budgets for the cubic progression argument

This file bounds the logarithmic mass of the retained small cofactors.
The bounds use only elementary factorial estimates and Chebyshev's
prime-sum bound; no prime number theorem is needed.
-/

namespace Laguerre
open Finset Real
open scoped Classical

/-- An elementary Mertens bound with an absolute additive constant. -/
theorem prime_sum_log_div_pred_le (P : ℕ) (hP : 0 < P) :
    ∑ p ∈ P.primesLE, Real.log p/((p:ℝ)-1) ≤ Real.log P+4 := by
  have h := primeSupport_log_div_pred_le_sharp (primorial P) P hP
  rw [primeFactors_primorial] at h
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) P)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at htheta
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hfrac : Real.log (primorial P)/(P:ℝ) ≤ Real.log 4 :=
    (div_le_iff₀ hP').mpr (by nlinarith only [htheta])
  have hlog4 : Real.log (4:ℝ) ≤ 2 := by
    have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num at hlog2 ⊢
    linarith
  linarith

/-- Distinct positive integers have product at least the factorial of
their number. -/
theorem card_factorial_le_prod_positive (S : Finset ℕ) (hS : ∀ a∈S, 0<a) :
    S.card.factorial ≤ ∏ a ∈ S, a := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha : 0 < a := hS a (mem_insert_self _ _)
    have hpos : ∀ x∈S, 0<x := fun x hx => hS x (mem_insert_of_mem hx)
    have hnot : a ∉ S := fun h => (hmax a h).false
    have hsub : S ⊆ Icc 1 (a-1) := fun x hx => mem_Icc.mpr ⟨hpos x hx,by
      have := hmax x hx
      omega⟩
    have hcard : S.card+1 ≤ a := by
      have := card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      omega
    rw [card_insert_of_notMem hnot, Nat.factorial_succ, prod_insert hnot]
    exact Nat.mul_le_mul hcard (ih hpos)

private theorem factorial_log_lower (N : ℕ) (hN : 0<N) :
    (N:ℝ)*Real.log N-N < Real.log (N.factorial:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsum := Real.sum_le_exp_of_nonneg hp.le (N+2)
  rw [Finset.sum_range_succ] at hsum
  have hsingle : (N:ℝ)^N/N.factorial ≤ ∑ i ∈ range (N+1), (N:ℝ)^i/i.factorial :=
    single_le_sum (f := fun i : ℕ => (N:ℝ)^i/i.factorial) (fun _ _ => by positivity)
      (show N ∈ range (N+1) from mem_range.mpr (by omega))
  have htail : 0 < (N:ℝ)^(N+1)/(N+1).factorial := by positivity
  have he : (N:ℝ)^N/N.factorial < Real.exp N := by linarith
  have hh := Real.log_lt_log (by positivity) he
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hh
  linarith

/-- Uniform Stirling lower bound in the form used by the progression
argument, valid even when `u=0`. -/
theorem factorial_log_lower_at_scale {u k : ℕ} (hk : 0 < k) :
    (u:ℝ)*Real.log k-k ≤ Real.log (u.factorial:ℝ) := by
  by_cases hu : u = 0
  · simp [hu]
  have hu0 : 0 < u := Nat.pos_of_ne_zero hu
  have hu' : (0:ℝ) < u := by exact_mod_cast hu0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk' hu')
  rw [Real.log_div hk'.ne' hu'.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hu'.le
  have hdiv : (u:ℝ)*((k:ℝ)/u-1) = (k:ℝ)-u := by field_simp
  rw [hdiv] at hm
  have hfac := factorial_log_lower u hu0
  nlinarith

/-- Distinct positive cofactors have the uniform lower logarithmic mass
needed when splitting the retained set at a threshold. -/
theorem log_mass_lower_of_injective {k : ℕ} (hk : 0 < k) (I : Finset ℕ)
    (a : ℕ → ℕ) (ha : ∀ j∈I, 0<a j) (hinj : Set.InjOn a (I:Set ℕ)) :
    (I.card:ℝ)*Real.log k-k ≤ ∑ j ∈ I, Real.log (a j) := by
  have hprod := card_factorial_le_prod_positive (I.image a) (by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact ha j hj)
  rw [card_image_iff.mpr hinj, prod_image hinj] at hprod
  have hlog := Real.log_le_log
    (show (0:ℝ) < I.card.factorial by exact_mod_cast Nat.factorial_pos _)
    (show (I.card.factorial:ℝ) ≤ ∏ j ∈ I, (a j:ℝ) by exact_mod_cast hprod)
  rw [Real.log_prod (fun j hj => by exact_mod_cast (ha j hj).ne')] at hlog
  exact (factorial_log_lower_at_scale hk).trans hlog

private theorem valuation_mass_le_two_of_not_shared (I : Finset ℕ) (a : ℕ→ℕ) (p : ℕ)
    (hval : ∀ j∈I, (a j).factorization p ≤ 2)
    (hnot : ¬∃ i∈I, ∃ j∈I, i<j ∧ p∣a i ∧ p∣a j) :
    ∑ j∈I, (a j).factorization p ≤ 2 := by
  by_cases he : ∃ j∈I, p∣a j
  · obtain ⟨j,hj,hpj⟩ := he
    have hz : ∀ i∈I, i≠j → (a i).factorization p=0 := by
      intro i hi hij
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpi
      rcases lt_or_gt_of_ne hij with hlt|hgt
      · exact hnot ⟨i,hi,j,hj,hlt,hpi,hpj⟩
      · exact hnot ⟨j,hj,i,hi,hgt,hpj,hpi⟩
    rw [sum_eq_single j hz (fun hj' => (hj' hj).elim)]
    exact hval j hj
  · have hz : ∀ j∈I, (a j).factorization p=0 := by
      intro j hj
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => he ⟨j,hj,hd⟩)
    simp only [sum_eq_zero hz]
    omega

/-- A finite logarithmic budget for any collection of cube-free
coefficients whose product divides `k!`. Only the exceptional primes
which occur in two coefficients pay more than the bounded Chebyshev
cost. -/
theorem cube_cofactor_log_mass_upper {k P : ℕ} (hk : 0 < k) (hP : 0 < P)
    (I E : Finset ℕ) (a : ℕ → ℕ) (ha : ∀ j∈I, 0<a j)
    (hval : ∀ j∈I, ∀ p : ℕ, (a j).factorization p ≤ 2)
    (hprod : (∏ j∈I, a j) ∣ k.factorial)
    (hE : E ⊆ k.primesLE)
    (hcomplete : ∀ p : ℕ, p.Prime → P < p →
      (∃ i∈I, ∃ j∈I, i<j ∧ p∣a i ∧ p∣a j) → p∈E) :
    (∑ j∈I, Real.log (a j)) ≤
      (k:ℝ)*(Real.log P+8)+(E.card:ℝ)*((k:ℝ)/P)*Real.log k := by
  let M := ∏ j∈I, a j
  have hM : 0 < M := prod_pos ha
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hsupport : M.primeFactors ⊆ k.primesLE := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hpr.dvd_factorial.mp
      ((Nat.dvd_of_mem_primeFactors hp).trans hprod),hpr⟩
  have hsum : (∑ j∈I, Real.log (a j)) =
      ∑ p∈k.primesLE, (M.factorization p:ℝ)*Real.log p := by
    rw [← Real.log_prod (fun j hj => by exact_mod_cast (ha j hj).ne'), ← Nat.cast_prod]
    change Real.log (M:ℝ) = _
    rw [Real.log_nat_eq_sum_factorization]
    apply sum_subset hsupport
    intro p _ hp
    have hz : M.factorization p=0 := Finsupp.notMem_support_iff.mp hp
    simp only [hz, Nat.cast_zero, zero_mul]
  have hvaluation (p : ℕ) (hp : p.Prime) :
      (M.factorization p:ℝ) ≤ (k:ℝ)/((p:ℝ)-1) := by
    have hv := ((Nat.factorization_le_iff_dvd hM.ne' (Nat.factorial_ne_zero k)).mpr hprod) p
    have hb := hv.trans (Nat.factorization_factorial_le_div_pred hp k)
    have hreal : (M.factorization p:ℝ) ≤ ((k/(p-1):ℕ):ℝ) := by exact_mod_cast hb
    have hdiv : ((k/(p-1):ℕ):ℝ) ≤ (k:ℝ)/((p:ℝ)-1) := by
      simpa only [Nat.cast_sub hp.one_le, Nat.cast_one] using
        (Nat.cast_div_le (m:=k) (n:=p-1) : ((k/(p-1):ℕ):ℝ) ≤ (k:ℝ)/((p-1:ℕ):ℝ))
    exact hreal.trans hdiv
  have hpoint (p : ℕ) (hp : p∈k.primesLE) :
      (M.factorization p:ℝ)*Real.log p ≤
        (if p≤P then (k:ℝ)*(Real.log p/((p:ℝ)-1)) else 0) +
        2*Real.log p +
        (if p∈E then ((k:ℝ)/P)*Real.log k else 0) := by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hex : 0 ≤ (if p∈E then ((k:ℝ)/P)*Real.log k else 0) := by split <;> positivity
    by_cases hsmall : p≤P
    · rw [if_pos hsmall]
      have hv := mul_le_mul_of_nonneg_right (hvaluation p hpr) hlogp
      have hid : (k:ℝ)/((p:ℝ)-1)*Real.log p =
          (k:ℝ)*(Real.log p/((p:ℝ)-1)) := by ring
      rw [hid] at hv
      linarith only [hv,hlogp,hex]
    · rw [if_neg hsmall]
      by_cases he : p∈E
      · rw [if_pos he]
        have hpred : (P:ℝ) ≤ (p:ℝ)-1 := by
          have hnat : P+1 ≤ p := by omega
          have hreal : (P:ℝ)+1 ≤ p := by exact_mod_cast hnat
          linarith
        have hv : (M.factorization p:ℝ) ≤ (k:ℝ)/P :=
          (hvaluation p hpr).trans (div_le_div_of_nonneg_left hk'.le hP' hpred)
        have hl : Real.log p ≤ Real.log k := Real.log_le_log
          (by exact_mod_cast hpr.pos) (by exact_mod_cast Nat.le_of_mem_primesLE hp)
        have hm := mul_le_mul hv hl hlogp (by positivity : 0≤(k:ℝ)/P)
        linarith
      · rw [if_neg he]
        have hnot : ¬∃i∈I, ∃j∈I, i<j ∧ p∣a i ∧ p∣a j :=
          fun h => he (hcomplete p hpr (by omega) h)
        have hv := valuation_mass_le_two_of_not_shared I a p (fun j hj => hval j hj p) hnot
        have hfactor : M.factorization p ≤ 2 := by
          simpa only [M, Nat.factorization_prod_apply (fun j hj => (ha j hj).ne')] using hv
        have hreal : (M.factorization p:ℝ) ≤ 2 := by exact_mod_cast hfactor
        nlinarith only [mul_le_mul_of_nonneg_right hreal hlogp]
  have hsumupper := sum_le_sum (s:=k.primesLE) hpoint
  rw [sum_add_distrib, sum_add_distrib] at hsumupper
  have hsmall : (∑ p∈k.primesLE,
      if p≤P then (k:ℝ)*(Real.log p/((p:ℝ)-1)) else 0) ≤ (k:ℝ)*(Real.log P+4) := by
    rw [← sum_filter, ← mul_sum]
    have hsub : k.primesLE.filter (·≤P) ⊆ P.primesLE := by
      intro p hp
      obtain ⟨hpk,hpP⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpP,Nat.prime_of_mem_primesLE hpk⟩
    have hcmp := sum_le_sum_of_subset_of_nonneg hsub (f:=fun p : ℕ =>
      Real.log p/((p:ℝ)-1)) (fun p hp _ => by
        have hp2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
    exact mul_le_mul_of_nonneg_left (hcmp.trans (prime_sum_log_div_pred_le P hP)) hk'.le
  have hordinary : (∑ p∈k.primesLE, 2*Real.log p) ≤ 4*(k:ℝ) := by
    rw [← mul_sum, ← Chebyshev.theta_eq_sum_primesLE_log]
    have ht := Chebyshev.theta_le_log4_mul_x hk'.le
    have hl : Real.log (4:ℝ) ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      norm_num at h ⊢
      linarith
    nlinarith only [ht,mul_le_mul_of_nonneg_right hl hk'.le]
  have hexc : (∑ p∈k.primesLE, if p∈E then ((k:ℝ)/P)*Real.log k else 0) =
      (E.card:ℝ)*((k:ℝ)/P)*Real.log k := by
    rw [← sum_filter]
    have heq' : k.primesLE.filter (·∈E)=E := by
      apply Finset.ext
      intro p
      simp only [mem_filter]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨hE h,h⟩
    rw [heq',sum_const,nsmul_eq_mul]
    ring
  rw [hsum]
  rw [hexc] at hsumupper
  linarith

end Laguerre
