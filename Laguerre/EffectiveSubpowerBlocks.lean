import Laguerre.EffectiveSemiprimeWidths
import Laguerre.BlockSubpowerLarge

/-! Explicit subpower block exclusion conditional only on the stated
numerical Chebyshev estimate. No qualitative eventuality is used. -/

namespace Laguerre.EffectiveCutoff
open Real Finset Polynomial

def highPrimeReciprocalCutoff (T : ℕ) : ℕ := 3^(2*(T+1000))

/-- The reciprocal mass above `n^0.505` at a specified starting degree. -/
theorem high_prime_reciprocal_budget_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : highPrimeReciprocalCutoff T≤n) :
    (67/100 : ℝ)<∑ p∈n.primesLE.filter
      (fun p : ℕ => (n : ℝ)^(101/200 : ℝ)<(p : ℝ)),(1 : ℝ)/p := by
  classical
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlog := log_ge_of_three_pow hn
  change ((2*(T+1000) : ℕ) : ℝ)≤Real.log n at hlog
  push_cast at hlog
  have hln : 0<Real.log (n : ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hn1 : (1 : ℝ)<n := by
    have hh := Real.one_lt_exp_iff.mpr hln
    simpa only [Real.exp_log hnr] using hh
  let a : ℝ := (n : ℝ)^(101/200 : ℝ)
  have ha0 : 0<a := Real.rpow_pos_of_pos hnr _
  have halog : Real.log a=(101/200 : ℝ)*Real.log n := Real.log_rpow hnr _
  have ha1000 : 1000≤Real.log a := by rw [halog]; linarith [Nat.cast_nonneg (α:=ℝ) T]
  have haT : (T : ℝ)≤Real.log a := by rw [halog]; linarith [Nat.cast_nonneg (α:=ℝ) T]
  have ha : 1<a := by
    have hh := Real.one_lt_exp_iff.mpr (show 0<Real.log a by linarith)
    simpa only [Real.exp_log ha0] using hh
  have hab : a≤n := by
    calc
      a ≤ (n : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
      _ = _ := Real.rpow_one _
  have htheta : ∀ z∈Set.Icc a (n : ℝ),(99/100 : ℝ)*z≤Chebyshev.theta z := by
    intro z hz
    have hz0 : 0<z := ha0.trans_le hz.1
    have hzlog := Real.log_le_log ha0 hz.1
    have hh := (abs_le.mp (theta_error_le_thousandth_real hθ hz0
      (haT.trans hzlog) ((by linarith : 100≤Real.log a).trans hzlog))).1
    linarith
  have hleft : Chebyshev.theta a≤2*a := by
    have hh := (abs_le.mp (theta_error_le_thousandth_real hθ ha0 haT (by linarith))).2
    linarith
  have hsum := prime_reciprocal_interval_lower ha hab htheta hleft
  have hlogs : Real.log (Real.log (n : ℝ))-Real.log (Real.log a)=Real.log (200/101 : ℝ) := by
    rw [halog,Real.log_mul (by norm_num : (101/200 : ℝ)≠0) hln.ne']
    rw [show (200/101 : ℝ)=(101/200 : ℝ)⁻¹ by norm_num,Real.log_inv]
    ring
  rw [hlogs] at hsum
  have herror : 2/Real.log a≤(1/500 : ℝ) :=
    (div_le_iff₀ (by linarith : 0<Real.log a)).mpr (by linarith)
  have hlogratio : (17/25 : ℝ)<Real.log (200/101) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<101/100)
    have heq : Real.log (200/101 : ℝ)=Real.log 2-Real.log (101/100 : ℝ) := by
      rw [←Real.log_div (by norm_num : (2 : ℝ)≠0) (by norm_num : (101/100 : ℝ)≠0)]
      congr 1
      norm_num
    rw [heq]
    linarith [Real.log_two_gt_d9]
  have hnum : (67/100 : ℝ)<(99/100 : ℝ)*Real.log (200/101)-2/Real.log a := by
    linarith
  have hset : (Ioc ⌊a⌋₊ n).filter Nat.Prime=
      n.primesLE.filter (fun p : ℕ => a<(p : ℝ)) := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE,Nat.floor_lt ha0.le]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨hu,hp⟩,hl⟩
    · rintro ⟨⟨hu,hp⟩,hl⟩
      exact ⟨⟨hl,hu⟩,hp⟩
  have hresult := hnum.trans_le hsum
  simpa only [Nat.floor_natCast,hset] using hresult

def subpowerBlockCutoff (T : ℕ) : ℕ :=
  max (highPrimeReciprocalCutoff T) (max (primeCountingCutoff T)
    (max (3^20001) (max (logPowerThreshold 10 1 1000) (logPowerThreshold 2000 0 100))))

/-- All finite numerical budgets for both block-count regimes. -/
theorem subpower_block_comparisons {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : subpowerBlockCutoff T≤n) :
    2≤n ∧ 10000≤Real.log (n : ℝ) ∧
      (n.primeCounting : ℝ)<(n : ℝ)/10000 ∧
      2000*(n : ℝ)<((n : ℝ)^(101/200 : ℝ))^2 ∧
      (∀ s : ℕ,(n : ℝ)^3/(10*Real.log n)<s→
        (2999/1000 : ℝ)*Real.log n≤Real.log s) := by
  have hrest := (le_max_right _ _).trans hn
  have hpi := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hpow := (le_max_left _ _).trans hrest'
  have hrest'' := (le_max_right _ _).trans hrest'
  have hslowcut := (le_max_left _ _).trans hrest''
  have hgrowthcut := (le_max_right _ _).trans hrest''
  have hu : (20001 : ℝ)≤Real.log n := by
    exact_mod_cast log_ge_of_three_pow hpow
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hpow
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hcount := primeCounting_le_one_hundred_one_percent hθ hpi
  have hgrowth := constant_log_pow_lt_rpow_of_threshold 2000 0 100 n (by decide) hgrowthcut
  norm_num only [pow_zero,mul_one,Nat.cast_ofNat] at hgrowth
  have hslow := constant_log_pow_lt_rpow_of_threshold 10 1 1000 n (by decide) hslowcut
  norm_num only [pow_one,Nat.cast_ofNat] at hslow
  clear hn hrest hpi hrest' hpow hrest'' hslowcut hgrowthcut
  have hln : 0<Real.log (n : ℝ) := by linarith only [hu]
  have hn2 : 2≤n := by
    by_contra! hh
    have heq : n=1 := by omega
    simp only [heq,Nat.cast_one,Real.log_one] at hu
    norm_num at hu
  have hstrict : (101/100 : ℝ)*(n : ℝ)/Real.log n<(n : ℝ)/10000 := by
    apply (div_lt_div_iff₀ hln (by norm_num : (0 : ℝ)<10000)).mpr
    have hh := mul_le_mul_of_nonneg_left hu hnr.le
    nlinarith
  have heq : (n : ℝ)*(n : ℝ)^(1/100 : ℝ)=((n : ℝ)^(101/200 : ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hnr.le]
    calc
      (n : ℝ)*(n : ℝ)^(1/100 : ℝ)=(n : ℝ)^(1 : ℝ)*(n : ℝ)^(1/100 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ)^((101/200 : ℝ)*(2 : ℕ)) := by
        rw [←Real.rpow_add hnr]
        norm_num
  have hsquare : 2000*(n : ℝ)<((n : ℝ)^(101/200 : ℝ))^2 := by
    rw [←heq]
    simpa only [mul_comm] using mul_lt_mul_of_pos_right hgrowth hnr
  refine ⟨hn2,by linarith,hcount.trans_lt hstrict,hsquare,?_⟩
  have hbound : (n : ℝ)^(2999/1000 : ℝ)≤(n : ℝ)^3/(10*Real.log n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (n : ℝ)^(2999/1000 : ℝ)*(10*Real.log n)≤
          (n : ℝ)^(2999/1000 : ℝ)*(n : ℝ)^(1/1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hslow.le (Real.rpow_nonneg hnr.le _)
      _ = (n : ℝ)^3 := by rw [←Real.rpow_add hnr]; norm_num
  intro s hs
  have hh := Real.log_lt_log (Real.rpow_pos_of_pos hnr (2999/1000 : ℝ))
    (hbound.trans_lt hs)
  rw [Real.log_rpow hnr] at hh
  exact hh.le

/-- Explicit exclusion of all nontrivial root blocks in the subpower
height range. The actual block energy and inertia arguments are reused
with fully specified prime and real-variable budgets. -/
theorem no_subpower_block_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : subpowerBlockCutoff T≤n)
    (hs : (n : ℝ)^3/(10*Real.log n)<s)
    (hheight : Real.log ((s : ℝ)+n)/Real.log n<(n : ℝ)^(101/200 : ℝ))
    (hf : Irreducible (H n (s : ℚ))) :
    ¬Nonempty (RootBlock (H n (s : ℚ))) := by
  classical
  rintro ⟨B⟩
  obtain ⟨hn2,hu,hcount,hgrowth,hlog⟩ := subpower_block_comparisons hθ hn
  have hrecip := high_prime_reciprocal_budget_explicit hθ ((le_max_left _ _).trans hn)
  clear hn
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hln : 0<Real.log (n : ℝ) := by linarith
  have hs0 : (0 : ℝ)<s := (by positivity : 0<(n : ℝ)^3/(10*Real.log n)).trans hs
  have hT := hlog s hs
  have hns : n≤s := by
    exact_mod_cast (Real.log_le_log_iff hn0 hs0).mp
      (by linarith : Real.log (n : ℝ)≤Real.log s)
  let y := (n : ℝ)^(101/200 : ℝ)
  let S := n.primesLE.filter (fun p : ℕ => y<(p : ℝ))
  have hy : 0≤y := Real.rpow_nonneg hn0.le _
  have hS : S⊆n.primesLE := filter_subset _ _
  have hlarge (p : ℕ) (hp : p∈S) : y<p := (mem_filter.mp hp).2
  have hsq (p : ℕ) (hp : p∈S) : n<p^2 := by
    have hl := hlarge p hp
    have hp0 : (0 : ℝ)≤p := Nat.cast_nonneg _
    have hsquare : y^2<(p : ℝ)^2 := by nlinarith
    have hnlt : (n : ℝ)<y^2 := by dsimp [y]; nlinarith
    exact_mod_cast hnlt.trans hsquare
  have hsize : y<B.size := lt_of_not_ge
    (B.not_size_le_of_prime_width_mass hn2 hns hf hheight.le hT
      hcount S hS hlarge hsq hrecip)
  have hblockcount : y<B.count := lt_of_not_ge
    (B.not_count_le_of_prime_width_mass hn2 hns hu hf hy hgrowth hheight.le hT
      hcount S hS hlarge hsq hrecip)
  have hprod : (B.size : ℝ)*(B.count : ℝ)=n := by
    exact_mod_cast (B.size_mul_count hf).trans (natDegree_H n (s : ℚ))
  have hmul : y^2<(B.size : ℝ)*(B.count : ℝ) := by
    have hh := mul_lt_mul hsize hblockcount.le (Real.rpow_pos_of_pos hn0 (101/200 : ℝ))
      (Nat.cast_nonneg B.size)
    nlinarith
  dsimp [y] at hmul
  nlinarith

end Laguerre.EffectiveCutoff
