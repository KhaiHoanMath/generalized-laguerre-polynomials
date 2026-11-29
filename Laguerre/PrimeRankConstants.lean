import BakerWustholz.RationalLogHeights

/-!
# Explicit control of the Baker–Wüstholz rank coefficient

These elementary estimates keep the actual rank dependence visible.
-/

noncomputable section
namespace LaguerreBWRational
open Finset Real
open scoped BigOperators

/-- A positive coefficient uniform for at most `R` rational bases. -/
def boundedRankBWConstant (R : ℕ) : ℝ :=
  (2:ℝ)^R * (1 + ∑ k ∈ Finset.range (R+1), |rationalBWConstant k|)

theorem boundedRankBWConstant_one_le (R : ℕ) : 1 ≤ boundedRankBWConstant R := by
  unfold boundedRankBWConstant
  have hs : 0 ≤ ∑ k ∈ Finset.range (R+1), |rationalBWConstant k| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hp : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  nlinarith


/-- A polynomial-power majorant of the exact finite-rank coefficient. -/
theorem boundedRankBWConstant_le_pow (R : ℕ) :
    boundedRankBWConstant R ≤ (64*((R:ℝ)+2))^(5*(R+2)) := by
  let m := R+2
  let T : ℝ := 64*m
  have hm2 : 2≤m := by dsimp [m]; omega
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm2
  have hT1 : (1:ℝ)≤T := by dsimp [T]; linarith
  have hT0 : 0≤T := by linarith
  have hTm : (m:ℝ)≤T := by dsimp [T]; linarith
  have hT18 : (18:ℝ)≤T := by dsimp [T]; linarith
  have hT32 : (32:ℝ)≤T := by dsimp [T]; linarith
  have hterm (k : ℕ) (hk : k≤R) :
      |rationalBWConstant k|≤T^(3*m+2) := by
    have hkm : k+1≤m := by dsimp [m]; omega
    have hkR : (k:ℝ)≤m := by exact_mod_cast (by omega : k≤m)
    have hfact : ((k+1).factorial:ℝ)≤T^m := by
      calc
        _ ≤ ((k+1:ℕ):ℝ)^(k+1) := by exact_mod_cast Nat.factorial_le_pow (k+1)
        _ ≤ T^(k+1) := pow_le_pow_left₀ (by positivity)
          (le_trans (by exact_mod_cast hkm) hTm) _
        _ ≤ T^m := pow_le_pow_right₀ hT1 hkm
    have hpow : (k:ℝ)^(k+1)≤T^m :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (hkR.trans hTm) _).trans
        (pow_le_pow_right₀ hT1 hkm)
    have h32pow : (32:ℝ)^(k+2)≤T^m :=
      (pow_le_pow_left₀ (by norm_num) hT32 _).trans
        (pow_le_pow_right₀ hT1 (by dsimp [m]; omega))
    have hlog : |Real.log (2*(k:ℝ))|≤T := by
      by_cases hk0 : k=0
      · simp [hk0,hT0]
      have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ)≤2*k))]
      have hh := Real.log_le_sub_one_of_pos (x:=2*(k:ℝ)) (by positivity)
      dsimp [T]
      linarith
    let F : ℝ := 18*(k+1).factorial*(k:ℝ)^(k+1)*32^(k+2)
    have hF0 : 0≤F := by dsimp [F]; positivity
    have hF : F≤T*T^m*T^m*T^m := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hT18 hfact (by positivity) hT0)
          hpow (by positivity) (by positivity))
        h32pow (by positivity) (by positivity)
    change |F*Real.log (2*(k:ℝ))|≤_
    rw [abs_mul,abs_of_nonneg hF0]
    calc
      _ ≤ (T*T^m*T^m*T^m)*T := mul_le_mul hF hlog
        (abs_nonneg _) (by positivity)
      _ = T^(3*m+2) := by
        rw [show 3*m+2=m+m+m+1+1 by omega]
        simp only [pow_add,pow_one]
        ring
  have hsum : (∑k∈Finset.range (R+1),|rationalBWConstant k|)≤T^(3*m+3) := by
    calc
      _ ≤ ∑_k∈Finset.range (R+1),T^(3*m+2) :=
        Finset.sum_le_sum (fun k hk => hterm k (by
          have := Finset.mem_range.mp hk
          omega))
      _ = ((R+1:ℕ):ℝ)*T^(3*m+2) := by simp
      _ ≤ T*T^(3*m+2) := mul_le_mul_of_nonneg_right
        (le_trans (by exact_mod_cast (show R+1≤m by dsimp [m]; omega)) hTm)
        (by positivity)
      _ = T^(3*m+3) := by
        simpa only [show (3*m+2)+1=3*m+3 by omega] using (pow_succ' T (3*m+2)).symm
  have hplus : 1+(∑k∈Finset.range (R+1),|rationalBWConstant k|)≤T^(3*m+4) := by
    have hpow1 : (1:ℝ)≤T^(3*m+3) := one_le_pow₀ hT1
    calc
      _ ≤ 2*T^(3*m+3) := by linarith
      _ ≤ T*T^(3*m+3) := mul_le_mul_of_nonneg_right
        (by dsimp [T]; linarith) (by positivity)
      _ = T^(3*m+4) := by
        simpa only [show (3*m+3)+1=3*m+4 by omega] using (pow_succ' T (3*m+3)).symm
  have htwo : (2:ℝ)^R≤T^R := pow_le_pow_left₀ (by norm_num)
    (by dsimp [T]; linarith) R
  change boundedRankBWConstant R ≤ (64*((R:ℝ)+2))^(5*(R+2))
  have hTeq : T=64*((R:ℝ)+2) := by dsimp [T,m]; push_cast; ring
  rw [←hTeq]
  change boundedRankBWConstant R≤T^(5*m)
  unfold boundedRankBWConstant
  calc
    _ ≤ T^R*T^(3*m+4) := mul_le_mul htwo hplus (by positivity) (by positivity)
    _ = T^(R+3*m+4) := (pow_add ..).symm
    _ ≤ T^(5*m) := pow_le_pow_right₀ hT1 (by dsimp [m]; omega)

/-- The exact Baker–Wüstholz coefficient costs at most
`exp (40 (R+2) log(R+2))`. The logarithmic rank loss is explicit. -/
theorem boundedRankBWConstant_le_exp (R : ℕ) :
    boundedRankBWConstant R ≤
      Real.exp (40*((R:ℝ)+2)*Real.log ((R:ℝ)+2)) := by
  let m : ℝ := (R:ℝ)+2
  let T : ℝ := 64*m
  have hm2 : 2≤m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hm0 : 0<m := by linarith
  have hT0 : 0<T := by dsimp [T]; positivity
  have hC0 : 0<boundedRankBWConstant R :=
    lt_of_lt_of_le (by norm_num) (boundedRankBWConstant_one_le R)
  have hlogm : 0≤Real.log m := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2≤Real.log m := Real.log_le_log (by norm_num) hm2
  have hlog64 : Real.log (64:ℝ)=6*Real.log 2 := by
    rw [show (64:ℝ)=(2:ℝ)^6 by norm_num,Real.log_pow]
    norm_num
  have hlogT : Real.log T≤7*Real.log m := by
    dsimp [T]
    rw [Real.log_mul (by norm_num) hm0.ne',hlog64]
    linarith
  have hbound := Real.log_le_log hC0 (boundedRankBWConstant_le_pow R)
  rw [Real.log_pow] at hbound
  have hcoeff : ((5*(R+2):ℕ):ℝ)=5*m := by dsimp [m]; push_cast; ring
  rw [hcoeff] at hbound
  change Real.log (boundedRankBWConstant R)≤5*m*Real.log T at hbound
  apply (Real.log_le_iff_le_exp hC0).mp
  change Real.log (boundedRankBWConstant R)≤40*m*Real.log m
  have hmul := mul_le_mul_of_nonneg_left hlogT (show 0≤5*m by positivity)
  nlinarith

/-- A rank condition on the logarithmic scale absorbs the squared
Baker–Wüstholz coefficient into a small power of the degree. -/
theorem boundedRankBWConstant_sq_le_degree_rpow {n : ℝ} (hn : 0<n)
    (R : ℕ)
    (hRank : 4096*((R:ℝ)+2)*Real.log ((R:ℝ)+2)≤Real.log n) :
    (boundedRankBWConstant R)^2≤n^(1/32:ℝ) := by
  have hC0 : 0≤boundedRankBWConstant R :=
    le_trans zero_le_one (boundedRankBWConstant_one_le R)
  have hpow := pow_le_pow_left₀ hC0 (boundedRankBWConstant_le_exp R) 2
  have hm0 : 0≤((R:ℝ)+2)*Real.log ((R:ℝ)+2) := by
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  rw [←Real.exp_nat_mul] at hpow
  rw [Real.rpow_def_of_pos hn]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  norm_num
  nlinarith

end LaguerreBWRational
