import Laguerre.SimultaneousLogarithmInput

/-!
# Uniform numerical parameters for the simultaneous-form reduction

All bounds here are elementary and unconditional. In particular the
coefficient height, the product of logarithmic heights, and their
logarithms are controlled uniformly over the selected rank 8--33.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

def nearbyCoefficientHeight (n s:ℕ) : ℝ := 5*(n:ℝ)*(132*Real.log s)^33

theorem bounded_rank_factorial_height {r:ℕ} {L:ℝ} (hr:r≤33) (hL:2≤L) :
    (r.factorial:ℝ)*(4*L)^r≤(132*L)^33 := by
  have hfac : (r.factorial:ℝ)≤(33:ℝ)^r := by
    calc
      _ ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) r
  calc
    _ ≤ (33:ℝ)^r*(4*L)^r := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (132*L)^r := by rw [←mul_pow]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hr

theorem nearbyCoefficientHeight_ge_four {n s:ℕ} (hn:3≤n) (hs:0<s)
    (hL:2*Real.log n≤Real.log s) : 4≤nearbyCoefficientHeight n s := by
  have hLs := (nearby_log_height_domain hn hs hL).2.1
  have hp : (1:ℝ)≤(132*Real.log s)^33 := one_le_pow₀ (by linarith)
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  dsimp [nearbyCoefficientHeight]
  nlinarith only [hp,hn']

theorem NearbySimultaneousData.coefficient_height_uniform {n s:ℕ} {H:ℝ}
    {W:WeightedNearbyPowerData n s H} (D:NearbySimultaneousData W)
    (hn:3≤n) (hs:0<s) (hL:2*Real.log n≤Real.log s) (i:Fin 8) (j:Fin D.rank) :
    rationalPolynomialHeight (D.coefficient i j)≤nearbyCoefficientHeight n s := by
  have hb := bounded_rank_factorial_height D.rank_upper
    (nearby_log_height_domain hn hs hL).2.1
  have hscale := mul_le_mul_of_nonneg_left hb
    (show (0:ℝ)≤5*n by positivity)
  have hb' : 5*(n:ℝ)*(D.rank.factorial:ℝ)*(4*Real.log s)^D.rank≤
      nearbyCoefficientHeight n s := by
    simpa only [nearbyCoefficientHeight,mul_assoc] using hscale
  exact max_le ((D.coefficient_height i j).1.trans hb')
    ((D.coefficient_height i j).2.trans hb')

def NearbySimultaneousData.omega {n s:ℕ} {H:ℝ} {W:WeightedNearbyPowerData n s H}
    (D:NearbySimultaneousData W) : ℝ := ∏j,W.logHeightCap (D.basisIndex j)

theorem NearbySimultaneousData.omega_ge_one {n s:ℕ} {H:ℝ}
    {W:WeightedNearbyPowerData n s H} (D:NearbySimultaneousData W)
    (hn:3≤n) (hs:0<s) (hL:2*Real.log n≤Real.log s) (hH:2≤H) : 1≤D.omega := by
  apply Finset.one_le_prod
  intro j _
  exact (by norm_num : (1:ℝ)≤2).trans (W.logHeightCap_ge_two hn hs hL hH _)

theorem NearbySimultaneousData.omega_weighted_bound {n s:ℕ} {H:ℝ}
    {W:WeightedNearbyPowerData n s H} (D:NearbySimultaneousData W)
    (hn:3≤n) (hs:0<s) (hL:2*Real.log n≤Real.log s) (hH:2≤H) :
    D.omega≤2*Real.log s*(16*H*max 1 (Real.log s/(n:ℝ))*(Real.log n)^2)^8 :=
  W.selected_logHeightCap_product_le hn hs hL hH D.basisIndex D.basisIndex_injective

theorem NearbySimultaneousData.log_omega_bound {n s:ℕ} {H:ℝ}
    {W:WeightedNearbyPowerData n s H} (D:NearbySimultaneousData W)
    (hn:3≤n) (hs:0<s) (hL:2*Real.log n≤Real.log s) (hH:2≤H) (hHL:H≤Real.log s) :
    Real.log D.omega≤66*Real.log ((n:ℝ)*Real.log s) := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hLs0 : 0<Real.log s := by linarith
  have hlogL : 0≤Real.log (Real.log s) := Real.log_nonneg (by linarith)
  have hOm : D.omega≤(2*Real.log s)^33 := by
    calc
      _ ≤ ∏_j:Fin D.rank,2*Real.log s := Finset.prod_le_prod
        (fun j _=>(by norm_num : (0:ℝ)≤2).trans (W.logHeightCap_ge_two hn hs hL hH _))
        (fun j _=>W.logHeightCap_le_two_log hn hs hL hHL _)
      _ = (2*Real.log s)^D.rank := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) D.rank_upper
  have hpos : 0<D.omega := lt_of_lt_of_le (by norm_num) (D.omega_ge_one hn hs hL hH)
  have hlog := Real.log_le_log hpos hOm
  rw [Real.log_pow,Real.log_mul (by norm_num) hLs0.ne'] at hlog
  rw [Real.log_mul hn0.ne' hLs0.ne']
  norm_num only [Nat.cast_ofNat] at hlog
  nlinarith [Real.log_two_lt_d9]

theorem nearbyCoefficientHeight_log_bound {n s:ℕ} (hn:3≤n) (hs:0<s)
    (hL:2*Real.log n≤Real.log s) :
    Real.log (nearbyCoefficientHeight n s)≤301*Real.log ((n:ℝ)*Real.log s) := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hLs0 : 0<Real.log s := by linarith
  have hlogL : 0≤Real.log (Real.log s) := Real.log_nonneg (by linarith)
  have h5 : Real.log 5≤3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<5)
      (by norm_num : (5:ℝ)≤2^3)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have h132 : Real.log 132≤8 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<132)
      (by norm_num : (132:ℝ)≤2^8)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  rw [nearbyCoefficientHeight,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hn0.ne',Real.log_pow,
    Real.log_mul (by norm_num) hLs0.ne',Real.log_mul hn0.ne' hLs0.ne']
  norm_num only [Nat.cast_ofNat]
  linarith

theorem NearbySimultaneousData.log_height_omega_bound {n s:ℕ} {H:ℝ}
    {W:WeightedNearbyPowerData n s H} (D:NearbySimultaneousData W)
    (hn:3≤n) (hs:0<s) (hL:2*Real.log n≤Real.log s) (hH:2≤H) (hHL:H≤Real.log s) :
    Real.log (nearbyCoefficientHeight n s*D.omega)≤2000*Real.log ((n:ℝ)*Real.log s) := by
  have hB : 0<nearbyCoefficientHeight n s := lt_of_lt_of_le (by norm_num)
    (nearbyCoefficientHeight_ge_four hn hs hL)
  have hOm : 0<D.omega := lt_of_lt_of_le (by norm_num) (D.omega_ge_one hn hs hL hH)
  have hlogB := nearbyCoefficientHeight_log_bound hn hs hL
  have hlogOm := D.log_omega_bound hn hs hL hH hHL
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hLs := (nearby_log_height_domain hn hs hL).2.1
  have hT : 0≤Real.log ((n:ℝ)*Real.log s) := Real.log_nonneg (by nlinarith)
  rw [Real.log_mul hB.ne' hOm.ne']
  linarith

end Laguerre
