import Laguerre.ProgressionCubeFinite
import Laguerre.EffectivePrimeIntervals
import Laguerre.EffectiveLargeParameter

/-! Fully numerical rough-prime cube-progressions. The coarse prime
counting bound used here is elementary and unconditional: the numerical
Chebyshev-error hypothesis is not used by any theorem in this module. -/

namespace Laguerre.EffectiveCutoff
open Real Finset

/-- The explicit elementary Chebyshev upper bound, with a convenient
coarse coefficient once `log n≤sqrt n`. -/
theorem primeCounting_le_five_mul_div_of_log_sqrt {n : ℕ}
    (hn : 1<n) (hslow : Real.log n≤Real.sqrt n) :
    (n.primeCounting : ℝ)≤5*(n : ℝ)/Real.log n := by
  have hnr : (1 : ℝ)<n := by exact_mod_cast hn
  have hn0 : (0 : ℝ)<n := by linarith
  have hu : 0<Real.log n := Real.log_pos hnr
  have hp := Chebyshev.pi_le_log4_mul_div hnr
  rw [Nat.floor_natCast,Real.log_sqrt hn0.le] at hp
  have hlog2 : Real.log 2≤1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have hlog4 : Real.log 4≤2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hprod : Real.sqrt n*Real.log n≤(n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hslow (Real.sqrt_nonneg (n : ℝ))
    simpa only [Real.mul_self_sqrt hn0.le] using hh
  have hm := mul_le_mul_of_nonneg_right hp hu.le
  have hid : (Real.log 4*(n : ℝ)/(Real.log n/2)+Real.sqrt n)*Real.log n=
      2*Real.log 4*(n : ℝ)+Real.sqrt n*Real.log n := by
    field_simp
  rw [hid] at hm
  apply (le_div_iff₀ hu).mpr
  have hscaled := mul_le_mul_of_nonneg_right hlog4 hn0.le
  nlinarith

/-- A specified degree threshold for the coarse prime-counting bound. -/
theorem primeCounting_le_five_mul_div {n : ℕ} (hn : 3^9≤n) :
    (n.primeCounting : ℝ)≤5*(n : ℝ)/Real.log n := by
  have hn1 : 1<n := by norm_num at hn; omega
  have hslow := constant_log_pow_lt_rpow_of_threshold 1 1 2 n (by decide)
    (by norm_num [logPowerThreshold]; norm_num at hn; exact hn)
  apply primeCounting_le_five_mul_div_of_log_sqrt hn1
  simpa only [Nat.cast_one,one_mul,pow_one,Nat.cast_ofNat,Real.sqrt_eq_rpow] using hslow.le

/-- A fixed scaled prime support has at most one thousandth as many
members as the progression length beyond a displayed logarithmic gate. -/
theorem scaled_primeCounting_le_explicit {C k L : ℕ}
    (hC : 0<C) (hL : 5000*C≤L) (hk : 3^L≤k) :
    ((C*k).primeCounting : ℝ)≤(k : ℝ)/1000 := by
  have hL9 : 9≤L := by omega
  have hk9 : 3^9≤k := (pow_le_pow_right' (by decide : 1≤(3 : ℕ)) hL9).trans hk
  have hkC : k≤C*k := Nat.le_mul_of_pos_left k hC
  have hM9 : 3^9≤C*k := hk9.trans hkC
  have hk0 : (0 : ℝ)<k := by
    exact_mod_cast ((pow_pos (by decide : 0<3) _).trans_le hk : 0<k)
  have hMC : (0 : ℝ)<C*k := by positivity
  have hlog := Real.log_le_log hk0 (show (k : ℝ)≤((C*k : ℕ) : ℝ) by exact_mod_cast hkC)
  have hlogk := log_ge_of_three_pow hk
  have hLreal : 5000*(C : ℝ)≤L := by exact_mod_cast hL
  have hlogM : 5000*(C : ℝ)≤Real.log ((C*k : ℕ) : ℝ) := by linarith
  have hC0 : (0 : ℝ)<C := by exact_mod_cast hC
  have hu : 0<Real.log ((C*k : ℕ) : ℝ) := by linarith
  apply (primeCounting_le_five_mul_div hM9).trans
  apply (div_le_iff₀ hu).mpr
  have hm := mul_le_mul_of_nonneg_left hlogM hk0.le
  push_cast at hm
  push_cast
  nlinarith

/-- A common explicit length for every positive step at most `D` and
smoothness cutoff `C*k`. -/
def roughCubeCutoff (D C : ℕ) : ℕ :=
  max (64001^5) (max ((65536*D^3+1)^2) (3^(5000*C+1000)))

/-- The numerical gates in the finite cubic obstruction, uniformly over
all positive steps up to the supplied natural bound. -/
theorem rough_cube_cutoff_bounds {D C k d : ℕ}
    (hC : 0<C) (hd : 0<d) (hdD : d≤D) (hk : roughCubeCutoff D C≤k) :
    1≤k ∧ (64000 : ℝ)≤(k : ℝ)^(2/5 : ℝ) ∧
      65536*(d : ℝ)^3<(k : ℝ)^(1/2 : ℝ) ∧
      (2 : ℝ)≤(k : ℝ)^(9/10 : ℝ) ∧ 1000≤Real.log k ∧
      ((C*k).primeCounting : ℝ)≤(k : ℝ)/1000 := by
  have hk04 : 64001^5≤k := (le_max_left _ _).trans hk
  have hk05 : (65536*D^3+1)^2≤k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hklog : 3^(5000*C+1000)≤k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk0 : 0<k := (pow_pos (by decide : 0<3) _).trans_le hklog
  have hk1 : (1 : ℝ)≤k := by exact_mod_cast hk0
  have h04' := constant_lt_rpow_of_power_threshold (M:=64000) (by decide : 0<5) hk04
  norm_num only [Nat.cast_ofNat] at h04'
  have h04 : (64000 : ℝ)≤(k : ℝ)^(2/5 : ℝ) := h04'.le.trans
    (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ)/5≤2/5))
  have h05' := constant_lt_rpow_of_power_threshold (M:=65536*D^3) (by decide : 0<2) hk05
  push_cast at h05'
  have hdbound : 65536*(d : ℝ)^3≤65536*(D : ℝ)^3 := by gcongr
  have h09 : (2 : ℝ)≤(k : ℝ)^(9/10 : ℝ) := (by norm_num : (2 : ℝ)≤64000).trans
    (h04.trans (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)))
  have hlog := log_ge_of_three_pow hklog
  push_cast at hlog
  exact ⟨hk0,h04,hdbound.trans_lt h05',h09,by linarith [Nat.cast_nonneg (α:=ℝ) C],
    scaled_primeCounting_le_explicit hC (by omega) hklog⟩

/-- An unconditional, fully numerical version of the bounded-step rough
prime noncube theorem. The bound is uniform in the starting value. -/
theorem rough_prime_non_cube_explicit {D C k d A : ℕ}
    (hC : 0<C) (hd : 0<d) (hdD : d≤D) (hk : roughCubeCutoff D C≤k)
    (hA : (k : ℝ)^(5/2 : ℝ)≤A) (hAd : A.Coprime d) :
    ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
      ¬3∣(A+d*j).factorization p := by
  obtain ⟨hk1,h04,h05,h09,hlog,hcount⟩ := rough_cube_cutoff_bounds hC hd hdD hk
  exact rough_prime_non_cube_of_finite_tests hk1 hd hA hAd h04 h05 h09 hlog hcount

/-- Pointwise dense-set form of the finite cubic obstruction. -/
theorem rough_prime_non_cube_on_dense_set_of_finite_tests {k d A M : ℕ}
    (hk : 1≤k) (hd : 0<d) (hA : (k : ℝ)^(5/2 : ℝ)≤A) (hAd : A.Coprime d)
    (h04 : (64000 : ℝ)≤(k : ℝ)^(2/5 : ℝ))
    (h05 : 65536*(d : ℝ)^3<(k : ℝ)^(1/2 : ℝ))
    (h09 : (2 : ℝ)≤(k : ℝ)^(9/10 : ℝ)) (hlog : 1000≤Real.log k)
    (hcount : (M.primeCounting : ℝ)≤(k : ℝ)/1000)
    (I : Finset ℕ) (hI : I⊆range k) (hIdense : (999/1000 : ℝ)*k≤I.card) :
    ∃ j∈I, ∃ p : ℕ, p.Prime ∧ M<p ∧ p∣A+d*j ∧
      ¬3∣(A+d*j).factorization p := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let U : ℕ := ⌈(k:ℝ)^(11/10:ℝ)⌉₊
  let P : ℕ := ⌊(k:ℝ)^(9/10:ℝ)⌋₊
  have hpowU : (1:ℝ)≤(k:ℝ)^(11/10:ℝ) := Real.one_le_rpow hk' (by norm_num)
  have hU : 0<U := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hk0 _)
  have hP : 0<P := Nat.floor_pos.mpr (by linarith : (1:ℝ)≤(k:ℝ)^(9/10:ℝ))
  have hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ) := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hk0.le (11/10:ℝ))
    change (U:ℝ)<(k:ℝ)^(11/10:ℝ)+1 at hceil
    linarith
  have hPlower : (k:ℝ)^(9/10:ℝ)/2≤P := by
    have hfloor := Nat.lt_floor_add_one ((k:ℝ)^(9/10:ℝ))
    change (k:ℝ)^(9/10:ℝ)<(P:ℝ)+1 at hfloor
    linarith
  have hlogP : Real.log P≤(9/10:ℝ)*Real.log k := by
    have h := Real.log_le_log (show (0:ℝ)<P by exact_mod_cast hP)
      (Nat.floor_le (Real.rpow_nonneg hk0.le (9/10:ℝ)))
    change Real.log P≤Real.log ((k:ℝ)^(9/10:ℝ)) at h
    simpa only [Real.log_rpow hk0] using h
  have hlogU : (11/10:ℝ)*Real.log k≤Real.log U := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hk0 (11/10:ℝ))
      (Nat.le_ceil ((k:ℝ)^(11/10:ℝ)))
    change Real.log ((k:ℝ)^(11/10:ℝ))≤Real.log U at h
    simpa only [Real.log_rpow hk0] using h
  have herr := cube_cutoff_error_explicit hk' hP hUupper hPlower h04
  have hApos : 0<A := by exact_mod_cast (Real.rpow_pos_of_pos hk0 (5/2:ℝ)).trans_le hA
  obtain ⟨hshort,hlarge,hspacing,hcut⟩ := cube_cutoff_heights hk' hd hA hUupper hPlower h04 h05
  have hnot := not_all_smooth_cubes_on_dense_set_of_estimates hApos hd hP hU hAd hshort hlarge
    hspacing hcut hlog hlogP hlogU hcount herr I hI hIdense
  push Not at hnot
  exact hnot

/-- The same explicit bounded-step cutoff survives deletion of at most
one thousandth of the progression indices. -/
theorem rough_prime_non_cube_on_dense_set_explicit {D C k d A : ℕ}
    (hC : 0<C) (hd : 0<d) (hdD : d≤D) (hk : roughCubeCutoff D C≤k)
    (hA : (k : ℝ)^(5/2 : ℝ)≤A) (hAd : A.Coprime d)
    (I : Finset ℕ) (hI : I⊆range k) (hIdense : (999/1000 : ℝ)*k≤I.card) :
    ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
      ¬3∣(A+d*j).factorization p := by
  obtain ⟨hk1,h04,h05,h09,hlog,hcount⟩ := rough_cube_cutoff_bounds hC hd hdD hk
  exact rough_prime_non_cube_on_dense_set_of_finite_tests hk1 hd hA hAd h04 h05 h09 hlog hcount I hI hIdense

end Laguerre.EffectiveCutoff
