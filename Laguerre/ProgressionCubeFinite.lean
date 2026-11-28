import Laguerre.ProgressionCubeUniform

/-!
Explicit finite numerical tests for the cubic progression theorem.
The step and smoothness cutoff may vary with the progression length;
no eventual threshold is interchanged with a varying parameter.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics
open scoped Topology

theorem cube_cutoff_error_explicit {k U P : ℕ} (hk : (1:ℝ)≤k) (hP : 0<P)
    (hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ))
    (hPlower : (k:ℝ)^(9/10:ℝ)/2≤P)
    (hgrowth : (64000:ℝ)≤(k:ℝ)^(2/5:ℝ)) :
    (((U/P)^2*(k/P):ℕ):ℝ)*((k:ℝ)/P) ≤ (k:ℝ)/1000 := by
  have hk0 : (0:ℝ)<k := by linarith
  obtain ⟨h₁,h₂⟩ := cube_cutoff_ratios hk hP hUupper hPlower
  have hnat₁ : ((U/P:ℕ):ℝ)≤(U:ℝ)/P := Nat.cast_div_le
  have hnat₂ : ((k/P:ℕ):ℝ)≤(k:ℝ)/P := Nat.cast_div_le
  have hfirst : (((U/P)^2*(k/P):ℕ):ℝ)*((k:ℝ)/P) ≤
      (4*(k:ℝ)^(1/5:ℝ))^2*(2*(k:ℝ)^(1/10:ℝ))^2 := by
    push_cast
    calc
      _ ≤ ((U:ℝ)/P)^2*((k:ℝ)/P)*((k:ℝ)/P) := by gcongr
      _ = ((U:ℝ)/P)^2*((k:ℝ)/P)^2 := by ring
      _ ≤ _ := by gcongr
  have heq : (4*(k:ℝ)^(1/5:ℝ))^2*(2*(k:ℝ)^(1/10:ℝ))^2 =
      64*(k:ℝ)^(3/5:ℝ) := by
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hk0.le,←Real.rpow_mul_natCast hk0.le]
    calc
      _ = 64*((k:ℝ)^((1/5:ℝ)*(2:ℕ))*(k:ℝ)^((1/10:ℝ)*(2:ℕ))) := by ring
      _ = _ := by rw [←Real.rpow_add hk0]; norm_num
  rw [heq] at hfirst
  apply hfirst.trans
  have hm := mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hk0.le (3/5:ℝ))
  have hid : (k:ℝ)^(2/5:ℝ)*(k:ℝ)^(3/5:ℝ) = k := by
    rw [←Real.rpow_add hk0]; norm_num
  rw [hid] at hm
  linarith

/-- Finite hypotheses suffice for the actual rough-prime witness, with
no requirement that the common difference or smoothness cutoff is fixed. -/
theorem rough_prime_non_cube_of_finite_tests {k d A M : ℕ}
    (hk : 1 ≤ k) (hd : 0 < d)
    (hA : (k:ℝ)^(5/2:ℝ) ≤ A) (hAd : A.Coprime d)
    (h04 : (64000:ℝ) ≤ (k:ℝ)^(2/5:ℝ))
    (h05 : 65536*(d:ℝ)^3 < (k:ℝ)^(1/2:ℝ))
    (h09 : (2:ℝ) ≤ (k:ℝ)^(9/10:ℝ))
    (hlog : 1000 ≤ Real.log k)
    (hcount : (M.primeCounting:ℝ) ≤ (k:ℝ)/1000) :
    ∃ j < k, ∃ p : ℕ, p.Prime ∧ M < p ∧ p ∣ A+d*j ∧
      ¬3 ∣ (A+d*j).factorization p := by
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
  have hnot := not_all_smooth_cubes_of_estimates hApos hd hP hU hAd hshort hlarge
    hspacing hcut hlog hlogP hlogU hcount herr
  push Not at hnot
  exact hnot

end Laguerre
