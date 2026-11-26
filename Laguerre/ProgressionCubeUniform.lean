import Laguerre.ProgressionCubeObstruction
import Laguerre.PrimeCountingDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform exclusion of smooth-coefficient cube progressions

The finite cubic obstruction is applied with coefficients cut off at
`ceil(k^(11/10))` and shared factors cut off at `floor(k^(9/10))`.
The resulting threshold is uniform in the initial term `A`.
-/

namespace Laguerre
open Finset Real Filter Asymptotics
open scoped Topology

/-- Rational-power bounds for the coefficient and prime cutoffs. -/
theorem cube_cutoff_ratios {k U P : ℕ}
    (hk : (1:ℝ)≤k) (hP : 0<P)
    (hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ))
    (hPlower : (k:ℝ)^(9/10:ℝ)/2≤P) :
    (U:ℝ)/P ≤ 4*(k:ℝ)^(1/5:ℝ) ∧
    (k:ℝ)/P ≤ 2*(k:ℝ)^(1/10:ℝ) := by
  have hk0 : (0:ℝ)<k := by linarith
  have hP0 : (0:ℝ)<P := by exact_mod_cast hP
  have heq₁ : (4*(k:ℝ)^(1/5:ℝ))*((k:ℝ)^(9/10:ℝ)/2) =
      2*(k:ℝ)^(11/10:ℝ) := by
    calc
      _ = 2*((k:ℝ)^(1/5:ℝ)*(k:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hk0]; norm_num
  have heq₂ : (2*(k:ℝ)^(1/10:ℝ))*((k:ℝ)^(9/10:ℝ)/2) = (k:ℝ) := by
    calc
      _ = (k:ℝ)^(1/10:ℝ)*(k:ℝ)^(9/10:ℝ) := by ring
      _ = _ := by rw [←Real.rpow_add hk0]; norm_num
  constructor
  · apply (div_le_iff₀ hP0).mpr
    calc
      (U:ℝ) ≤ 2*(k:ℝ)^(11/10:ℝ) := hUupper
      _ = (4*(k:ℝ)^(1/5:ℝ))*((k:ℝ)^(9/10:ℝ)/2) := heq₁.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hPlower (by positivity)
  · apply (div_le_iff₀ hP0).mpr
    calc
      (k:ℝ) = (2*(k:ℝ)^(1/10:ℝ))*((k:ℝ)^(9/10:ℝ)/2) := heq₂.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hPlower (by positivity)

private theorem cube_cutoff_error {k U P : ℕ} (hk : (1:ℝ)≤k) (hP : 0<P)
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

/-- Uniform height and spacing bounds for the chosen cutoffs. The final
inequality additionally gives the vanishing cubic determinant. -/
theorem cube_cutoff_heights {k d A U P : ℕ}
    (hk : (1:ℝ)≤k) (hd : 0<d)
    (hA : (k:ℝ)^(5/2:ℝ)≤A)
    (hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ))
    (hPlower : (k:ℝ)^(9/10:ℝ)/2≤P)
    (hgrowth : (64000:ℝ)≤(k:ℝ)^(2/5:ℝ))
    (hdgrowth : 65536*(d:ℝ)^3<(k:ℝ)^(1/2:ℝ)) :
    d*k≤A ∧ U*k<A ∧ (d*k)^2<4*A ∧ 64*(d*k)^3*U^4<A*P^6 := by
  have hk0 : (0:ℝ)<k := by linarith
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hd0 : (0:ℝ)<d := by linarith
  have hA0 : (0:ℝ)<A := (Real.rpow_pos_of_pos hk0 _).trans_le hA
  have hd2 : (d:ℝ)^2≤65536*(d:ℝ)^3 := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  have hdle : (d:ℝ)<(k:ℝ)^(1/2:ℝ) := by
    have hdd : (d:ℝ)≤(d:ℝ)^2 := by nlinarith
    exact (hdd.trans hd2).trans_lt hdgrowth
  have hshort : (d:ℝ)*k≤A := by
    calc
      _ ≤ (k:ℝ)^(1/2:ℝ)*(k:ℝ)^1 := by
        simpa only [pow_one] using mul_le_mul_of_nonneg_right hdle.le hk0.le
      _ = (k:ℝ)^(3/2:ℝ) := by
        rw [←Real.rpow_natCast,←Real.rpow_add hk0]; norm_num
      _ ≤ (k:ℝ)^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
      _ ≤ A := hA
  have hlarge : (U:ℝ)*k<A := by
    have hm := mul_lt_mul_of_pos_right (show (2:ℝ)<(k:ℝ)^(2/5:ℝ) by linarith)
      (Real.rpow_pos_of_pos hk0 (21/10:ℝ))
    have hid : (k:ℝ)^(2/5:ℝ)*(k:ℝ)^(21/10:ℝ)=(k:ℝ)^(5/2:ℝ) := by
      rw [←Real.rpow_add hk0]; norm_num
    rw [hid] at hm
    calc
      (U:ℝ)*k ≤ (2*(k:ℝ)^(11/10:ℝ))*k := mul_le_mul_of_nonneg_right hUupper hk0.le
      _ = 2*(k:ℝ)^(21/10:ℝ) := by
        have hid' : (k:ℝ)^(11/10:ℝ)*(k:ℝ)=(k:ℝ)^(21/10:ℝ) := by
          calc
            _ = (k:ℝ)^(11/10:ℝ)*(k:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hk0]; norm_num
        rw [mul_assoc,hid']
      _ < (k:ℝ)^(5/2:ℝ) := hm
      _ ≤ A := hA
  have hspacing : ((d:ℝ)*k)^2<4*A := by
    have hm := mul_lt_mul_of_pos_right (hd2.trans_lt hdgrowth) (pow_pos hk0 2)
    have hid : (k:ℝ)^(1/2:ℝ)*(k:ℝ)^2=(k:ℝ)^(5/2:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_add hk0]; norm_num
    rw [hid] at hm
    nlinarith only [hm,hA,hA0]
  have hcut : 64*((d:ℝ)*k)^3*(U:ℝ)^4<(A:ℝ)*(P:ℝ)^6 := by
    have hu4 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) U) hUupper 4
    have hp6 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(k:ℝ)^(9/10:ℝ)/2) hPlower 6
    have hleft : 64*((d:ℝ)*k)^3*(U:ℝ)^4 ≤
        1024*(d:ℝ)^3*(k:ℝ)^(37/5:ℝ) := by
      calc
        _ ≤ 64*((d:ℝ)*k)^3*(2*(k:ℝ)^(11/10:ℝ))^4 :=
          mul_le_mul_of_nonneg_left hu4 (by positivity)
        _ = 1024*(d:ℝ)^3*((k:ℝ)^3*((k:ℝ)^(11/10:ℝ))^4) := by ring
        _ = _ := by
          rw [←Real.rpow_mul_natCast hk0.le,
            ←Real.rpow_natCast (k:ℝ) 3,←Real.rpow_add hk0]
          norm_num
    have hright : (k:ℝ)^(79/10:ℝ)/64≤(A:ℝ)*(P:ℝ)^6 := by
      calc
        _ = (k:ℝ)^(5/2:ℝ)*((k:ℝ)^(9/10:ℝ)/2)^6 := by
          rw [div_pow,←Real.rpow_mul_natCast hk0.le,←mul_div_assoc,←Real.rpow_add hk0]
          norm_num
        _ ≤ _ := mul_le_mul hA hp6 (by positivity) (Nat.cast_nonneg (α:=ℝ) A)
    have hm := mul_lt_mul_of_pos_right hdgrowth (Real.rpow_pos_of_pos hk0 (37/5:ℝ))
    have hid : (k:ℝ)^(1/2:ℝ)*(k:ℝ)^(37/5:ℝ)=(k:ℝ)^(79/10:ℝ) := by
      rw [←Real.rpow_add hk0]; norm_num
    rw [hid] at hm
    linarith
  exact ⟨by exact_mod_cast hshort,by exact_mod_cast hlarge,
    by exact_mod_cast hspacing,by exact_mod_cast hcut⟩

/-- Prime-counting density remains zero after a fixed positive scaling. -/
theorem eventually_scaled_prime_count (C : ℕ) (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, ((C*k).primeCounting:ℝ) ≤ (k:ℝ)/1000 := by
  have hC' : (0:ℝ)<C := by exact_mod_cast hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_primeCounting_lt_mul (show (0:ℝ)<1/(1000*(C:ℝ)) by positivity))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hbig : N≤C*k := hk.trans (Nat.le_mul_of_pos_left k hC)
  have h := hN (C*k) hbig
  have heq : (1/(1000*(C:ℝ)))*((C*k:ℕ):ℝ)=(k:ℝ)/1000 := by
    push_cast
    field_simp
  rw [heq] at h
  exact h.le

/-- For each fixed positive step and smoothness multiplier, a sufficiently
long primitive progression starting at `k^(5/2)` has a prime above `C*k`
whose exponent is not divisible by three. The degree threshold is
independent of the initial term and remains valid after omitting at most
one thousandth of the indices. -/
theorem eventually_rough_prime_non_cube_on_dense_set (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h04 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp hcast).eventually_ge_atTop 64000
  have h05 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hcast).eventually_gt_atTop
    (65536*(d:ℝ)^3)
  have h09 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp hcast).eventually_ge_atTop 2
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1000
  filter_upwards [h04,h05,h09,hlog,eventually_scaled_prime_count C hC,
    eventually_ge_atTop (1:ℕ)] with k h04 h05 h09 hlog hcount hk
  dsimp only [Function.comp_def] at h04 h05 h09 hlog
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith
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
  have herr := cube_cutoff_error hk' hP hUupper hPlower h04
  intro A hA hAd I hI hIdense
  have hApos : 0<A := by exact_mod_cast (Real.rpow_pos_of_pos hk0 (5/2:ℝ)).trans_le hA
  obtain ⟨hshort,hlarge,hspacing,hcut⟩ := cube_cutoff_heights hk' hd hA hUupper hPlower h04 h05
  have hnot := not_all_smooth_cubes_on_dense_set_of_estimates hApos hd hP hU hAd hshort hlarge
    hspacing hcut hlog hlogP hlogU hcount herr I hI hIdense
  push Not at hnot
  exact hnot

/-- Specialization of the dense-set result to every term of the progression. -/
theorem eventually_rough_prime_non_cube (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  filter_upwards [eventually_rough_prime_non_cube_on_dense_set d C hd hC] with k hk
  intro A hA hAd
  simpa only [mem_range] using hk A hA hAd (range k) subset_rfl
    (by simp only [card_range]; nlinarith [Nat.cast_nonneg (α:=ℝ) k])

/-- Existential-threshold form of the uniform cubic progression theorem. -/
theorem exists_rough_prime_non_cube (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∃ K : ℕ, ∀ k A : ℕ, K≤k →
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_rough_prime_non_cube d C hd hC)
  exact ⟨K,fun k A hk hA hAd=>hK k hk A hA hAd⟩

/-- A common threshold for a bounded set of positive common differences. -/
theorem exists_rough_prime_non_cube_bounded_steps (D C : ℕ) (hC : 0<C) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
    apply (Finset.eventually_all (Finset.Icc 1 D)).mpr
    intro d hd
    exact eventually_rough_prime_non_cube d C (Finset.mem_Icc.mp hd).1 hC
  exact eventually_atTop.mp h

/-- A uniform threshold that still works after omitting at most one
thousandth of the indices. -/
theorem exists_rough_prime_non_cube_on_dense_set (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∃ K : ℕ, ∀ k A : ℕ, K≤k →
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (eventually_rough_prime_non_cube_on_dense_set d C hd hC)
  exact ⟨K,fun k A hk hA hAd=>hK k hk A hA hAd⟩

/-- The dense-set threshold may be chosen uniformly over bounded steps. -/
theorem exists_rough_prime_non_cube_on_dense_set_bounded_steps
    (D C : ℕ) (hC : 0<C) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
    apply (Finset.eventually_all (Finset.Icc 1 D)).mpr
    intro d hd
    exact eventually_rough_prime_non_cube_on_dense_set d C (Finset.mem_Icc.mp hd).1 hC
  exact eventually_atTop.mp h

end Laguerre
