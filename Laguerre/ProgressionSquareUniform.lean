import Laguerre.ProgressionSquareObstruction
import Laguerre.ProgressionCubeUniform

/-!
# Uniform exclusion of smooth-coefficient square progressions

The square lattice count replaces the vanishing determinant used for
cubes. Its exceptional-factor loss is `O(k^(19/20))`, after multiplication
by the maximal number of occurrences of each factor. This still leaves
a positive gap in the logarithmic-mass argument.
-/

namespace Laguerre
open Finset Real Filter Asymptotics
open scoped Topology

private theorem square_cutoff_tests {k d U P Q H : ℕ}
    (hk : (1:ℝ)≤k) (hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ))
    (hPlower : (k:ℝ)^(9/10:ℝ)/2≤P)
    (hQlower : 16*(d:ℝ)*(k:ℝ)^(3/10:ℝ)≤Q)
    (hHlower : 4*(k:ℝ)^(3/20:ℝ)≤H) :
    2*d*k*U≤Q*P^2 ∧ 2*U*k≤(H*P)^2 := by
  have hk0 : (0:ℝ)<k := by linarith
  have hu := mul_le_mul_of_nonneg_left hUupper (show 0≤2*(d:ℝ)*k by positivity)
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(k:ℝ)^(9/10:ℝ)/2) hPlower 2
  have hq := mul_le_mul hQlower hp (by positivity) (Nat.cast_nonneg (α:=ℝ) Q)
  have hleft : 2*(d:ℝ)*k*(2*(k:ℝ)^(11/10:ℝ))=
      4*(d:ℝ)*(k:ℝ)^(21/10:ℝ) := by
    calc
      _ = 4*(d:ℝ)*((k:ℝ)^(1:ℝ)*(k:ℝ)^(11/10:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add hk0]; norm_num
  have hright : 16*(d:ℝ)*(k:ℝ)^(3/10:ℝ)*((k:ℝ)^(9/10:ℝ)/2)^2=
      4*(d:ℝ)*(k:ℝ)^(21/10:ℝ) := by
    rw [div_pow]
    calc
      _ = 4*(d:ℝ)*((k:ℝ)^(3/10:ℝ)*((k:ℝ)^(9/10:ℝ))^2) := by ring
      _ = _ := by rw [←Real.rpow_mul_natCast hk0.le,←Real.rpow_add hk0]; norm_num
  rw [hleft] at hu
  rw [hright] at hq
  have hfirst : 2*(d:ℝ)*k*U≤(Q:ℝ)*(P:ℝ)^2 := hu.trans hq
  have hu₂ := mul_le_mul_of_nonneg_right hUupper (show (0:ℝ)≤2*k by positivity)
  have hh := mul_le_mul hHlower hPlower (by positivity) (Nat.cast_nonneg (α:=ℝ) H)
  have hh₂ := pow_le_pow_left₀ (by positivity :
    (0:ℝ)≤(4*(k:ℝ)^(3/20:ℝ))*((k:ℝ)^(9/10:ℝ)/2)) hh 2
  have hleft₂ : (2*(k:ℝ)^(11/10:ℝ))*(2*k)=4*(k:ℝ)^(21/10:ℝ) := by
    calc
      _ = 4*((k:ℝ)^(11/10:ℝ)*(k:ℝ)^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add hk0]; norm_num
  have hright₂ : ((4*(k:ℝ)^(3/20:ℝ))*((k:ℝ)^(9/10:ℝ)/2))^2=
      4*(k:ℝ)^(21/10:ℝ) := by
    calc
      _ = 4*((k:ℝ)^(3/20:ℝ)*(k:ℝ)^(9/10:ℝ))^2 := by ring
      _ = _ := by rw [←Real.rpow_add hk0,←Real.rpow_mul_natCast hk0.le]; norm_num
  rw [hleft₂] at hu₂
  rw [hright₂] at hh₂
  have hsecond : 2*(U:ℝ)*k≤((H:ℝ)*P)^2 := by nlinarith only [hu₂,hh₂]
  exact ⟨by exact_mod_cast hfirst,by exact_mod_cast hsecond⟩

private theorem square_cutoff_error {k d U P Q H : ℕ}
    (hk : (1:ℝ)≤k) (hd : 0<d) (hP : 0<P)
    (hUupper : (U:ℝ)≤2*(k:ℝ)^(11/10:ℝ))
    (hPlower : (k:ℝ)^(9/10:ℝ)/2≤P)
    (hQupper : (Q:ℝ)≤17*(d:ℝ)*(k:ℝ)^(3/10:ℝ))
    (hHupper : (H:ℝ)≤5*(k:ℝ)^(3/20:ℝ))
    (hgrowth : 6720000*(d:ℝ)≤(k:ℝ)^(1/20:ℝ)) :
    (((U/P)^2*(2*Q+1)*(H+1):ℕ):ℝ)*((k:ℝ)/P)≤(k:ℝ)/1000 := by
  have hk0 : (0:ℝ)<k := by linarith
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hq1 : (1:ℝ)≤(d:ℝ)*(k:ℝ)^(3/10:ℝ) :=
    one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_rpow hk (by norm_num))
  have hh1 : (1:ℝ)≤(k:ℝ)^(3/20:ℝ) := Real.one_le_rpow hk (by norm_num)
  have hq : (2*Q+1:ℕ)≤35*(d:ℝ)*(k:ℝ)^(3/10:ℝ) := by push_cast; nlinarith only [hQupper,hq1]
  have hh : (H+1:ℕ)≤6*(k:ℝ)^(3/20:ℝ) := by push_cast; linarith
  obtain ⟨h₁,h₂⟩ := cube_cutoff_ratios hk hP hUupper hPlower
  have hnat : ((U/P:ℕ):ℝ)≤(U:ℝ)/P := Nat.cast_div_le
  have hfirst : (((U/P)^2*(2*Q+1)*(H+1):ℕ):ℝ)*((k:ℝ)/P)≤
      (4*(k:ℝ)^(1/5:ℝ))^2*(35*(d:ℝ)*(k:ℝ)^(3/10:ℝ))*
        (6*(k:ℝ)^(3/20:ℝ))*(2*(k:ℝ)^(1/10:ℝ)) := by
    push_cast at hq hh ⊢
    calc
      _ ≤ ((U:ℝ)/P)^2*(2*(Q:ℝ)+1)*(H+1)*((k:ℝ)/P) := by gcongr
      _ ≤ _ := by gcongr
  have hid : (4*(k:ℝ)^(1/5:ℝ))^2*(35*(d:ℝ)*(k:ℝ)^(3/10:ℝ))*
      (6*(k:ℝ)^(3/20:ℝ))*(2*(k:ℝ)^(1/10:ℝ))=
      6720*(d:ℝ)*(k:ℝ)^(19/20:ℝ) := by
    calc
      _ = 6720*(d:ℝ)*((((k:ℝ)^(1/5:ℝ))^2*(k:ℝ)^(3/10:ℝ))*
        (k:ℝ)^(3/20:ℝ)*(k:ℝ)^(1/10:ℝ)) := by ring
      _ = _ := by
        rw [←Real.rpow_mul_natCast hk0.le,←Real.rpow_add hk0,
          ←Real.rpow_add hk0,←Real.rpow_add hk0]
        norm_num
  rw [hid] at hfirst
  apply hfirst.trans
  have hm := mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hk0.le (19/20:ℝ))
  have hid' : (k:ℝ)^(1/20:ℝ)*(k:ℝ)^(19/20:ℝ)=k := by
    rw [←Real.rpow_add hk0]; norm_num
  rw [hid'] at hm
  linarith

/-- A sufficiently long primitive progression beginning at `k^(5/2)`
contains a prime above `C*k` to an odd exponent, even after omitting
at most one thousandth of the indices. -/
theorem eventually_rough_prime_non_square_on_dense_set (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
  have hcast : Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h004 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp hcast).eventually_ge_atTop
    (6720000*(d:ℝ))
  have h04 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp hcast).eventually_ge_atTop 64000
  have h05 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hcast).eventually_gt_atTop
    (65536*(d:ℝ)^3)
  have h09 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp hcast).eventually_ge_atTop 2
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1000
  filter_upwards [h004,h04,h05,h09,hlog,eventually_scaled_prime_count C hC,
    eventually_ge_atTop (1:ℕ)] with k h004 h04 h05 h09 hlog hcount hk
  dsimp only [Function.comp_def] at h004 h04 h05 h09 hlog
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith
  let U : ℕ := ⌈(k:ℝ)^(11/10:ℝ)⌉₊
  let P : ℕ := ⌊(k:ℝ)^(9/10:ℝ)⌋₊
  let Q : ℕ := ⌈16*(d:ℝ)*(k:ℝ)^(3/10:ℝ)⌉₊
  let H : ℕ := ⌈4*(k:ℝ)^(3/20:ℝ)⌉₊
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hpowU : (1:ℝ)≤(k:ℝ)^(11/10:ℝ) := Real.one_le_rpow hk' (by norm_num)
  have hpowQ : (1:ℝ)≤(d:ℝ)*(k:ℝ)^(3/10:ℝ) :=
    one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_rpow hk' (by norm_num))
  have hpowH : (1:ℝ)≤(k:ℝ)^(3/20:ℝ) := Real.one_le_rpow hk' (by norm_num)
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
  have hQlower : 16*(d:ℝ)*(k:ℝ)^(3/10:ℝ)≤Q := Nat.le_ceil _
  have hHlower : 4*(k:ℝ)^(3/20:ℝ)≤H := Nat.le_ceil _
  have hQupper : (Q:ℝ)≤17*(d:ℝ)*(k:ℝ)^(3/10:ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0≤16*(d:ℝ)*(k:ℝ)^(3/10:ℝ) by positivity)
    change (Q:ℝ)<16*(d:ℝ)*(k:ℝ)^(3/10:ℝ)+1 at hceil
    nlinarith only [hceil,hpowQ]
  have hHupper : (H:ℝ)≤5*(k:ℝ)^(3/20:ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0≤4*(k:ℝ)^(3/20:ℝ) by positivity)
    change (H:ℝ)<4*(k:ℝ)^(3/20:ℝ)+1 at hceil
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
  obtain ⟨hdetcut,hlinecut⟩ := square_cutoff_tests hk' hUupper hPlower hQlower hHlower
  have herr := square_cutoff_error hk' hd hP hUupper hPlower hQupper hHupper h004
  intro A hA hAd I hI hIdense
  have hApos : 0<A := by exact_mod_cast (Real.rpow_pos_of_pos hk0 (5/2:ℝ)).trans_le hA
  obtain ⟨hshort,hlarge,hspacing,_⟩ := cube_cutoff_heights hk' hd hA hUupper hPlower h04 h05
  have hnot := not_all_smooth_squares_on_dense_set_of_estimates hApos hd hP hU hAd hshort hlarge
    hspacing hdetcut hlinecut hlog hlogP hlogU hcount herr I hI hIdense
  push Not at hnot
  exact hnot

/-- Specialization of the dense-set result to every term of the progression. -/
theorem eventually_rough_prime_non_square (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
  filter_upwards [eventually_rough_prime_non_square_on_dense_set d C hd hC] with k hk
  intro A hA hAd
  simpa only [mem_range] using hk A hA hAd (range k) subset_rfl
    (by simp only [card_range]; nlinarith [Nat.cast_nonneg (α:=ℝ) k])

/-- Existential-threshold form of the uniform square progression theorem. -/
theorem exists_rough_prime_non_square (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∃ K : ℕ, ∀ k A : ℕ, K≤k →
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_rough_prime_non_square d C hd hC)
  exact ⟨K,fun k A hk hA hAd=>hK k hk A hA hAd⟩

/-- A uniform threshold that still works after omitting at most one
thousandth of the indices. -/
theorem exists_rough_prime_non_square_on_dense_set (d C : ℕ) (hd : 0<d) (hC : 0<C) :
    ∃ K : ℕ, ∀ k A : ℕ, K≤k →
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (eventually_rough_prime_non_square_on_dense_set d C hd hC)
  exact ⟨K,fun k A hk hA hAd=>hK k hk A hA hAd⟩

/-- The dense-set threshold may be chosen uniformly over bounded steps. -/
theorem exists_rough_prime_non_square_on_dense_set_bounded_steps
    (D C : ℕ) (hC : 0<C) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ d∈Finset.Icc 1 D, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∀ I : Finset ℕ, I⊆range k → (999/1000:ℝ)*k≤I.card →
      ∃ j∈I, ∃ p : ℕ, p.Prime ∧ C*k<p ∧ p∣A+d*j ∧
        ¬2∣(A+d*j).factorization p := by
    apply (Finset.eventually_all (Finset.Icc 1 D)).mpr
    intro d hd
    exact eventually_rough_prime_non_square_on_dense_set d C (Finset.mem_Icc.mp hd).1 hC
  exact eventually_atTop.mp h

end Laguerre
