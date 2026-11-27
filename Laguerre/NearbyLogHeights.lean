import Laguerre.NearbyLogBasis

/-!
# Height bounds for the nearby logarithmic bases

These elementary bounds retain the separate cofactor, extracted-root,
prime and reference-node heights. Their product is the weighted height
product needed by the simultaneous logarithmic-form theorem.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

theorem nearby_log_height_domain {n s : ℕ} (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) :
    1≤Real.log n ∧ 2≤Real.log s ∧ n≤s ∧
      Real.log ((s:ℝ)+n)≤2*Real.log s := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs0 : (0:ℝ)<s := by exact_mod_cast hs
  have hu : 1≤Real.log n := (Real.le_log_iff_exp_le hn0).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
  have hL2 : 2≤Real.log s := by linarith
  have hns : n≤s := by
    exact_mod_cast (Real.log_le_log_iff hn0 hs0).mp (by linarith : Real.log n≤Real.log s)
  refine ⟨hu,hL2,hns,?_⟩
  have hns' : (n:ℝ)≤s := by exact_mod_cast hns
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(s:ℝ)+n)
    (show (s:ℝ)+n≤2*s by linarith)
  rw [Real.log_mul (by norm_num) hs0.ne'] at hh
  linarith [Real.log_two_lt_d9]

theorem WeightedNearbyPowerData.root_power_le_node {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i:Fin 8) :
    W.root i^W.width i≤W.node i.succ := by
  have hp : 0<∏p∈W.primes i,p^W.exponent i p :=
    Finset.prod_pos (fun p hp=>pow_pos (W.primes_prime i p hp).pos _)
  rw [W.factorization i]
  calc
    _ ≤ W.cofactor i*W.root i^W.width i := by
      simpa using Nat.mul_le_mul_right (W.root i^W.width i) (W.cofactor_pos i)
    _ ≤ _ := by
      simpa using Nat.mul_le_mul_left (W.cofactor i*W.root i^W.width i) hp

theorem WeightedNearbyPowerData.root_log_height {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (i:Fin 8) :
    Real.log (W.root i)≤4*max 1 (Real.log s/(n:ℝ)) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hx0 : (0:ℝ)<W.root i := by exact_mod_cast W.root_pos i
  have hxlog : 0≤Real.log (W.root i) :=
    Real.log_nonneg (by exact_mod_cast W.root_pos i)
  have hp : (W.root i:ℝ)^W.width i≤W.node i.succ := by
    exact_mod_cast W.root_power_le_node i
  have hlog := Real.log_le_log (pow_pos hx0 _) hp
  rw [Real.log_pow] at hlog
  have hnode : Real.log (W.node i.succ)≤Real.log ((s:ℝ)+n) := by
    apply Real.log_le_log (by exact_mod_cast hs.trans_le (W.node_lower i.succ))
    exact_mod_cast W.node_upper i.succ
  have hheight := (nearby_log_height_domain hn hs hL).2.2.2
  have hw : (n:ℝ)≤2*(W.width i:ℝ) := by exact_mod_cast W.width_lower i
  have hscaled := mul_le_mul_of_nonneg_right hw hxlog
  have hroot : Real.log (W.root i)≤4*Real.log s/(n:ℝ) := by
    apply (le_div_iff₀ hn0).mpr
    nlinarith only [hscaled,hlog,hnode,hheight]
  calc
    _ ≤ 4*Real.log s/(n:ℝ) := hroot
    _ = 4*(Real.log s/(n:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

def WeightedNearbyPowerData.logHeightCap {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : W.LogIndex→ℝ
  | .inl _ => 2*Real.log s
  | .inr (.inl _) => 4*max 1 (Real.log s/(n:ℝ))
  | .inr (.inr (.inl _)) => H
  | .inr (.inr (.inr _)) => 2*Real.log n

theorem WeightedNearbyPowerData.logBase_le_heightCap {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (a:W.LogIndex) :
    Real.log (W.logBase a)≤W.logHeightCap a := by
  obtain ⟨hu,-,-,hnode⟩ := nearby_log_height_domain hn hs hL
  rcases a with u | i | i | ⟨i,p⟩
  · exact (Real.log_le_log (by exact_mod_cast hs.trans_le (W.node_lower 0))
      (by exact_mod_cast W.node_upper 0)).trans hnode
  · exact W.root_log_height hn hs hL i
  · exact W.cofactor_height i
  · have hp0 : (0:ℝ)<(p:ℕ) := by exact_mod_cast (W.primes_prime i p p.property).pos
    have hpn : ((p:ℕ):ℝ)≤n := by exact_mod_cast W.primes_small i p p.property
    have hh := Real.log_le_log hp0 hpn
    change Real.log (p:ℕ)≤2*Real.log n
    linarith

theorem WeightedNearbyPowerData.logHeightCap_ge_two {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (hH : 2≤H) (a:W.LogIndex) :
    2≤W.logHeightCap a := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  rcases a with u | i | i | ⟨i,p⟩
  · change 2≤2*Real.log s
    linarith
  · change 2≤4*max 1 (Real.log s/(n:ℝ))
    have h := le_max_left (1:ℝ) (Real.log s/(n:ℝ))
    linarith
  · exact hH
  · change 2≤2*Real.log n
    linarith

theorem WeightedNearbyPowerData.logHeightCap_le_two_log {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (hH : H≤Real.log s) (a:W.LogIndex) :
    W.logHeightCap a≤2*Real.log s := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  rcases a with u | i | i | ⟨i,p⟩
  · exact le_rfl
  · change 4*max 1 (Real.log s/(n:ℝ))≤2*Real.log s
    by_cases hh : Real.log s/(n:ℝ)≤1
    · rw [max_eq_left hh]
      linarith
    · rw [max_eq_right (le_of_not_ge hh),←mul_div_assoc]
      apply (div_le_iff₀ hn0).mpr
      nlinarith only [hn2,hLs]
  · change H≤2*Real.log s
    linarith
  · change 2*Real.log n≤2*Real.log s
    linarith

theorem WeightedNearbyPowerData.logBase_factorization_le {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (hH : H≤Real.log s)
    (a:W.LogIndex) (p:ℕ) :
    ((W.logBase a).factorization p:ℝ)≤4*Real.log s := by
  have hv := nat_factorization_log_two_le (W.logBase_pos hs a) p
  have hh := (W.logBase_le_heightCap hn hs hL a).trans
    (W.logHeightCap_le_two_log hn hs hL hH a)
  have hv0 : (0:ℝ)≤(W.logBase a).factorization p := Nat.cast_nonneg _
  nlinarith [Real.log_two_gt_d9]

/-- The weighted product of all original height caps. The two prime
slots per node are padded by the same upper bound. -/
theorem WeightedNearbyPowerData.logHeightCap_product_le {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (hH : 2≤H) :
    (∏a:W.LogIndex,W.logHeightCap a)≤
      2*Real.log s*(16*H*max 1 (Real.log s/(n:ℝ))*(Real.log n)^2)^8 := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hprime : (∏i:Fin 8,∏_p:W.primes i,2*Real.log n)≤((2*Real.log n)^2)^8 := by
    calc
      _ = ∏i:Fin 8,(2*Real.log n)^(W.primes i).card := by simp
      _ ≤ ∏_i:Fin 8,(2*Real.log n)^2 := Finset.prod_le_prod
        (fun i _=>by positivity)
        (fun i _=>pow_le_pow_right₀ (by linarith) (W.prime_count i))
      _ = _ := by simp
  have heq : (∏a:W.LogIndex,W.logHeightCap a)=
      2*Real.log s*((4*max 1 (Real.log s/(n:ℝ)))^8*(H^8*
        ∏i:Fin 8,∏_p:W.primes i,2*Real.log n)) := by
    simp [WeightedNearbyPowerData.logHeightCap,Finset.prod_pow_eq_pow_sum]
  rw [heq]
  calc
    _ ≤ 2*Real.log s*((4*max 1 (Real.log s/(n:ℝ)))^8*
        (H^8*((2*Real.log n)^2)^8)) := by
      gcongr
    _ = _ := by ring

/-- Selecting an independent subfamily preserves the weighted product
upper bound because every omitted height cap is at least one. -/
theorem WeightedNearbyPowerData.selected_logHeightCap_product_le
    {n s r : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3≤n) (hs : 0<s) (hL : 2*Real.log n≤Real.log s) (hH : 2≤H)
    (a : Fin r→W.LogIndex) (ha : Function.Injective a) :
    (∏j,W.logHeightCap (a j))≤
      2*Real.log s*(16*H*max 1 (Real.log s/(n:ℝ))*(Real.log n)^2)^8 := by
  have hall (i:W.LogIndex) : 1≤W.logHeightCap i :=
    (by norm_num : (1:ℝ)≤2).trans (W.logHeightCap_ge_two hn hs hL hH i)
  have hprod : (∏j,W.logHeightCap (a j))≤∏i:W.LogIndex,W.logHeightCap i := by
    calc
      _ = ∏i∈univ.image a,W.logHeightCap i :=
        (Finset.prod_image (fun i _ j _ hij=>ha hij)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        (fun i _=>(by norm_num : (0:ℝ)≤1).trans (hall i)) (fun i _ _=>hall i)
  exact hprod.trans (W.logHeightCap_product_le hn hs hL hH)

end Laguerre
