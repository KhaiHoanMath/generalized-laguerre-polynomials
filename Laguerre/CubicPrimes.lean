import Laguerre.PrimeIntervals
import Laguerre.PrimeSquare

/-!
# A square-free prime window in the cubic parameter range

For every sufficiently large degree and every `s ≤ n^3/(10 log n)`, a
prime between `9n/10` and `n-2` has no square multiple in the parameter
interval. Quantitative prime counting and an injective count of square
multipliers prove this assertion uniformly in the parameter.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics

private theorem quarter_square_interval_real_bound {n m s d : ℝ}
    (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hsum : m+d=n) (hquarter : 4*d ≤ n) :
    (s+n)/m^2-s/n^2+2 ≤ 4*s*d/n^3+6 := by
  have hn0 : 0 < n := by linarith
  have hnm : n ≤ (4/3:ℝ)*m := by linarith
  have hp := pow_le_pow_left₀ hn0.le hnm 2
  have hsq : n^2 ≤ 2*m^2 := by nlinarith [sq_nonneg m]
  have hdiff : n^2-m^2 ≤ 2*n*d := by nlinarith [sq_nonneg d]
  have hkey : (n^2-m^2)*n ≤ 4*d*m^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hdiff hn0.le
    have h₂ := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)
    nlinarith
  have hratio : (n^2-m^2)/(m^2*n^2) ≤ 4*d/n^3 := by
    apply (div_le_div_iff₀ (by positivity : 0 < m^2*n^2) (by positivity : 0 < n^3)).mpr
    convert mul_le_mul_of_nonneg_right hkey (sq_nonneg n) using 1 <;> ring
  have hmain : s*((n^2-m^2)/(m^2*n^2)) ≤ 4*s*d/n^3 := by
    calc
      _ ≤ s*(4*d/n^3) := mul_le_mul_of_nonneg_left hratio hs
      _ = _ := by ring
  have htail : n/m^2 ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    nlinarith
  have heq : (s+n)/m^2-s/n^2+2 = s*((n^2-m^2)/(m^2*n^2))+n/m^2+2 := by
    field_simp
    ring
  rw [heq]
  linarith

/-- A sharper version of the square-multiplier count on a window of
length at most one quarter of the degree. -/
theorem square_multiplier_count_real (S : Finset ℕ) {n s d : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hd0 : 0 < d) (hd : 4*d ≤ n)
    (hwindow : ∀ p ∈ S, n-d < p ∧ p ≤ n)
    (hcover : ∀ p ∈ S, ∃ k, s ≤ k*p^2 ∧ k*p^2 < s+n) :
    (S.card:ℝ) ≤ 4*(s:ℝ)*d/(n:ℝ)^3+6 := by
  let m := n-d
  let a := (s+n-1)/(n-d+1)^2
  let b := (s-1)/n^2
  have hm : 0 < m := by dsimp [m]; omega
  have ha : 0 < (n-d+1)^2 := by positivity
  have han : n-d+1 ≤ n := by omega
  have hba : b ≤ a := Nat.div_le_div (by omega) (Nat.pow_le_pow_left han 2) ha.ne'
  have hcount := square_multiplier_count S hn hs (by omega : d ≤ n/2) hwindow hcover
  change S.card ≤ a+1-(b+1) at hcount
  rw [Nat.add_sub_add_right] at hcount
  have hcount' : (S.card:ℝ) ≤ (a:ℝ)-(b:ℝ) := by
    exact_mod_cast (Nat.cast_le.mpr hcount : (S.card:ℝ) ≤ ((a-b:ℕ):ℝ))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hA : (a:ℝ) ≤ ((s:ℝ)+n)/(m:ℝ)^2 := by
    have hh : (a:ℝ) ≤ ((s+n-1:ℕ):ℝ)/((n-d+1:ℕ):ℝ)^2 := by
      simpa only [a, Nat.cast_pow] using (Nat.cast_div_le (m := s+n-1) (n := (n-d+1)^2) :
        (((s+n-1)/(n-d+1)^2:ℕ):ℝ) ≤ ((s+n-1:ℕ):ℝ)/(((n-d+1)^2:ℕ):ℝ))
    apply hh.trans
    apply div_le_div₀ (by positivity) (by exact_mod_cast (show s+n-1 ≤ s+n by omega))
      (by positivity : (0:ℝ) < (m:ℝ)^2)
    exact_mod_cast (Nat.pow_le_pow_left (by dsimp [m]; omega : m ≤ n-d+1) 2)
  have hB : (s:ℝ)/(n:ℝ)^2-2 ≤ (b:ℝ) := by
    have hh : s-1 < n^2*(b+1) := Nat.lt_mul_div_succ (s-1) (pow_pos hn 2)
    have hh' : (s:ℝ)-1 < (n:ℝ)^2*((b:ℝ)+1) := by
      have hcast := (Nat.cast_lt.mpr hh : ((s-1:ℕ):ℝ) < ((n^2*(b+1):ℕ):ℝ))
      rw [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      push_cast at hcast
      exact hcast
    have hpow : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have hbnd : (s:ℝ) ≤ ((b:ℝ)+2)*(n:ℝ)^2 := by nlinarith
    have hdiv := (div_le_iff₀ (sq_pos_of_pos hn0)).mpr hbnd
    linarith
  have hsum : (m:ℝ)+(d:ℝ) = n := by
    exact_mod_cast (Nat.sub_add_cancel (show d ≤ n by omega))
  have hquarter : 4*(d:ℝ) ≤ n := by exact_mod_cast hd
  have hreal := quarter_square_interval_real_bound hn1 hm0
    (Nat.cast_nonneg s) (Nat.cast_nonneg d) hsum hquarter
  linarith

private theorem remove_three_upper_endpoints (T : Finset ℕ) {n : ℕ}
    (hn : 2 ≤ n) (hT : ∀ p ∈ T, p ≤ n) :
    T.card ≤ (T.filter (fun p => p+3 ≤ n)).card+3 := by
  have hsub : T.filter (fun p => ¬p+3 ≤ n) ⊆ Icc (n-2) n := by
    intro p hp
    obtain ⟨hp,hpn⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨by omega, hT p hp⟩
  have hc := card_le_card hsub
  have hsize : (Icc (n-2) n).card = 3 := by simp only [Nat.card_Icc]; omega
  rw [hsize] at hc
  have he := card_filter_add_card_filter_not (s := T) (p := fun p => p+3 ≤ n)
  omega

/-- In the cubic parameter range, an actual prime near the degree has no
square multiple anywhere in the parameter interval. -/
theorem eventually_exists_cubic_prime_no_square :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      ∃ p : ℕ, p.Prime ∧ 9*n < 10*p ∧ p+3 ≤ n ∧
        ∀ j : ℕ, j < n → ¬p^2 ∣ s+j := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := hcast.eventually (Real.isLittleO_log_id_atTop.bound
    (by norm_num : (0:ℝ) < 1/1000))
  filter_upwards [eventually_prime_interval_lower 1 (by norm_num),
    eventually_ge_atTop 100, (Real.tendsto_log_atTop.comp hcast).eventually_gt_atTop 40,
    hslow] with n hprime hn hlog hslow
  change 40 < Real.log (n:ℝ) at hlog
  change ‖Real.log (n:ℝ)‖ ≤ 1/1000*‖(n:ℝ)‖ at hslow
  intro s hs hsmall
  let d := n/10
  let T := n.primesLE \ (n-d).primesLE
  let S := T.filter (fun p => p+3 ≤ n)
  have hd0 : 0 < d := by dsimp [d]; omega
  have hd10 : 10*d ≤ n := by dsimp [d]; omega
  have hd20 : n ≤ 20*d := by dsimp [d]; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := by linarith
  have hslow' : 1000*Real.log (n:ℝ) ≤ n := by
    rw [Real.norm_of_nonneg hln.le, Real.norm_of_nonneg hn0.le] at hslow
    change Real.log (n:ℝ) ≤ 1/1000*(n:ℝ) at hslow
    linarith
  have hd20' : (n:ℝ) ≤ 20*(d:ℝ) := by exact_mod_cast hd20
  have hdl : (n:ℝ)/(1*Real.log n) < d := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
    nlinarith
  have hcount := hprime d (by omega) hdl
  have hTmem (p : ℕ) (hp : p ∈ T) : p.Prime ∧ n-d < p ∧ p ≤ n := by
    obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hpr, by
      by_contra! h
      exact hnot (Nat.mem_primesLE.mpr ⟨h,hpr⟩),hpn⟩
  have hTcard : T.card = n.primeCounting-(n-d).primeCounting := by
    dsimp [T]
    rw [card_sdiff_of_subset (by
      intro p hp
      obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega,hpr⟩),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hremove : (T.card:ℝ) ≤ (S.card:ℝ)+3 := by
    exact_mod_cast remove_three_upper_endpoints T (by omega) (fun p hp => (hTmem p hp).2.2)
  rw [← hTcard] at hcount
  by_contra! hnone
  have hcover (p : ℕ) (hp : p ∈ S) : ∃ k, s ≤ k*p^2 ∧ k*p^2 < s+n := by
    obtain ⟨hp,hend⟩ := mem_filter.mp hp
    obtain ⟨hpr,hlo,hhi⟩ := hTmem p hp
    have hloc : 9*n < 10*p := by omega
    obtain ⟨j,hj,k,hk⟩ := hnone p hpr hloc hend
    refine ⟨k, ?_, ?_⟩ <;> rw [mul_comm] <;> omega
  have hupper := square_multiplier_count_real S (by omega) hs hd0 (by omega)
    (fun p hp => (hTmem p (mem_filter.mp hp).1).2) hcover
  have hterm : 4*(s:ℝ)*(d:ℝ)/(n:ℝ)^3 ≤ (2/5:ℝ)*(d:ℝ)/Real.log n := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10*Real.log (n:ℝ))).mp hsmall
    apply (div_le_div_iff₀ (pow_pos hn0 3) hln).mpr
    have hmul := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d : (0:ℝ) ≤ _)
    nlinarith
  have hdlbig : 50*Real.log (n:ℝ) ≤ d := by linarith
  have hlarge : (20:ℝ) ≤ (2/5:ℝ)*(d:ℝ)/Real.log n := by
    apply (le_div_iff₀ hln).mpr
    linarith
  have heq : 4*(d:ℝ)/(5*Real.log n) =
      2*((2/5:ℝ)*(d:ℝ)/Real.log n) := by ring
  rw [heq] at hcount
  linarith

/-- The cubic prime has a common absolute degree threshold, independent
of the parameter. -/
theorem exists_cubic_prime_no_square :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      ∃ p : ℕ, p.Prime ∧ 9*n < 10*p ∧ p+3 ≤ n ∧
        ∀ j : ℕ, j < n → ¬p^2 ∣ s+j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_exists_cubic_prime_no_square
  exact ⟨N,fun n s hn => hN n hn s⟩

end Laguerre
