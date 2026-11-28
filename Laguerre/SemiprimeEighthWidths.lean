import Laguerre.SemiprimeWidthCounting

/-!
# A fixed semiprime window above the eighth root

The primes between the eighth and fourth roots have a fixed positive
reciprocal mass. Their paired products therefore give a positive fixed
multiple of `n/log n` proper composite widths avoiding all exponents
below the eighth root. These widths can be added disjointly to prime
widths in the final smooth-part deletion argument.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

theorem eventually_semiprime_eighth_reciprocal :
    ∀ᶠ n : ℕ in atTop,
      (1/2 : ℝ) < ∑ p ∈ semiprimeWidthPrimes n (1/8), (1 : ℝ)/p := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_theta_error_le_mul (ε := 1/100) (by norm_num))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun n : ℕ => (n : ℝ)^(1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp hcast
  filter_upwards [hcast.eventually_gt_atTop 1,
    hpower.eventually_ge_atTop (max X 2),
    (Real.tendsto_log_atTop.comp hpower).eventually_ge_atTop 100] with n hn hcut hlog
  let x : ℝ := (n : ℝ)^(1/8 : ℝ)
  let y : ℝ := (n : ℝ)^(1/4 : ℝ)
  change max X 2 ≤ x at hcut
  change 100 ≤ Real.log x at hlog
  have hx2 : 2 ≤ x := (le_max_right X 2).trans hcut
  have hx : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
  have htheta : ∀ t ∈ Set.Icc x y, (99/100 : ℝ)*t ≤ Chebyshev.theta t := by
    intro t ht
    have herr := (abs_le.mp (hX t (((le_max_left X 2).trans hcut).trans ht.1))).1
    linarith
  have hleft : Chebyshev.theta x ≤ 2*x := by
    have herr := (abs_le.mp (hX x ((le_max_left X 2).trans hcut))).2
    linarith
  have hsum := prime_reciprocal_interval_lower hx hxy htheta hleft
  have hlogs : Real.log (Real.log y)-Real.log (Real.log x) = Real.log 2 := by
    have hlogy : Real.log y = (1/4 : ℝ)*Real.log n := Real.log_rpow hn0 _
    have hlogx : Real.log x = (1/8 : ℝ)*Real.log n := Real.log_rpow hn0 _
    rw [hlogy, hlogx, Real.log_mul (by norm_num : (1/4 : ℝ) ≠ 0) hln.ne',
      Real.log_mul (by norm_num : (1/8 : ℝ) ≠ 0) hln.ne']
    have he : Real.log (1/4 : ℝ)-Real.log (1/8 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num : (1/4 : ℝ) ≠ 0) (by norm_num : (1/8 : ℝ) ≠ 0)]
      norm_num
    linarith
  rw [hlogs] at hsum
  have herr : 2/Real.log x ≤ (1/50 : ℝ) :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hstrict : (1/2 : ℝ) < (99/100 : ℝ)*Real.log 2-2/Real.log x := by
    linarith [Real.log_two_gt_d9]
  have hset : (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime = semiprimeWidthPrimes n (1/8) := by
    ext p
    simp only [mem_filter, mem_Ioc, semiprimeWidthPrimes, Nat.mem_primesLE,
      Nat.floor_lt hx0.le]
    tauto
  simpa only [hset] using hstrict.trans_le hsum

/-- The fixed eighth-root window supplies proper composite widths with
a positive density beyond the prime-width count. -/
theorem eventually_semiprime_eighth_widths :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)/(1000*Real.log n) ≤ (semiprimeWidths n (1/8)).card ∧
      (∀ E : ℕ, (E : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) →
        ∀ w ∈ semiprimeWidths n (1/8), ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e) := by
  filter_upwards [eventually_semiprime_eighth_reciprocal,
    eventually_semiprimePartnerPrimes_count, eventually_ge_atTop (2 : ℕ)] with n hbudget hpartner hn
  have hcount (q : ℕ) (hq : q ∈ semiprimeWidthPrimes n (1/8)) :=
    hpartner q (mem_semiprimeWidthPrimes.mp hq).1 (mem_semiprimeWidthPrimes.mp hq).2.2
  have hlarge := fun q hq => (hcount q hq).2
  refine ⟨?_, fun E hE => semiprimeWidths_coprime hE hlarge⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsum := sum_le_sum (fun q hq => (hcount q hq).1)
  have heq : (∑ q ∈ semiprimeWidthPrimes n (1/8), (n : ℝ)/(q : ℝ)/(16*Real.log n)) =
      (n : ℝ)/(16*Real.log n)*(∑ q ∈ semiprimeWidthPrimes n (1/8), (1 : ℝ)/q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    ring
  rw [heq, ← Nat.cast_sum, ← semiprimeWidths_card hlarge] at hsum
  have hb : (16/1000 : ℝ) < ∑ q ∈ semiprimeWidthPrimes n (1/8), (1 : ℝ)/q := by linarith
  have hmul := mul_lt_mul_of_pos_left hb (div_pos hn0 (by positivity : 0 < 16*Real.log n))
  have he : (n : ℝ)/(16*Real.log n)*(16/1000) = (n : ℝ)/(1000*Real.log n) := by ring
  rw [he] at hmul
  exact hmul.le.trans hsum

/-- Every semiprime width is composite, so it is disjoint from any
separate collection of prime widths. -/
theorem not_prime_of_mem_semiprimeWidths {n w : ℕ} {a : ℝ}
    (hw : w ∈ semiprimeWidths n a) : ¬w.Prime := by
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hq2 := (mem_semiprimeWidthPrimes.mp hq).1.two_le
  have hp2 := ((mem_semiprimePartnerPrimes (by omega : 0 < q)).mp hp).1.two_le
  intro hprime
  rcases (Nat.dvd_prime hprime).mp (dvd_mul_right q p) with h | h <;> nlinarith

end Laguerre
