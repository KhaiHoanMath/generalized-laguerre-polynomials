import Laguerre.SemiprimeEighthWidths

/-!
# Semiprime packet widths above the fourth root

The smaller prime factor lies between `n^(1/4)` and `n^(1/3)`.
Its partners lie in `(n/(4q), n/(2q)]`. For sufficiently large `n`,
the partner is larger than `q`, so products from different smaller
primes are distinct. The prime number theorem gives a fixed positive
multiple of `n/log n` such widths, all coprime to every positive
integer at most `n^(1/4)`.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- The smaller prime factors in the fourth-to-third-root interval. -/
def quarterSemiprimeWidthPrimes (n : ℕ) : Finset ℕ :=
  ⌊(n : ℝ)^(1/3 : ℝ)⌋₊.primesLE.filter (fun p : ℕ => (n : ℝ)^(1/4 : ℝ) < p)

theorem mem_quarterSemiprimeWidthPrimes {n p : ℕ} :
    p ∈ quarterSemiprimeWidthPrimes n ↔
      p.Prime ∧ (n : ℝ)^(1/4 : ℝ) < p ∧ (p : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := by
  rw [quarterSemiprimeWidthPrimes, mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  tauto

/-- The earlier finite theta estimate applies uniformly up to the
third root; the paired prime still exceeds the smaller factor. -/
theorem eventually_semiprimePartnerPrimes_count_third :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → (q : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) →
      (n : ℝ)/(q : ℝ)/(16*Real.log n) ≤ (semiprimePartnerPrimes n q).card ∧
      (∀ p ∈ semiprimePartnerPrimes n q, q < p) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_theta_error_le_mul (ε := 1/100) (by norm_num))
  let Y : ℝ := max (max X 0) 100
  have hY : 100 ≤ Y := le_max_right _ _
  have hYX : X ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hcast
  filter_upwards [hpow.eventually_ge_atTop (4*(Y+1)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t : ℝ := (n : ℝ)^(1/3 : ℝ)
  change 4*(Y+1) ≤ t at ht
  have ht100 : 100 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have ht3 : t^3 = (n : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have ht2 : t^2 ≤ t^3 := pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide)
  intro q hq hqt
  change (q : ℝ) ≤ t at hqt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hsize : 100*q ≤ n := by
    have h := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ) ≤ 100)
    have htbig : 100*t ≤ t^2 := by nlinarith
    rw [ht3] at ht2
    exact_mod_cast h.trans (htbig.trans ht2)
  have hquot : Y ≤ (n/(4*q) : ℕ) := by
    have hfloor := Nat.lt_mul_div_succ n (by have := hq.pos; omega : 0 < 4*q)
    have hfloorR : (n : ℝ) < 4*(q : ℝ)*((n/(4*q) : ℕ)+1) := by exact_mod_cast hfloor
    have hbound : 4*(q : ℝ)*(Y+1) ≤ (n : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right hqt (by linarith : 0 ≤ 4*(Y+1))
      have h₂ : 4*t*(Y+1) ≤ t^2 := by nlinarith
      nlinarith only [h₁, h₂, ht2, ht3]
    nlinarith
  have hquot2 : Y ≤ (n/(2*q) : ℕ) := by
    have hdiv : n/(4*q) ≤ n/(2*q) := by apply Nat.div_le_div_left <;> have := hq.pos <;> omega
    exact hquot.trans (by exact_mod_cast hdiv)
  have hsmall := hX (n/(4*q) : ℕ) (hYX.trans hquot)
  have hlarge := hX (n/(2*q) : ℕ) (hYX.trans hquot2)
  refine ⟨semiprimePartnerPrimes_card_lower (by omega) hq.pos hsize ?_ ?_, ?_⟩
  · simpa only [mul_one_div, one_div_mul_eq_div] using hsmall
  · simpa only [mul_one_div, one_div_mul_eq_div] using hlarge
  · intro p hp
    have h := mem_semiprimePartnerPrimes hq.pos |>.mp hp
    have hq2 : 4*(q : ℝ)^2 < (n : ℝ) := by
      have hsq := pow_le_pow_left₀ hqR.le hqt 2
      have htstrong : 4*t^2 < t^3 := by
        have hp : 0 < t^2*(t-4) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
        nlinarith
      nlinarith only [hsq, htstrong, ht3]
    have hq2N : 4*q^2 < n := by exact_mod_cast hq2
    by_contra! hqp
    have hprod : 4*q*p ≤ 4*q^2 := by nlinarith
    omega

/-- The harmonic mass of the fourth-to-third-root prime interval
is bounded below by an absolute positive constant. -/
theorem eventually_semiprime_quarter_reciprocal :
    ∀ᶠ n : ℕ in atTop,
      (1/8 : ℝ) < ∑ p ∈ quarterSemiprimeWidthPrimes n, (1 : ℝ)/p := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_theta_error_le_mul (ε := 1/100) (by norm_num))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun n : ℕ => (n : ℝ)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hcast
  filter_upwards [hcast.eventually_gt_atTop 1,
    hpower.eventually_ge_atTop (max X 2),
    (Real.tendsto_log_atTop.comp hpower).eventually_ge_atTop 100] with n hn hcut hlog
  let x : ℝ := (n : ℝ)^(1/4 : ℝ)
  let y : ℝ := (n : ℝ)^(1/3 : ℝ)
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
  have hlogs : Real.log (Real.log y)-Real.log (Real.log x) = Real.log (4/3 : ℝ) := by
    have hlogy : Real.log y = (1/3 : ℝ)*Real.log n := Real.log_rpow hn0 _
    have hlogx : Real.log x = (1/4 : ℝ)*Real.log n := Real.log_rpow hn0 _
    rw [hlogy, hlogx, Real.log_mul (by norm_num : (1/3 : ℝ) ≠ 0) hln.ne',
      Real.log_mul (by norm_num : (1/4 : ℝ) ≠ 0) hln.ne']
    have he : Real.log (1/3 : ℝ)-Real.log (1/4 : ℝ) = Real.log (4/3 : ℝ) := by
      rw [← Real.log_div (by norm_num : (1/3 : ℝ) ≠ 0) (by norm_num : (1/4 : ℝ) ≠ 0)]
      norm_num
    linarith
  rw [hlogs] at hsum
  have herr : 2/Real.log x ≤ (1/50 : ℝ) :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlog43 : (1/4 : ℝ) ≤ Real.log (4/3 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4/3)
    norm_num at h
    exact h
  have hstrict : (1/8 : ℝ) < (99/100 : ℝ)*Real.log (4/3 : ℝ)-2/Real.log x := by
    linarith
  have hset : (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime = quarterSemiprimeWidthPrimes n := by
    ext p
    simp only [mem_filter, mem_Ioc, quarterSemiprimeWidthPrimes, Nat.mem_primesLE,
      Nat.floor_lt hx0.le]
    tauto
  simpa only [hset] using hstrict.trans_le hsum

/-- Semiprime widths with both prime factors above the fourth root. -/
def quarterSemiprimeWidths (n : ℕ) : Finset ℕ :=
  (quarterSemiprimeWidthPrimes n).biUnion (fun q =>
    (semiprimePartnerPrimes n q).image (q*·))

theorem quarterSemiprimeWidths_card {n : ℕ}
    (hpartner : ∀ q ∈ quarterSemiprimeWidthPrimes n,
      ∀ p ∈ semiprimePartnerPrimes n q, q < p) :
    (quarterSemiprimeWidths n).card =
      ∑ q ∈ quarterSemiprimeWidthPrimes n, (semiprimePartnerPrimes n q).card := by
  have hdis : (quarterSemiprimeWidthPrimes n : Set ℕ).PairwiseDisjoint
      (fun q => (semiprimePartnerPrimes n q).image (q*·)) := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro w hwq hwr
    obtain ⟨p, hp, hpw⟩ := mem_image.mp hwq
    obtain ⟨t, ht, htw⟩ := mem_image.mp hwr
    have hqp := (mem_quarterSemiprimeWidthPrimes.mp hq).1
    have hrp := (mem_quarterSemiprimeWidthPrimes.mp hr).1
    have hpp := (mem_semiprimePartnerPrimes hqp.pos).mp hp |>.1
    have htp := (mem_semiprimePartnerPrimes hrp.pos).mp ht |>.1
    have he : q*p = r*t := hpw.trans htw.symm
    have hqt : q = t := (Nat.prime_dvd_prime_iff_eq hqp htp).mp
      ((hqp.dvd_mul.mp (he ▸ dvd_mul_right q p)).resolve_left
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp h)))
    have hrq : r ≠ q := Ne.symm hne
    have hrp' : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp
      ((hrp.dvd_mul.mp (he.symm ▸ dvd_mul_right r t)).resolve_left
        (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hrp hqp).mp h)))
    have h₁ := hpartner q hq p hp
    have h₂ := hpartner r hr t ht
    omega
  rw [quarterSemiprimeWidths, card_biUnion hdis]
  apply sum_congr rfl
  intro q hq
  exact card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel
    (mem_quarterSemiprimeWidthPrimes.mp hq).1.pos h)

theorem quarterSemiprimeWidths_coprime {n E : ℕ}
    (hE : (E : ℝ) ≤ (n : ℝ)^(1/4 : ℝ))
    (hpartner : ∀ q ∈ quarterSemiprimeWidthPrimes n,
      ∀ p ∈ semiprimePartnerPrimes n q, q < p) :
    ∀ w ∈ quarterSemiprimeWidths n, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e := by
  intro w hw e he heE
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hqspec := mem_quarterSemiprimeWidthPrimes.mp hq
  have hpspec := (mem_semiprimePartnerPrimes hqspec.1.pos).mp hp
  have hqE : E < q := by exact_mod_cast hE.trans_lt hqspec.2.1
  have hqp := hpartner q hq p hp
  apply Nat.coprime_mul_iff_left.mpr
  exact ⟨hqspec.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he (by omega)),
    hpspec.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he (by omega))⟩

theorem quarterSemiprimeWidths_proper {n : ℕ} :
    ∀ w ∈ quarterSemiprimeWidths n, 2 ≤ w ∧ w < n := by
  intro w hw
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hqp := (mem_quarterSemiprimeWidthPrimes.mp hq).1
  have hpspec := (mem_semiprimePartnerPrimes hqp.pos).mp hp
  have hp2 := hpspec.1.two_le
  have hq2 := hqp.two_le
  constructor <;> nlinarith [hpspec.2.2]

theorem not_prime_of_mem_quarterSemiprimeWidths {n w : ℕ}
    (hw : w ∈ quarterSemiprimeWidths n) : ¬w.Prime := by
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hq2 := (mem_quarterSemiprimeWidthPrimes.mp hq).1.two_le
  have hp2 := ((mem_semiprimePartnerPrimes (by omega : 0 < q)).mp hp).1.two_le
  intro hprime
  rcases (Nat.dvd_prime hprime).mp (dvd_mul_right q p) with h | h <;> nlinarith

/-- The fourth-root family has a positive absolute density and avoids
every positive exponent at most `n^(1/4)`. -/
theorem eventually_semiprime_quarter_widths :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)/(1000*Real.log n) ≤ (quarterSemiprimeWidths n).card ∧
      (∀ E : ℕ, (E : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) →
        ∀ w ∈ quarterSemiprimeWidths n, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e) := by
  filter_upwards [eventually_semiprime_quarter_reciprocal,
    eventually_semiprimePartnerPrimes_count_third, eventually_ge_atTop (2 : ℕ)]
    with n hbudget hpartner hn
  have hcount (q : ℕ) (hq : q ∈ quarterSemiprimeWidthPrimes n) :=
    hpartner q (mem_quarterSemiprimeWidthPrimes.mp hq).1
      (mem_quarterSemiprimeWidthPrimes.mp hq).2.2
  have hlarge := fun q hq => (hcount q hq).2
  refine ⟨?_, fun E hE => quarterSemiprimeWidths_coprime hE hlarge⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsum := sum_le_sum (fun q hq => (hcount q hq).1)
  have heq : (∑ q ∈ quarterSemiprimeWidthPrimes n, (n : ℝ)/(q : ℝ)/(16*Real.log n)) =
      (n : ℝ)/(16*Real.log n)*(∑ q ∈ quarterSemiprimeWidthPrimes n, (1 : ℝ)/q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    ring
  rw [heq, ← Nat.cast_sum, ← quarterSemiprimeWidths_card hlarge] at hsum
  have hb : (16/1000 : ℝ) < ∑ q ∈ quarterSemiprimeWidthPrimes n, (1 : ℝ)/q := by linarith
  have hmul := mul_lt_mul_of_pos_left hb (div_pos hn0 (by positivity : 0 < 16*Real.log n))
  have he : (n : ℝ)/(16*Real.log n)*(16/1000) = (n : ℝ)/(1000*Real.log n) := by ring
  rw [he] at hmul
  exact hmul.le.trans hsum

end Laguerre
