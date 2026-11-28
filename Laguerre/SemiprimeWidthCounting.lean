import Laguerre.SemiprimeWidthPrimes

/-!
# Counting distinct semiprime packet widths

For a prime `q` below the fourth root of `n`, pair it with primes in
`(n/(4q), n/(2q)]`. Their products are proper packet widths. The larger
prime exceeds `q`, so different small primes give disjoint products.
The prime number theorem and the reciprocal-prime budget then give
arbitrarily large fixed multiples of `n/log n` such widths.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

def semiprimePartnerPrimes (n q : ℕ) : Finset ℕ :=
  (n/(2*q)).primesLE \ (n/(4*q)).primesLE

theorem mem_semiprimePartnerPrimes {n q p : ℕ} (hq : 0 < q) :
    p ∈ semiprimePartnerPrimes n q ↔ p.Prime ∧ n < 4*q*p ∧ 2*q*p ≤ n := by
  rw [semiprimePartnerPrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp, hprime⟩, hn⟩
    have hlow : n/(4*q) < p := by
      by_contra! h
      exact hn ⟨h, hprime⟩
    exact ⟨hprime, by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*q)).mp hlow
      nlinarith, by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hp
      nlinarith⟩
  · rintro ⟨hprime, hlo, hhi⟩
    refine ⟨⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr (by nlinarith), hprime⟩, ?_⟩
    rintro ⟨h, _⟩
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 4*q)).mp h
    nlinarith

theorem semiprimePartnerPrimes_card (n q : ℕ) :
    (semiprimePartnerPrimes n q).card =
      (n/(2*q)).primeCounting-(n/(4*q)).primeCounting := by
  rw [semiprimePartnerPrimes, card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  intro p hp
  obtain ⟨hp, hpr⟩ := Nat.mem_primesLE.mp hp
  apply Nat.mem_primesLE.mpr
  refine ⟨hp.trans ?_, hpr⟩
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.div_le_div_left
    · omega
    · omega

/-- A finite theta calculation, uniform in the smaller factor `q`. -/
theorem semiprimePartnerPrimes_card_lower {n q : ℕ}
    (hn : 1 < n) (hq : 0 < q) (hsize : 100*q ≤ n)
    (hsmall : |Chebyshev.theta (n/(4*q) : ℕ)-(n/(4*q) : ℕ)| ≤ (n/(4*q) : ℕ)/100)
    (hlarge : |Chebyshev.theta (n/(2*q) : ℕ)-(n/(2*q) : ℕ)| ≤ (n/(2*q) : ℕ)/100) :
    (n : ℝ)/(q : ℝ)/(16*Real.log n) ≤ (semiprimePartnerPrimes n q).card := by
  let m := n/(4*q)
  let M := n/(2*q)
  let t : ℝ := (n : ℝ)/q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (100 : ℝ) ≤ t := (le_div_iff₀ hqR).mpr (by exact_mod_cast hsize)
  have hM : t/2-1 ≤ M := by
    have h := Nat.lt_mul_div_succ n (by omega : 0 < 2*q)
    have hR : (n : ℝ) < (2*(q : ℝ))*((M : ℝ)+1) := by exact_mod_cast h
    have hh : t < 2*((M : ℝ)+1) := (div_lt_iff₀ hqR).mpr (by nlinarith)
    linarith
  have hm : (m : ℝ) ≤ t/4 := by
    have h := Nat.cast_div_le (m := n) (n := 4*q) (α := ℝ)
    simpa only [m, t, Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (q : ℝ) 4] using h
  have hMt : (M : ℝ) ≤ t/2 := by
    have h := Nat.cast_div_le (m := n) (n := 2*q) (α := ℝ)
    simpa only [M, t, Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (q : ℝ) 2] using h
  have hθm : |Chebyshev.theta m-(m : ℝ)| ≤ (m : ℝ)/100 := hsmall
  have hθM : |Chebyshev.theta M-(M : ℝ)| ≤ (M : ℝ)/100 := hlarge
  have htheta : t/16 ≤ Chebyshev.theta M-Chebyshev.theta m := by
    have hlo := (abs_le.mp hθM).1
    have hhi := (abs_le.mp hθm).2
    linarith
  have hmM : m ≤ M := by
    dsimp [m, M]
    apply Nat.div_le_div_left <;> omega
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmM
  have hM0 : (0 : ℝ) < M := by linarith
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n (2*q)
  have hlog := Real.log_le_log hM0 hMn
  have hcmp := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (M.primeCounting-m.primeCounting) :
      (0 : ℝ) ≤ (M.primeCounting-m.primeCounting : ℕ))
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [semiprimePartnerPrimes_card]
  apply (div_le_iff₀ (show 0 < 16*Real.log (n : ℝ) by positivity)).mpr
  change t ≤ (M.primeCounting-m.primeCounting : ℕ)*(16*Real.log n)
  nlinarith

/-- Eventually the preceding prime-counting estimate holds for every
prime at most the fourth root, and every partner prime is larger. -/
theorem eventually_semiprimePartnerPrimes_count :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → (q : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) →
      (n : ℝ)/(q : ℝ)/(16*Real.log n) ≤ (semiprimePartnerPrimes n q).card ∧
      (∀ p ∈ semiprimePartnerPrimes n q, q < p) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_theta_error_le_mul (ε := 1/100) (by norm_num))
  let Y : ℝ := max (max X 0) 100
  have hY : 100 ≤ Y := le_max_right _ _
  have hYX : X ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hcast
  filter_upwards [hpow.eventually_ge_atTop (4*(Y+1)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t : ℝ := (n : ℝ)^(1/4 : ℝ)
  change 4*(Y+1) ≤ t at ht
  have ht100 : 100 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have ht4 : t^4 = (n : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have ht2 : t^2 ≤ t^4 := pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide)
  intro q hq hqt
  change (q : ℝ) ≤ t at hqt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hsize : 100*q ≤ n := by
    have h := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ) ≤ 100)
    have htbig : 100*t ≤ t^2 := by nlinarith
    rw [ht4] at ht2
    exact_mod_cast h.trans (htbig.trans ht2)
  have hquot : Y ≤ (n/(4*q) : ℕ) := by
    have hfloor := Nat.lt_mul_div_succ n (by have := hq.pos; omega : 0 < 4*q)
    have hfloorR : (n : ℝ) < 4*(q : ℝ)*((n/(4*q) : ℕ)+1) := by exact_mod_cast hfloor
    have hbound : 4*(q : ℝ)*(Y+1) ≤ (n : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right hqt (by linarith : 0 ≤ 4*(Y+1))
      have h₂ : 4*t*(Y+1) ≤ t^2 := by nlinarith
      nlinarith only [h₁, h₂, ht2, ht4]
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
      have htstrong : 4*t^2 < t^4 := by nlinarith [sq_nonneg (t^2-4)]
      nlinarith only [hsq, htstrong, ht4]
    have hq2N : 4*q^2 < n := by exact_mod_cast hq2
    by_contra! hqp
    have hprod : 4*q*p ≤ 4*q^2 := by nlinarith
    omega

/-- Products of the chosen small primes and their larger partners. -/
def semiprimeWidths (n : ℕ) (a : ℝ) : Finset ℕ :=
  (semiprimeWidthPrimes n a).biUnion (fun q =>
    (semiprimePartnerPrimes n q).image (q*·))

theorem semiprimeWidths_card {n : ℕ} {a : ℝ}
    (hpartner : ∀ q ∈ semiprimeWidthPrimes n a,
      ∀ p ∈ semiprimePartnerPrimes n q, q < p) :
    (semiprimeWidths n a).card =
      ∑ q ∈ semiprimeWidthPrimes n a, (semiprimePartnerPrimes n q).card := by
  have hdis : (semiprimeWidthPrimes n a : Set ℕ).PairwiseDisjoint
      (fun q => (semiprimePartnerPrimes n q).image (q*·)) := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro w hwq hwr
    obtain ⟨p, hp, hpw⟩ := mem_image.mp hwq
    obtain ⟨t, ht, htw⟩ := mem_image.mp hwr
    have hqp := (mem_semiprimeWidthPrimes.mp hq).1
    have hrp := (mem_semiprimeWidthPrimes.mp hr).1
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
  rw [semiprimeWidths, card_biUnion hdis]
  apply sum_congr rfl
  intro q hq
  exact card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel
    (mem_semiprimeWidthPrimes.mp hq).1.pos h)

/-- Semiprime widths avoid every positive exponent below their smaller
prime-factor cutoff. -/
theorem semiprimeWidths_coprime {n E : ℕ} {a : ℝ}
    (hE : (E : ℝ) ≤ (n : ℝ)^a)
    (hpartner : ∀ q ∈ semiprimeWidthPrimes n a,
      ∀ p ∈ semiprimePartnerPrimes n q, q < p) :
    ∀ w ∈ semiprimeWidths n a, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e := by
  intro w hw e he heE
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hqspec := mem_semiprimeWidthPrimes.mp hq
  have hpspec := (mem_semiprimePartnerPrimes hqspec.1.pos).mp hp
  have hqE : E < q := by exact_mod_cast hE.trans_lt hqspec.2.1
  have hqp := hpartner q hq p hp
  apply Nat.coprime_mul_iff_left.mpr
  exact ⟨hqspec.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he (by omega)),
    hpspec.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he (by omega))⟩

theorem semiprimeWidths_proper {n : ℕ} {a : ℝ} :
    ∀ w ∈ semiprimeWidths n a, 2 ≤ w ∧ w < n := by
  intro w hw
  obtain ⟨q, hq, hw⟩ := mem_biUnion.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hqp := (mem_semiprimeWidthPrimes.mp hq).1
  have hpspec := (mem_semiprimePartnerPrimes hqp.pos).mp hp
  have hp2 := hpspec.1.two_le
  have hq2 := hqp.two_le
  constructor <;> nlinarith [hpspec.2.2]

/-- An arbitrarily large fixed multiple of `n/log n` can be supplied by
proper widths whose prime factors exceed a fixed positive power of `n`. -/
theorem exists_semiprimeWidths_density (C : ℝ) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧
      ∀ᶠ n : ℕ in atTop,
        C*(n : ℝ)/Real.log n ≤ (semiprimeWidths n a).card ∧
        (∀ E : ℕ, (E : ℝ) ≤ (n : ℝ)^a →
          ∀ w ∈ semiprimeWidths n a, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e) := by
  obtain ⟨a, ha, _, hbudget⟩ := exists_semiprimeWidthPrimes_reciprocal_budget (16*C) (by positivity)
  refine ⟨a, ha, ?_⟩
  filter_upwards [hbudget, eventually_semiprimePartnerPrimes_count,
    eventually_ge_atTop (2 : ℕ)] with n hbudget hpartner hn
  have hcount (q : ℕ) (hq : q ∈ semiprimeWidthPrimes n a) :=
    hpartner q (mem_semiprimeWidthPrimes.mp hq).1 (mem_semiprimeWidthPrimes.mp hq).2.2
  have hlarge := fun q hq => (hcount q hq).2
  refine ⟨?_, fun E hE => semiprimeWidths_coprime hE hlarge⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsum := sum_le_sum (fun q hq => (hcount q hq).1)
  have heq : (∑ q ∈ semiprimeWidthPrimes n a, (n : ℝ)/(q : ℝ)/(16*Real.log n)) =
      (n : ℝ)/(16*Real.log n)*(∑ q ∈ semiprimeWidthPrimes n a, (1 : ℝ)/q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    ring
  rw [heq, ← Nat.cast_sum, ← semiprimeWidths_card hlarge] at hsum
  have hmul := mul_lt_mul_of_pos_left hbudget (div_pos hn0 (by positivity : 0 < 16*Real.log n))
  have he : (n : ℝ)/(16*Real.log n)*(16*C) = C*(n : ℝ)/Real.log n := by ring
  rw [he] at hmul
  exact hmul.le.trans hsum

/-- In particular, for every fixed logarithmic power there are enough
proper widths to avoid every exponent below that power. This conclusion
is unconditional and uniform in the exponent bound `E`. -/
theorem eventually_many_semiprime_coprime_widths (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Finset ℕ,
      (∀ w ∈ W, 2 ≤ w ∧ w < n) ∧
      C*(n : ℝ)/Real.log n ≤ W.card ∧
      (∀ E : ℕ, (E : ℝ) ≤ (Real.log n)^k →
        ∀ w ∈ W, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e) := by
  obtain ⟨a, ha, hcount⟩ := exists_semiprimeWidths_density C hC
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := hcast.eventually
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hcount, hsmall, eventually_ge_atTop (2 : ℕ)] with n hcount hsmall hn
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hln _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a), one_mul] at hsmall
  refine ⟨semiprimeWidths n a, semiprimeWidths_proper, hcount.1, ?_⟩
  exact fun E hE => hcount.2 E (hE.trans hsmall)

end Laguerre
