import Laguerre.SemiprimeEighthWidths

/-!
# Prime and semiprime packet widths beyond the deletion loss

Prime widths above the eighth root supply all but a negligible part of
`π(n)`. Adding a disjoint family of semiprime widths therefore leaves a
positive multiple of `n/log n` after the smooth-node deletion step.
Every prime factor of these widths exceeds the eighth root of the degree.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- Proper prime widths above the eighth root of the degree. -/
def largePrimeWidths (n : ℕ) : Finset ℕ :=
  n.primesBelow.filter (fun p : ℕ => (n : ℝ)^(1/8 : ℝ) < p)

theorem mem_largePrimeWidths {n p : ℕ} :
    p ∈ largePrimeWidths n ↔ p.Prime ∧ p < n ∧ (n : ℝ)^(1/8 : ℝ) < p := by
  simp only [largePrimeWidths, mem_filter, Nat.mem_primesBelow]
  tauto

/-- Omitting the endpoint and the small primes costs at most the
eighth root plus two, without any prime-distribution hypothesis. -/
theorem largePrimeWidths_card_lower (n : ℕ) :
    (n.primeCounting : ℝ)-(n : ℝ)^(1/8 : ℝ)-2 ≤ (largePrimeWidths n).card := by
  let x : ℝ := (n : ℝ)^(1/8 : ℝ)
  let R := n.primesBelow.filter (fun p : ℕ => ¬x < p)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hR : R ⊆ range (⌊x⌋₊+1) := by
    intro p hp
    have hp' : (p : ℝ) ≤ x := le_of_not_gt (mem_filter.mp hp).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr hp'))
  have hRcard : R.card ≤ ⌊x⌋₊+1 := (card_le_card hR).trans_eq (card_range _)
  have hsum : (largePrimeWidths n).card+R.card = n.primesBelow.card :=
    card_filter_add_card_filter_not _
  have hπ : n.primeCounting ≤ n.primesBelow.card+1 := by
    rw [Nat.primesBelow_card_eq_primeCounting']
    change Nat.count Nat.Prime (n+1) ≤ Nat.count Nat.Prime n+1
    rw [Nat.count_succ]
    split_ifs <;> omega
  have htotal : n.primeCounting ≤ (largePrimeWidths n).card+⌊x⌋₊+2 := by omega
  have htotalR : (n.primeCounting : ℝ) ≤ (largePrimeWidths n).card+(⌊x⌋₊ : ℝ)+2 := by
    exact_mod_cast htotal
  have hfloor := Nat.floor_le hx
  change (n.primeCounting : ℝ)-x-2 ≤ (largePrimeWidths n).card
  linarith

theorem largePrimeWidths_proper {n : ℕ} :
    ∀ w ∈ largePrimeWidths n, 2 ≤ w ∧ w < n := by
  intro w hw
  have h := mem_largePrimeWidths.mp hw
  exact ⟨h.1.two_le, h.2.1⟩

theorem largePrimeWidths_coprime {n e : ℕ}
    (he : 0 < e) (hecut : (e : ℝ) ≤ (n : ℝ)^(1/8 : ℝ)) :
    ∀ w ∈ largePrimeWidths n, Nat.Coprime w e := by
  intro w hw
  have h := mem_largePrimeWidths.mp hw
  have hew : e < w := by exact_mod_cast hecut.trans_lt h.2.2
  exact h.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he hew)

theorem largePrimeWidths_disjoint_semiprimeWidths (n : ℕ) (a : ℝ) :
    Disjoint (largePrimeWidths n) (semiprimeWidths n a) := by
  apply disjoint_left.mpr
  intro w hp hs
  exact not_prime_of_mem_semiprimeWidths hs (mem_largePrimeWidths.mp hp).1

/-- The family used after smooth-node deletion. -/
def primeSemiprimeWidths (n : ℕ) : Finset ℕ :=
  largePrimeWidths n ∪ semiprimeWidths n (1/8)

theorem primeSemiprimeWidths_proper {n : ℕ} :
    ∀ w ∈ primeSemiprimeWidths n, 2 ≤ w ∧ w < n := by
  intro w hw
  rcases mem_union.mp hw with hw | hw
  · exact largePrimeWidths_proper w hw
  · exact semiprimeWidths_proper w hw

/-- A finite lower bound with the full prime-counting deletion cost
already subtracted. -/
theorem primeSemiprimeWidths_card_lower (n : ℕ) :
    (semiprimeWidths n (1/8)).card-(n : ℝ)^(1/8 : ℝ)-2 ≤
      (primeSemiprimeWidths n).card-(n.primeCounting : ℝ) := by
  have hcard := card_union_of_disjoint (largePrimeWidths_disjoint_semiprimeWidths n (1/8))
  have hcardR : ((primeSemiprimeWidths n).card : ℝ) =
      (largePrimeWidths n).card+(semiprimeWidths n (1/8)).card := by
    exact_mod_cast hcard
  linarith [largePrimeWidths_card_lower n]

/-- The small-prime loss is negligible compared with `n/log n`. -/
theorem eventually_eighth_power_add_two_le_density (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(1/8 : ℝ)+2 ≤ c*(n : ℝ)/Real.log n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hslow := hcast.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 7/8)).bound (by positivity : (0 : ℝ) < c/3))
  filter_upwards [hslow, hcast.eventually_gt_atTop 1] with n hslow hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  rw [Real.norm_of_nonneg hln.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hslow
  have hpow1 : 1 ≤ (n : ℝ)^(1/8 : ℝ) := Real.one_le_rpow hn.le (by norm_num)
  have hprod : (n : ℝ)^(1/8 : ℝ)*(n : ℝ)^(7/8 : ℝ) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  apply (le_div_iff₀ hln).mpr
  calc
    ((n : ℝ)^(1/8 : ℝ)+2)*Real.log n ≤
        (3*(n : ℝ)^(1/8 : ℝ))*Real.log n := by nlinarith
    _ ≤ (3*(n : ℝ)^(1/8 : ℝ))*(c/3*(n : ℝ)^(7/8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hslow (by positivity)
    _ = c*(n : ℝ) := by nlinarith [hprod]

/-- After deleting as many widths as there are primes at most `n`,
the family still contains a fixed positive multiple of `n/log n`.
The same family avoids every positive integer at most the eighth root. -/
theorem eventually_prime_semiprime_widths :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)/(2000*Real.log n) ≤
        (primeSemiprimeWidths n).card-(n.primeCounting : ℝ) ∧
      (∀ w ∈ primeSemiprimeWidths n, ∀ e : ℕ, 0 < e →
        (e : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) → Nat.Coprime w e) := by
  filter_upwards [eventually_semiprime_eighth_widths,
    eventually_eighth_power_add_two_le_density (1/2000) (by norm_num)] with n hs he
  refine ⟨?_, ?_⟩
  · have hcard := primeSemiprimeWidths_card_lower n
    have hscale : (1/2000 : ℝ)*(n : ℝ)/Real.log n = (n : ℝ)/(2000*Real.log n) := by ring
    have htwice : (n : ℝ)/(1000*Real.log n) = 2*((n : ℝ)/(2000*Real.log n)) := by ring
    rw [hscale] at he
    rw [htwice] at hs
    linarith [hs.1]
  · intro w hw e he hecut
    rcases mem_union.mp hw with hw | hw
    · exact largePrimeWidths_coprime he hecut w hw
    · exact hs.2 e hecut w hw e he le_rfl

/-- An unconditional width-surplus interface for the arithmetic
assembly. Its constant and degree threshold are independent of the
later parameter and every exponent bound. -/
theorem exists_prime_semiprime_widths_density :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Finset ℕ,
      (∀ w ∈ W, 2 ≤ w ∧ w < n) ∧
      c*(n : ℝ)/Real.log n ≤ (W.card : ℝ)-(n.primeCounting : ℝ) ∧
      (∀ w ∈ W, ∀ e : ℕ, 0 < e → (e : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) → Nat.Coprime w e) := by
  refine ⟨1/2000, by norm_num, ?_⟩
  filter_upwards [eventually_prime_semiprime_widths] with n hn
  refine ⟨primeSemiprimeWidths n, primeSemiprimeWidths_proper, ?_, hn.2⟩
  convert hn.1 using 1
  ring

end Laguerre
