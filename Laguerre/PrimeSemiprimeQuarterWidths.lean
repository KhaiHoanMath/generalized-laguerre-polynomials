import Laguerre.SemiprimeQuarterWidths

/-!
# Fourth-root coprime widths beyond the deletion loss

Prime widths above the fourth root supply all but a negligible part of
`π(n)`. Adding a disjoint family of semiprime widths therefore leaves a
positive multiple of `n/log n` after the smooth-node deletion step.
Every prime factor of these widths exceeds the fourth root of the degree.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- Proper prime widths above the fourth root of the degree. -/
def quarterLargePrimeWidths (n : ℕ) : Finset ℕ :=
  n.primesBelow.filter (fun p : ℕ => (n : ℝ)^(1/4 : ℝ) < p)

theorem mem_quarterLargePrimeWidths {n p : ℕ} :
    p ∈ quarterLargePrimeWidths n ↔ p.Prime ∧ p < n ∧ (n : ℝ)^(1/4 : ℝ) < p := by
  simp only [quarterLargePrimeWidths, mem_filter, Nat.mem_primesBelow]
  tauto

/-- Omitting the endpoint and the small primes costs at most the
fourth root plus two, without any prime-distribution hypothesis. -/
theorem quarterLargePrimeWidths_card_lower (n : ℕ) :
    (n.primeCounting : ℝ)-(n : ℝ)^(1/4 : ℝ)-2 ≤ (quarterLargePrimeWidths n).card := by
  let x : ℝ := (n : ℝ)^(1/4 : ℝ)
  let R := n.primesBelow.filter (fun p : ℕ => ¬x < p)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hR : R ⊆ range (⌊x⌋₊+1) := by
    intro p hp
    have hp' : (p : ℝ) ≤ x := le_of_not_gt (mem_filter.mp hp).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr hp'))
  have hRcard : R.card ≤ ⌊x⌋₊+1 := (card_le_card hR).trans_eq (card_range _)
  have hsum : (quarterLargePrimeWidths n).card+R.card = n.primesBelow.card :=
    card_filter_add_card_filter_not _
  have hπ : n.primeCounting ≤ n.primesBelow.card+1 := by
    rw [Nat.primesBelow_card_eq_primeCounting']
    change Nat.count Nat.Prime (n+1) ≤ Nat.count Nat.Prime n+1
    rw [Nat.count_succ]
    split_ifs <;> omega
  have htotal : n.primeCounting ≤ (quarterLargePrimeWidths n).card+⌊x⌋₊+2 := by omega
  have htotalR : (n.primeCounting : ℝ) ≤ (quarterLargePrimeWidths n).card+(⌊x⌋₊ : ℝ)+2 := by
    exact_mod_cast htotal
  have hfloor := Nat.floor_le hx
  change (n.primeCounting : ℝ)-x-2 ≤ (quarterLargePrimeWidths n).card
  linarith

theorem quarterLargePrimeWidths_proper {n : ℕ} :
    ∀ w ∈ quarterLargePrimeWidths n, 2 ≤ w ∧ w < n := by
  intro w hw
  have h := mem_quarterLargePrimeWidths.mp hw
  exact ⟨h.1.two_le, h.2.1⟩

theorem quarterLargePrimeWidths_coprime {n e : ℕ}
    (he : 0 < e) (hecut : (e : ℝ) ≤ (n : ℝ)^(1/4 : ℝ)) :
    ∀ w ∈ quarterLargePrimeWidths n, Nat.Coprime w e := by
  intro w hw
  have h := mem_quarterLargePrimeWidths.mp hw
  have hew : e < w := by exact_mod_cast hecut.trans_lt h.2.2
  exact h.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he hew)

theorem quarterLargePrimeWidths_disjoint_quarterSemiprimeWidths (n : ℕ) :
    Disjoint (quarterLargePrimeWidths n) (quarterSemiprimeWidths n) := by
  apply disjoint_left.mpr
  intro w hp hs
  exact not_prime_of_mem_quarterSemiprimeWidths hs (mem_quarterLargePrimeWidths.mp hp).1

/-- The family used after smooth-node deletion. -/
def quarterPrimeSemiprimeWidths (n : ℕ) : Finset ℕ :=
  quarterLargePrimeWidths n ∪ quarterSemiprimeWidths n

theorem quarterPrimeSemiprimeWidths_proper {n : ℕ} :
    ∀ w ∈ quarterPrimeSemiprimeWidths n, 2 ≤ w ∧ w < n := by
  intro w hw
  rcases mem_union.mp hw with hw | hw
  · exact quarterLargePrimeWidths_proper w hw
  · exact quarterSemiprimeWidths_proper w hw

/-- A finite lower bound with the full prime-counting deletion cost
already subtracted. -/
theorem quarterPrimeSemiprimeWidths_card_lower (n : ℕ) :
    (quarterSemiprimeWidths n).card-(n : ℝ)^(1/4 : ℝ)-2 ≤
      (quarterPrimeSemiprimeWidths n).card-(n.primeCounting : ℝ) := by
  have hcard := card_union_of_disjoint (quarterLargePrimeWidths_disjoint_quarterSemiprimeWidths n)
  have hcardR : ((quarterPrimeSemiprimeWidths n).card : ℝ) =
      (quarterLargePrimeWidths n).card+(quarterSemiprimeWidths n).card := by
    exact_mod_cast hcard
  linarith [quarterLargePrimeWidths_card_lower n]

/-- The small-prime loss is negligible compared with `n/log n`. -/
theorem eventually_quarter_power_add_two_le_density (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(1/4 : ℝ)+2 ≤ c*(n : ℝ)/Real.log n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hslow := hcast.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 3/4)).bound (by positivity : (0 : ℝ) < c/3))
  filter_upwards [hslow, hcast.eventually_gt_atTop 1] with n hslow hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  rw [Real.norm_of_nonneg hln.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hslow
  have hpow1 : 1 ≤ (n : ℝ)^(1/4 : ℝ) := Real.one_le_rpow hn.le (by norm_num)
  have hprod : (n : ℝ)^(1/4 : ℝ)*(n : ℝ)^(3/4 : ℝ) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  apply (le_div_iff₀ hln).mpr
  calc
    ((n : ℝ)^(1/4 : ℝ)+2)*Real.log n ≤
        (3*(n : ℝ)^(1/4 : ℝ))*Real.log n := by nlinarith
    _ ≤ (3*(n : ℝ)^(1/4 : ℝ))*(c/3*(n : ℝ)^(3/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hslow (by positivity)
    _ = c*(n : ℝ) := by nlinarith [hprod]

/-- After deleting as many widths as there are primes at most `n`,
the family still contains a fixed positive multiple of `n/log n`.
The same family avoids every positive integer at most the fourth root. -/
theorem eventually_quarter_prime_semiprime_widths :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)/(2000*Real.log n) ≤
        (quarterPrimeSemiprimeWidths n).card-(n.primeCounting : ℝ) ∧
      (∀ w ∈ quarterPrimeSemiprimeWidths n, ∀ e : ℕ, 0 < e →
        (e : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) → Nat.Coprime w e) := by
  filter_upwards [eventually_semiprime_quarter_widths,
    eventually_quarter_power_add_two_le_density (1/2000) (by norm_num)] with n hs he
  refine ⟨?_, ?_⟩
  · have hcard := quarterPrimeSemiprimeWidths_card_lower n
    have hscale : (1/2000 : ℝ)*(n : ℝ)/Real.log n = (n : ℝ)/(2000*Real.log n) := by ring
    have htwice : (n : ℝ)/(1000*Real.log n) = 2*((n : ℝ)/(2000*Real.log n)) := by ring
    rw [hscale] at he
    rw [htwice] at hs
    linarith [hs.1]
  · intro w hw e he hecut
    rcases mem_union.mp hw with hw | hw
    · exact quarterLargePrimeWidths_coprime he hecut w hw
    · exact hs.2 e hecut w hw e he le_rfl

/-- An unconditional width-surplus interface for the arithmetic
assembly. Its constant and degree threshold are independent of the
later parameter and every exponent bound. -/
theorem exists_quarter_prime_semiprime_widths_density :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Finset ℕ,
      (∀ w ∈ W, 2 ≤ w ∧ w < n) ∧
      c*(n : ℝ)/Real.log n ≤ (W.card : ℝ)-(n.primeCounting : ℝ) ∧
      (∀ w ∈ W, ∀ e : ℕ, 0 < e → (e : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) → Nat.Coprime w e) := by
  refine ⟨1/2000, by norm_num, ?_⟩
  filter_upwards [eventually_quarter_prime_semiprime_widths] with n hn
  refine ⟨quarterPrimeSemiprimeWidths n, quarterPrimeSemiprimeWidths_proper, ?_, hn.2⟩
  convert hn.1 using 1
  ring

end Laguerre
