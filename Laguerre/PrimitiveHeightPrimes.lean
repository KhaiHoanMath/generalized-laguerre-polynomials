import Laguerre.BlockHeightPrimes

/-!
# Width primes with room for the two-packet argument

The interval `(n/3, 49n/100]` retains enough primes for the proved
six-exception-prime allocation budget and leaves at least `n/50` roots
outside a packet of width `2P`. The prime number theorem input is the
same audited theorem used for the many-block height bound.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- Width primes that leave room to join two inertia orbits. -/
def primitiveHeightPrimes (n : ℕ) : Finset ℕ :=
  (49*n/100).primesLE \ (n/3).primesLE

theorem mem_primitiveHeightPrimes {n P : ℕ} :
    P ∈ primitiveHeightPrimes n ↔ P.Prime ∧ n < 3*P ∧ 100*P ≤ 49*n := by
  change (P ∈ (49*n/100).primesLE \ (n/3).primesLE) ↔ _
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hP, hprime⟩, hn⟩
    exact ⟨hprime, by by_contra! h; exact hn ⟨by omega, hprime⟩, by omega⟩
  · rintro ⟨hprime, hlo, hhi⟩
    exact ⟨⟨by omega, hprime⟩, fun h => by omega⟩

theorem primitiveHeightPrimes_card (n : ℕ) :
    (primitiveHeightPrimes n).card =
      (49*n/100).primeCounting - (n/3).primeCounting := by
  rw [primitiveHeightPrimes, card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  intro p hp
  obtain ⟨hp, hpr⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨by omega, hpr⟩

/-- The trimmed interval still contains at least `3n/(20 log n)`
primes eventually. This coefficient exceeds the allocation budget. -/
theorem eventually_primitiveHeightPrimes_card_lower :
    ∀ᶠ n : ℕ in atTop,
      (3 : ℝ)*(n : ℝ)/(20*Real.log n) ≤ (primitiveHeightPrimes n).card := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => 49*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 49*n; omega) tendsto_id
  have hupper := (hcast.comp ((Nat.tendsto_div_const_atTop
    (by decide : (100 : ℕ) ≠ 0)).comp hmul)).eventually
      (eventually_theta_error_le_mul (ε := 1/1000) (by norm_num))
  have hlower := (hcast.comp (Nat.tendsto_div_const_atTop
    (by decide : (3 : ℕ) ≠ 0))).eventually
      (eventually_theta_error_le_mul (ε := 1/1000) (by norm_num))
  filter_upwards [hupper, hlower, eventually_ge_atTop (1000 : ℕ)] with n hupper hlower hn
  let m := n/3
  let M := 49*n/100
  have hmn : m ≤ M := by dsimp [m, M]; omega
  have hu : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hθm : |Chebyshev.theta m - (m : ℝ)| ≤ (m : ℝ)/1000 := by
    simpa only [Function.comp_apply, mul_one_div, one_div_mul_eq_div, m] using hlower
  have hθM : |Chebyshev.theta M - (M : ℝ)| ≤ (M : ℝ)/1000 := by
    simpa only [Function.comp_apply, mul_one_div, one_div_mul_eq_div, M] using hupper
  have hM : (49 : ℝ)*(n : ℝ)/100 - 1 ≤ M := by
    have h := Nat.lt_mul_div_succ (49*n) (by decide : 0 < 100)
    have h' : (49 : ℝ)*(n : ℝ) < 100*((M : ℝ)+1) := by exact_mod_cast h
    linarith
  have hm : (m : ℝ) ≤ (n : ℝ)/3 := by
    simpa only [m, Nat.cast_ofNat] using (Nat.cast_div_le (m := n) (n := 3) (α := ℝ))
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by dsimp [M]; omega)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have htheta : (3 : ℝ)*(n : ℝ)/20 ≤ Chebyshev.theta M - Chebyshev.theta m := by
    have h₁ := (abs_le.mp hθM).1
    have h₂ := (abs_le.mp hθm).2
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmn
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hlog := Real.log_le_log hM0 hMn
  have hcmp := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (M.primeCounting-m.primeCounting) :
      (0 : ℝ) ≤ (M.primeCounting-m.primeCounting : ℕ))
  rw [primitiveHeightPrimes_card]
  apply (div_le_iff₀ (show 0 < 20*Real.log (n : ℝ) by positivity)).mpr
  change (3 : ℝ)*(n : ℝ) ≤ (M.primeCounting-m.primeCounting : ℕ)*(20*Real.log n)
  nlinarith

/-- The trimmed width-prime interval meets the same two simultaneous
bad-group budgets used in the many-block arithmetic construction. -/
theorem eventually_primitiveHeightPrimes_selection_budget :
    ∀ᶠ n : ℕ in atTop,
      (n.primeCounting : ℝ)/7 + (n : ℝ)/(1000*Real.log n) <
        (primitiveHeightPrimes n).card := by
  filter_upwards [eventually_primeCounting_le_one_add (ε := 1/100) (by norm_num),
    eventually_primitiveHeightPrimes_card_lower, eventually_ge_atTop (2 : ℕ)] with n hπ hS hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hπ' : (n.primeCounting : ℝ)/7 ≤ ((1+1/100 : ℝ)*(n : ℝ)/Real.log n)/7 :=
    div_le_div_of_nonneg_right hπ (by norm_num)
  have hstrict : ((1+1/100 : ℝ)*(n : ℝ)/Real.log n)/7 +
      (n : ℝ)/(1000*Real.log n) < 3*(n : ℝ)/(20*Real.log n) := by
    calc
      _ = (1017/7000 : ℝ)*((n : ℝ)/Real.log n) := by ring
      _ < (3/20 : ℝ)*((n : ℝ)/Real.log n) :=
        mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
      _ = _ := by ring
  exact (add_le_add hπ' le_rfl).trans_lt (hstrict.trans_le hS)

end Laguerre
