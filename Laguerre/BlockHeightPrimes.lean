import Laguerre.BlockHeightSelection

/-!
# The prime-group count for the many-block height bound

The audited prime number theorem supplies enough primes in `(n/3,n/2]`
to select two nodes carrying at most six assigned small primes. The
prime-counting upper bound has leading coefficient arbitrarily close
to one; the coarser Chebyshev coefficient would not give this selection.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- A convenient relative-error consequence of the quantitative theta
estimate already proved from the audited PNT. -/
theorem eventually_theta_error_le_mul {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| ≤ ε*x := by
  filter_upwards [eventually_theta_error_le_div_log_sq ε hε,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (0:ℝ)] with x hx hl hx0
  apply hx.trans
  apply (div_le_iff₀ (by nlinarith : 0<(Real.log x)^2)).mpr
  nlinarith [mul_nonneg (mul_nonneg hε.le hx0) (show 0≤(Real.log x)^2-1 by nlinarith)]

/-- The required sharp upper coefficient for the prime-counting function.
This follows from theta and the existing elementary Abel-summation error. -/
theorem eventually_primeCounting_le_one_add {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n := by
  have hreal : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊:ℝ) ≤ (1+ε)*x/Real.log x := by
    filter_upwards [eventually_theta_error_le_mul (ε:=ε/2) (by positivity),
      Chebyshev.integral_theta_div_log_sq_isLittleO.bound (show 0<ε/2 by positivity),
      eventually_ge_atTop (2:ℝ)] with x hθ hi hx
    have hx0 : 0<x := by linarith
    have hl : 0<Real.log x := Real.log_pos (by linarith)
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx0.le hl.le)] at hi
    have hInt := (abs_le.mp hi).2
    have hθ' := (abs_le.mp hθ).2
    have hdiv := div_le_div_of_nonneg_right hθ' hl.le
    calc
      _ ≤ (x+ε/2*x)/Real.log x + (ε/2)*(x/Real.log x) := by
        rw [sub_div] at hdiv
        rw [add_div]
        linarith
      _ = _ := by ring
  simpa only [Nat.floor_natCast] using
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually hreal

/-- The width primes in the parameter-height argument. -/
def blockHeightPrimes (n : ℕ) : Finset ℕ :=
  (n/2).primesLE \ (n/3).primesLE

theorem mem_blockHeightPrimes {n P : ℕ} :
    P ∈ blockHeightPrimes n ↔ P.Prime ∧ n<3*P ∧ 2*P≤n := by
  change (P ∈ (n/2).primesLE \ (n/3).primesLE) ↔ _
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hP,hprime⟩,hn⟩
    exact ⟨hprime,by by_contra! h; exact hn ⟨by omega,hprime⟩,by omega⟩
  · rintro ⟨hprime,hlo,hhi⟩
    exact ⟨⟨by omega,hprime⟩,fun h => by omega⟩

theorem blockHeightPrimes_card (n : ℕ) :
    (blockHeightPrimes n).card = (n/2).primeCounting-(n/3).primeCounting := by
  rw [blockHeightPrimes,card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  intro p hp
  obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨by omega,hpr⟩

/-- The interval `(n/3,n/2]` contains at least `3n/(20 log n)` primes
eventually. The statement has a uniform degree cutoff. -/
theorem eventually_blockHeightPrimes_card_lower :
    ∀ᶠ n : ℕ in atTop,
      (3:ℝ)*(n:ℝ)/(20*Real.log n) ≤ (blockHeightPrimes n).card := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htwo := (hcast.comp (Nat.tendsto_div_const_atTop (by decide : (2:ℕ)≠0))).eventually
    (eventually_theta_error_le_mul (ε:=1/1000) (by norm_num))
  have hthree := (hcast.comp (Nat.tendsto_div_const_atTop (by decide : (3:ℕ)≠0))).eventually
    (eventually_theta_error_le_mul (ε:=1/1000) (by norm_num))
  filter_upwards [htwo,hthree,eventually_ge_atTop (1000:ℕ)] with n htwo hthree hn
  let m := n/3
  let M := n/2
  have hmn : m ≤ M := by dsimp [m,M]; omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hθm : |Chebyshev.theta m-(m:ℝ)| ≤ (m:ℝ)/1000 := by
    simpa only [Function.comp_apply, mul_one_div, one_div_mul_eq_div, m] using hthree
  have hθM : |Chebyshev.theta M-(M:ℝ)| ≤ (M:ℝ)/1000 := by
    simpa only [Function.comp_apply, mul_one_div, one_div_mul_eq_div, M] using htwo
  have hM : (n:ℝ)/2-1 ≤ M := by
    have h := Nat.lt_mul_div_succ n (by decide : 0<2)
    have h' : (n:ℝ) < 2*((M:ℝ)+1) := by exact_mod_cast h
    linarith
  have hm : (m:ℝ) ≤ (n:ℝ)/3 := by
    simpa only [m,Nat.cast_ofNat] using (Nat.cast_div_le (m:=n) (n:=3) (α:=ℝ))
  have hMn : (M:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
  have hn1000 : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have htheta : (3:ℝ)*(n:ℝ)/20 ≤ Chebyshev.theta M-Chebyshev.theta m := by
    have h₁ := (abs_le.mp hθM).1
    have h₂ := (abs_le.mp hθm).2
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmn
  have hM0 : (0:ℝ) < M := by exact_mod_cast (show 0<M by dsimp [M]; omega)
  have hlog := Real.log_le_log hM0 hMn
  have hcmp := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (M.primeCounting-m.primeCounting):
      (0:ℝ)≤(M.primeCounting-m.primeCounting:ℕ))
  rw [blockHeightPrimes_card]
  apply (div_le_iff₀ (show 0<20*Real.log (n:ℝ) by positivity)).mpr
  change (3:ℝ)*(n:ℝ) ≤ (M.primeCounting-m.primeCounting:ℕ)*(20*Real.log n)
  nlinarith

/-- The prime groups exceed the sum of the two bad-group budgets in
the six-exception-prime selection. -/
theorem eventually_blockHeightPrimes_selection_budget :
    ∀ᶠ n : ℕ in atTop,
      (n.primeCounting:ℝ)/7+(n:ℝ)/(1000*Real.log n) <
        (blockHeightPrimes n).card := by
  filter_upwards [eventually_primeCounting_le_one_add (ε:=1/100) (by norm_num),
    eventually_blockHeightPrimes_card_lower,eventually_ge_atTop (2:ℕ)] with n hπ hS hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hπ' : (n.primeCounting:ℝ)/7 ≤ ((1+1/100:ℝ)*(n:ℝ)/Real.log n)/7 :=
    div_le_div_of_nonneg_right hπ (by norm_num)
  have hstrict : ((1+1/100:ℝ)*(n:ℝ)/Real.log n)/7+
      (n:ℝ)/(1000*Real.log n) < 3*(n:ℝ)/(20*Real.log n) := by
    calc
      _ = (1017/7000:ℝ)*((n:ℝ)/Real.log n) := by ring
      _ < (3/20:ℝ)*((n:ℝ)/Real.log n) :=
        mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
      _ = _ := by ring
  exact (add_le_add hπ' le_rfl).trans_lt (hstrict.trans_le hS)

end Laguerre
