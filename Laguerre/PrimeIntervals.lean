import PrimeNumberTheoremAnd.MediumPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime counts in the shrinking intervals used by the Padé argument

The quantitative prime number theorem is supplied by the pinned, audited
`MediumPNT` dependency. It implies a logarithmic-square error for the actual
Chebyshev function, and hence the required lower count in `(n-d,n]`, uniformly
for `n/(C log n) < d ≤ n/2` and every fixed positive constant `C`.
-/

noncomputable section
namespace Laguerre
open Filter Asymptotics Real Finset

private theorem exp_log_tenth_isLittleO_log_neg_two {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => Real.exp (-c * (Real.log x)^((1:ℝ)/10))) =o[atTop]
      (fun x : ℝ => (Real.log x)^(-2:ℝ)) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-20)).comp_tendsto
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      Real.tendsto_log_atTop)
  apply h.congr' (Filter.Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  dsimp [Function.comp_def]
  rw [← Real.rpow_mul (Real.log_nonneg hx.le)]
  norm_num

private theorem sqrt_isLittleO_div_log_sq :
    Real.sqrt =o[atTop] (fun x : ℝ => x / (Real.log x)^2) := by
  have h : (fun x : ℝ => (Real.log x)^2) =o[atTop] Real.sqrt := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/2))
  have hzero : ∀ᶠ x : ℝ in atTop, (Real.log x)^2 = 0 → Real.sqrt x = 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    intro he
    exact (pow_ne_zero 2 (Real.log_pos hx).ne' he).elim
  have hm := (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO (h.inv_rev hzero)
  simpa only [← div_eq_mul_inv, Real.div_sqrt] using hm

/-- A quantitative consequence of the audited prime number theorem.
This estimate is strong enough for intervals of length `n/(C log n)`. -/
theorem theta_error_isLittleO_div_log_sq :
    (fun x : ℝ => Chebyshev.theta x - x) =o[atTop]
      (fun x : ℝ => x / (Real.log x)^2) := by
  obtain ⟨c,hc,hpnt⟩ := MediumPNT
  have hscale := (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO
    (exp_log_tenth_isLittleO_log_neg_two hc)
  have hscale' : (fun x : ℝ => x * Real.exp (-c*(Real.log x)^((1:ℝ)/10)))
      =o[atTop] (fun x : ℝ => x/(Real.log x)^2) := by
    apply hscale.congr' (Filter.Eventually.of_forall (fun _ => rfl))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    rw [Real.rpow_neg (Real.log_nonneg hx.le), Real.rpow_two, div_eq_mul_inv]
  have hψ := hpnt.trans_isLittleO hscale'
  have hdiff := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO
    sqrt_isLittleO_div_log_sq
  apply (hψ.sub hdiff).congr' ?_ (Filter.Eventually.of_forall (fun _ => rfl))
  filter_upwards [] with x
  simp only [Pi.sub_apply, id_eq]
  ring

/-- Every fixed positive coefficient is eventually valid in the theta error. -/
theorem eventually_theta_error_le_div_log_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x-x| ≤ ε*x/(Real.log x)^2 := by
  filter_upwards [theta_error_isLittleO_div_log_sq.bound hε,
    eventually_gt_atTop (1:ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (by linarith) (sq_nonneg _))] at hx
  simpa only [mul_div_assoc] using hx

/-- The logarithmic prime sum on an interval is at most its cardinality
times the logarithm of the upper endpoint. -/
theorem theta_sub_le_primeCounting_sub_mul_log {m n : ℕ} (hmn : m ≤ n) :
    Chebyshev.theta n-Chebyshev.theta m ≤
      ((n.primeCounting-m.primeCounting:ℕ):ℝ)*Real.log n := by
  have hsub : m.primesLE ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans hmn,hpr⟩
  have hcard : (n.primesLE \ m.primesLE).card = n.primeCounting-m.primeCounting := by
    rw [Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ p ∈ n.primesLE \ m.primesLE, Real.log (n:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hp)
    _ = _ := by simp [hcard]

/-- The elementary interval comparison after the two endpoint errors are known. -/
theorem prime_interval_lower_of_theta_bounds {n d : ℕ} {C : ℝ}
    (hn : 2 ≤ n) (hC : 0 < C) (hu : 2 ≤ Real.log (n:ℝ))
    (hcut : 25*C ≤ Real.log (n:ℝ)) (hd : 2*d ≤ n)
    (hdegree : (n:ℝ)/(C*Real.log n) < d)
    (hθn : |Chebyshev.theta n-(n:ℝ)| ≤ (n:ℝ)/(Real.log n)^2)
    (hθm : |Chebyshev.theta ((n-d:ℕ):ℝ)-((n-d:ℕ):ℝ)| ≤
      ((n-d:ℕ):ℝ)/(Real.log ((n-d:ℕ):ℝ))^2) :
    4*(d:ℝ)/(5*Real.log n) < ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) := by
  let u := Real.log (n:ℝ)
  let m := n-d
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hmn : m ≤ n := Nat.sub_le ..
  have hnm : (n:ℝ) ≤ (m:ℝ)*2 := by
    exact_mod_cast (show n ≤ m*2 by dsimp [m]; omega)
  have hsum : (m:ℝ)+(d:ℝ) = n := by
    exact_mod_cast (Nat.sub_add_cancel (show d ≤ n by omega))
  change 2 ≤ u at hu
  change 25*C ≤ u at hcut
  change (n:ℝ)/(C*u) < d at hdegree
  change |Chebyshev.theta n-(n:ℝ)| ≤ (n:ℝ)/u^2 at hθn
  change |Chebyshev.theta m-(m:ℝ)| ≤ (m:ℝ)/(Real.log m)^2 at hθm
  have hup : 0 < u := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log hnpos hnm
  rw [Real.log_mul hmpos.ne' (by norm_num)] at hl
  have hmlog : u/2 ≤ Real.log m := by dsimp [u]; linarith
  have hmlogpos : 0 < Real.log (m:ℝ) := by linarith
  have hsquares : u^2 ≤ 4*(Real.log (m:ℝ))^2 := by nlinarith
  have hθm' : |Chebyshev.theta m-(m:ℝ)| ≤ 4*(n:ℝ)/u^2 := by
    refine hθm.trans ((div_le_div_iff₀ (sq_pos_of_pos hmlogpos)
      (sq_pos_of_pos hup)).mpr ?_)
    calc
      (m:ℝ)*u^2 ≤ (n:ℝ)*u^2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmn) (sq_nonneg _)
      _ ≤ 4*(n:ℝ)*(Real.log (m:ℝ))^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsquares hnpos.le]
  have hnlt : (n:ℝ) < (d:ℝ)*(C*u) :=
    (div_lt_iff₀ (mul_pos hC hup)).mp hdegree
  have hnu : 25*(n:ℝ) < (d:ℝ)*u^2 := by
    have hmul := mul_le_mul_of_nonneg_left hcut
      (show 0 ≤ (d:ℝ)*u by positivity)
    nlinarith
  have hsave : 5*(n:ℝ)/u^2 < (d:ℝ)/5 :=
    (div_lt_div_iff₀ (sq_pos_of_pos hup) (by norm_num)).mpr (by nlinarith)
  have hlow := (abs_le.mp hθn).1
  have hupp := (abs_le.mp hθm').2
  simp only [mul_div_assoc] at hupp hsave
  have htheta : 4*(d:ℝ)/5 < Chebyshev.theta n-Chebyshev.theta m := by
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmn
  have hlt := htheta.trans_le hcount
  apply (div_lt_iff₀ (show 0 < 5*Real.log (n:ℝ) by change 0 < 5*u; positivity)).mpr
  change 4*(d:ℝ) < ((n.primeCounting-m.primeCounting:ℕ):ℝ)*(5*u)
  change 4*(d:ℝ)/5 < ((n.primeCounting-m.primeCounting:ℕ):ℝ)*u at hlt
  nlinarith

/-- For every fixed positive constant, the prime interval needed by the
small-factor argument contains more than `4d/(5 log n)` primes eventually.
There is no external prime-distribution hypothesis in this theorem. -/
theorem eventually_prime_interval_lower (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 2*d ≤ n →
      (n:ℝ)/(C*Real.log n) < d →
      4*(d:ℝ)/(5*Real.log n) < ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) := by
  obtain ⟨X,hX⟩ := (eventually_atTop.1
    (eventually_theta_error_le_div_log_sq 1 (by norm_num)))
  simp only [one_mul] at hX
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually_ge_atTop (2*max X 2),
    hlog.eventually_ge_atTop (max 2 (25*C)), eventually_ge_atTop 2]
    with n hnx hnl hn
  intro d hd hdegree
  have hx : X ≤ (n:ℝ) := by
    have := le_max_left X 2
    have := le_max_right X 2
    linarith
  have hm : X ≤ ((n-d:ℕ):ℝ) := by
    have hnhalf : (n:ℝ) ≤ ((n-d:ℕ):ℝ)*2 := by exact_mod_cast (show n ≤ (n-d)*2 by omega)
    have := le_max_left X 2
    linarith
  exact prime_interval_lower_of_theta_bounds hn hC
    ((le_max_left ..).trans hnl) ((le_max_right ..).trans hnl) hd hdegree
    (hX n hx) (hX ((n-d:ℕ):ℝ) hm)

/-- Natural-number threshold form of `eventually_prime_interval_lower`. -/
theorem exists_prime_interval_lower (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 2*d ≤ n →
      (n:ℝ)/(C*Real.log n) < d →
      4*(d:ℝ)/(5*Real.log n) < ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) :=
  eventually_atTop.1 (eventually_prime_interval_lower C hC)

end Laguerre
