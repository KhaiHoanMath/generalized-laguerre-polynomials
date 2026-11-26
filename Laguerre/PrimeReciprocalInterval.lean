import Laguerre.PrimeIntervals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal prime mass above a fixed power

Abel summation converts the quantitative theta estimate into the prime
reciprocal lower bound used in the block-width counting argument. The
cutoff exponent is `101/200`, and the eventual mass exceeds `67/100`.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics MeasureTheory

private def reciprocalPrimeKernel (x : ℝ) : ℝ := (x*Real.log x)⁻¹

/-- The nonnegative kernel obtained by negating the derivative of
`1/(x log x)` on the interval `1 < x`. -/
def reciprocalPrimeDerivative (x : ℝ) : ℝ :=
  (Real.log x+1)/(x^2*(Real.log x)^2)

private theorem hasDerivAt_reciprocalPrimeKernel {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalPrimeKernel (-reciprocalPrimeDerivative x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith : 0 < x)
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).inv (mul_ne_zero hx0 hlog)
  apply h.congr_deriv
  simp only [id_eq, Pi.mul_apply]
  dsimp [reciprocalPrimeDerivative]
  field_simp

private theorem reciprocalPrimeDerivative_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn reciprocalPrimeDerivative (Set.Icc a b) := by
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1] : 0 < x)
  have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith [hx.1])).ne'
  have hden : x^2*(Real.log x)^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hlog)
  change ContinuousWithinAt (fun t : ℝ => (Real.log t+1)/(t^2*(Real.log t)^2)) _ x
  fun_prop

/-- Abel summation for the reciprocal primes in a real interval. -/
theorem prime_reciprocal_interval_eq_theta {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p) =
      Chebyshev.theta b/(b*Real.log b)-Chebyshev.theta a/(a*Real.log a)+
        ∫ t in a..b, reciprocalPrimeDerivative t*Chebyshev.theta t := by
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
  have hsum (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, c p) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hleft : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalPrimeKernel p*c p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · simp only [c, if_pos hpr, reciprocalPrimeKernel]
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      have hlp : Real.log (p:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      field_simp
    · simp only [c, if_neg hpr, mul_zero]
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv reciprocalPrimeKernel t = -reciprocalPrimeDerivative t :=
    (hasDerivAt_reciprocalPrimeKernel (by linarith [ht.1])).deriv
  have hcont : ContinuousOn (deriv reciprocalPrimeKernel) (Set.Icc a b) :=
    (reciprocalPrimeDerivative_continuousOn ha).neg.congr (fun t ht => hdiff t ht)
  rw [hleft, sum_mul_eq_sub_sub_integral_mul c (by linarith) hab
    (fun t ht => (hasDerivAt_reciprocalPrimeKernel (by linarith [ht.1])).differentiableAt)
    hcont.integrableOn_Icc, hsum, hsum, ← intervalIntegral.integral_of_le hab]
  have hint : (∫ t in a..b, deriv reciprocalPrimeKernel t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in a..b, reciprocalPrimeDerivative t*Chebyshev.theta t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv reciprocalPrimeKernel t * (∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      -(reciprocalPrimeDerivative t*Chebyshev.theta t)
    rw [hdiff t ht, hsum]
    ring
  rw [hint]
  dsimp [reciprocalPrimeKernel]
  ring

private theorem reciprocalPrime_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => reciprocalPrimeDerivative t*Chebyshev.theta t) volume a b := by
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
  have hh := integrableOn_mul_sum_Icc c (m := 0) (b := b) (by linarith : 0 ≤ a)
    (reciprocalPrimeDerivative_continuousOn (b := b) ha).integrableOn_Icc
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  simpa only [c, ← sum_filter, ← Chebyshev.theta_eq_sum_Icc] using hh

/-- A lower theta estimate throughout the interval, together with a coarse
upper estimate at its left endpoint, controls the reciprocal prime mass. -/
theorem prime_reciprocal_interval_lower {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (htheta : ∀ t ∈ Set.Icc a b, (99/100:ℝ)*t ≤ Chebyshev.theta t)
    (hleft : Chebyshev.theta a ≤ 2*a) :
    (99/100:ℝ)*(Real.log (Real.log b)-Real.log (Real.log a))-2/Real.log a ≤
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p := by
  have hb : 1 < b := ha.trans_le hab
  have hlog (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < Real.log t :=
    Real.log_pos (ha.trans_le ht.1)
  have hbase : IntervalIntegrable (fun t => (99/100:ℝ)*(t⁻¹/Real.log t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1] : 0 < t)
    have hlt : Real.log t ≠ 0 := (hlog t ht).ne'
    fun_prop
  have hint := intervalIntegral.integral_mono_on hab hbase (reciprocalPrime_integrable ha hab)
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt := hlog t ht
      have hD : 0 ≤ reciprocalPrimeDerivative t := by
        dsimp [reciprocalPrimeDerivative]
        positivity
      have hθ := mul_le_mul_of_nonneg_left (htheta t ht) hD
      have hk : (99/100:ℝ)*(t⁻¹/Real.log t) ≤ reciprocalPrimeDerivative t*((99/100:ℝ)*t) := by
        dsimp [reciprocalPrimeDerivative]
        field_simp
        nlinarith
      exact hk.trans hθ)
  rw [intervalIntegral.integral_const_mul, integral_inv_div_log ha hb] at hint
  have hleft' : Chebyshev.theta a/(a*Real.log a) ≤ 2/Real.log a := by
    have ha0 : 0 < a := by linarith
    apply (div_le_div_iff₀ (mul_pos ha0 (Real.log_pos ha)) (Real.log_pos ha)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hleft (Real.log_pos ha).le]
  have hright : 0 ≤ Chebyshev.theta b/(b*Real.log b) :=
    div_nonneg (Chebyshev.theta_nonneg b)
      (mul_nonneg (by linarith : 0 ≤ b) (Real.log_pos hb).le)
  rw [prime_reciprocal_interval_eq_theta ha hab]
  linarith

private theorem eventually_theta_ninety_nine_percent :
    ∀ᶠ x : ℝ in atTop, (99/100:ℝ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 2*x := by
  filter_upwards [eventually_theta_error_le_div_log_sq (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)] with x hx hl hx1
  have hx0 : 0 < x := by linarith
  have hden : 1 ≤ (Real.log x)^2 := by nlinarith
  have herr : |Chebyshev.theta x-x| ≤ x/100 := by
    calc
      _ ≤ (1/100:ℝ)*x/(Real.log x)^2 := hx
      _ ≤ (1/100:ℝ)*x := div_le_self (by positivity) hden
      _ = _ := by ring
  obtain ⟨hlo,hhi⟩ := abs_le.mp herr
  constructor <;> linarith

private theorem log_reciprocal_cutoff_gt : (17/25:ℝ) < Real.log (200/101) := by
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)
  have heq : Real.log (200/101:ℝ) = Real.log 2-Real.log (101/100:ℝ) := by
    rw [← Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (101/100:ℝ) ≠ 0)]
    congr 1
    norm_num
  rw [heq]
  linarith [Real.log_two_gt_d9]

/-- The reciprocal prime mass needed for the width-density argument.
The lower bound is uniform in every later choice of block divisor. -/
theorem eventually_prime_reciprocal_interval_lower :
    ∀ᶠ n : ℕ in atTop,
      (67/100:ℝ) < ∑ p ∈ n.primesLE.filter (fun p : ℕ =>
        (n:ℝ)^(101/200:ℝ) < (p:ℝ)), (1:ℝ)/p := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 eventually_theta_ninety_nine_percent
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun n : ℕ => (n:ℝ)^(101/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 101/200)).comp hcast
  filter_upwards [hcast.eventually_gt_atTop 1, hpower.eventually_ge_atTop (max X 2),
    (Real.tendsto_log_atTop.comp hpower).eventually_ge_atTop 1000] with n hn hcut hlog
  let a : ℝ := (n:ℝ)^(101/200:ℝ)
  change max X 2 ≤ a at hcut
  change 1000 ≤ Real.log a at hlog
  have ha2 : 2 ≤ a := (le_max_right X 2).trans hcut
  have ha : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos hn
  have hab : a ≤ n := by
    calc
      a ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
      _ = _ := Real.rpow_one _
  have htheta : ∀ t ∈ Set.Icc a (n:ℝ), (99/100:ℝ)*t ≤ Chebyshev.theta t := by
    intro t ht
    exact (hX t (((le_max_left X 2).trans hcut).trans ht.1)).1
  have hleft := (hX a ((le_max_left X 2).trans hcut)).2
  have hsum := prime_reciprocal_interval_lower ha hab htheta hleft
  have hlogs : Real.log (Real.log (n:ℝ))-Real.log (Real.log a) = Real.log (200/101:ℝ) := by
    have hloga : Real.log a = (101/200:ℝ)*Real.log n := Real.log_rpow hn0 _
    rw [hloga, Real.log_mul (by norm_num : (101/200:ℝ) ≠ 0) hln.ne']
    rw [show (200/101:ℝ) = (101/200:ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hlogs] at hsum
  have herror : 2/Real.log a ≤ (1/500:ℝ) :=
    (div_le_iff₀ (by linarith : 0 < Real.log a)).mpr (by linarith)
  have hnum : (67/100:ℝ) < (99/100:ℝ)*Real.log (200/101)-2/Real.log a := by
    linarith [log_reciprocal_cutoff_gt]
  have hset : (Ioc ⌊a⌋₊ n).filter Nat.Prime =
      n.primesLE.filter (fun p : ℕ => a < (p:ℝ)) := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE, Nat.floor_lt ha0.le]
    tauto
  have hresult := hnum.trans_le hsum
  simpa only [Nat.floor_natCast, hset] using hresult

/-- A common absolute threshold for the reciprocal-prime lower bound. -/
theorem exists_prime_reciprocal_interval_lower :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (67/100:ℝ) < ∑ p ∈ n.primesLE.filter (fun p : ℕ =>
        (n:ℝ)^(101/200:ℝ) < (p:ℝ)), (1:ℝ)/p :=
  eventually_atTop.1 eventually_prime_reciprocal_interval_lower

end Laguerre
