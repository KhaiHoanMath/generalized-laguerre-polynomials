import Laguerre.PrimitiveHeightPrimes
import Laguerre.PrimeReciprocalInterval

/-!
# Large reciprocal mass between two fixed powers

By placing the lower endpoint at a sufficiently small fixed positive
power of the degree, primes below the fourth root have an arbitrarily
large fixed reciprocal sum. These primes will be the smaller factors
of distinct semiprime packet widths.
-/

noncomputable section
namespace Laguerre
open Finset Filter Real
open scoped Classical

/-- The smaller prime factors used for semiprime widths. -/
def semiprimeWidthPrimes (n : ℕ) (a : ℝ) : Finset ℕ :=
  ⌊(n : ℝ)^(1/4 : ℝ)⌋₊.primesLE.filter (fun p : ℕ => (n : ℝ)^a < p)

theorem mem_semiprimeWidthPrimes {n p : ℕ} {a : ℝ} :
    p ∈ semiprimeWidthPrimes n a ↔
      p.Prime ∧ (n : ℝ)^a < p ∧ (p : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := by
  rw [semiprimeWidthPrimes, mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  tauto

/-- Every prescribed positive reciprocal budget is available between
some fixed power `n^a` and the fourth root of `n`, uniformly in large
degree. The exponent `a` is chosen before the degree cutoff. -/
theorem exists_semiprimeWidthPrimes_reciprocal_budget (B : ℝ) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧
      ∀ᶠ n : ℕ in atTop,
        B < ∑ p ∈ semiprimeWidthPrimes n a, (1 : ℝ)/p := by
  let a : ℝ := (1/4)*Real.exp (-(2*B+10))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha4 : a < 1/4 := by
    have he : Real.exp (-(2*B+10)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [a]
    nlinarith
  refine ⟨a, ha, ha4, ?_⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_theta_error_le_mul (ε := 1/100) (by norm_num))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun n : ℕ => (n : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hcast
  filter_upwards [hcast.eventually_gt_atTop 1,
    hpower.eventually_ge_atTop (max X 2),
    (Real.tendsto_log_atTop.comp hpower).eventually_ge_atTop 2] with n hn hcut hlog
  let x : ℝ := (n : ℝ)^a
  let y : ℝ := (n : ℝ)^(1/4 : ℝ)
  change max X 2 ≤ x at hcut
  change 2 ≤ Real.log x at hlog
  have hx2 : 2 ≤ x := (le_max_right X 2).trans hcut
  have hx : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_le hn.le ha4.le
  have htheta : ∀ t ∈ Set.Icc x y, (99/100 : ℝ)*t ≤ Chebyshev.theta t := by
    intro t ht
    have herr := (abs_le.mp (hX t (((le_max_left X 2).trans hcut).trans ht.1))).1
    linarith
  have hleft : Chebyshev.theta x ≤ 2*x := by
    have herr := (abs_le.mp (hX x ((le_max_left X 2).trans hcut))).2
    linarith
  have hsum := prime_reciprocal_interval_lower hx hxy htheta hleft
  have hlogs : Real.log (Real.log y)-Real.log (Real.log x) = 2*B+10 := by
    have hlogy : Real.log y = (1/4 : ℝ)*Real.log n := Real.log_rpow hn0 _
    have hlogx : Real.log x = a*Real.log n := Real.log_rpow hn0 _
    rw [hlogy, hlogx, Real.log_mul (by norm_num : (1/4 : ℝ) ≠ 0) hln.ne',
      Real.log_mul ha.ne' hln.ne']
    have halog : Real.log a = Real.log (1/4 : ℝ)-(2*B+10) := by
      change Real.log ((1/4)*Real.exp (-(2*B+10))) = _
      rw [Real.log_mul (by norm_num : (1/4 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
      ring
    rw [halog]
    ring
  rw [hlogs] at hsum
  have herr : 2/Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog
  have hstrict : B < (99/100 : ℝ)*(2*B+10)-2/Real.log x := by linarith
  have hset : (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime = semiprimeWidthPrimes n a := by
    ext p
    simp only [mem_filter, mem_Ioc, semiprimeWidthPrimes, Nat.mem_primesLE,
      Nat.floor_lt hx0.le]
    tauto
  simpa only [hset] using hstrict.trans_le hsum

end Laguerre
