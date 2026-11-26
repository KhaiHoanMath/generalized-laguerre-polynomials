import Laguerre.FourFibers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The exceptional trace values in the four-fiber argument

The identities are cleared of denominators in order to remain valid at 2.
The numerical estimates use integer inequalities.
-/
namespace Laguerre

/-- The exceptional value for n=4, d=2. -/
theorem fourth_degree_exception : fiberAnnihilator (4 : ℤ) 4 3 = -2048 := by decide

/-- The numerator identities when n = m² and twice the factor degree is n−m. -/
theorem square_degree_first_pair (m d : ℤ) (hd : 2*d = m^2-m) :
    4*fiberAnnihilator (m^2) d 1 = -m^2*(m^2-1) ∧
    256*fiberAnnihilator (m^2) (3*d) 3 =
      9*m^6*(m^2-1)^3*(m^2-9*m+16)*(m^2+9*m+16) := by
  have hd' : (d:ℚ) = ((m:ℚ)^2-m)/2 := by
    have h : (2:ℚ)*d = (m:ℚ)^2-m := by exact_mod_cast hd
    linarith
  constructor
  · change 4*(d*(d-m^2)) = _
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hd']; ring
  · dsimp [fiberAnnihilator]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hd']; ring

/-- The last cubic appearing in the remaining exceptional specialization. -/
def traceJ (m : ℤ) : ℤ := m*(m-1)*(m-4)+2

theorem square_degree_second_pair (m : ℤ) :
    fiberAnnihilator (m^2) (m^2+2*m) 3 =
      4*m^6*(m-1)^3*(m+2)*traceJ m := by
  dsimp [fiberAnnihilator, traceJ]; ring

theorem integer_trace_quadratic_ne (m : ℤ) (hm : 2 ≤ m) : m^2-9*m+16 ≠ 0 := by
  by_cases h : 7 ≤ m
  · nlinarith [mul_nonneg (show 0 ≤ m-7 by omega) (show 0 ≤ m-2 by omega)]
  · have hi : m ≤ 6 := by omega
    interval_cases m <;> decide

theorem traceJ_abs (m : ℤ) (hm : 2 ≤ m) : 0 < |traceJ m| ∧ |traceJ m| < m^3 := by
  by_cases h : 4 ≤ m
  · have hn : 0 < traceJ m := by
      unfold traceJ
      have := mul_nonneg (mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-1 by omega))
        (show 0 ≤ m-4 by omega)
      linarith
    rw [abs_of_pos hn]
    refine ⟨hn, ?_⟩
    unfold traceJ
    nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m by omega)]
  · have hi : m ≤ 3 := by omega
    interval_cases m <;> decide

/-- The prime supports retained after cancellation are nonzero in both square-degree cases. -/
theorem square_degree_supports_ne (m : ℤ) (hm : 2 ≤ m) :
    3*m*(m^2-1)*(m^2-9*m+16)*(m^2+9*m+16) ≠ 0 ∧
      2*m*(m-1)*(m+2)*traceJ m ≠ 0 := by
  have h1 : 0 < m^2-1 := by nlinarith [sq_nonneg (m-2)]
  have h2 : 0 < m^2+9*m+16 := by nlinarith [sq_nonneg m]
  have hj := (abs_pos.mp (traceJ_abs m hm).1)
  have hm' : 0 < m := by omega
  have hm1 : 0 < m-1 := by omega
  constructor <;> apply mul_ne_zero
  · exact mul_ne_zero (by positivity) (integer_trace_quadratic_ne m hm)
  · exact h2.ne'
  · positivity
  · exact hj


/-- The ordinary first two fibers already give the required height bound
unless one of their three linear factors vanishes. -/
theorem first_pair_size {a b d n : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hdn : d < n) (ha : |a| < b*d*(n-d)) :
    |a*(a+b*d)*(a+b*d-b*n)| < b^3*n^6 := by
  have hn : 0 < n := by omega
  have hprod : d*(n-d) + n ≤ n^2 := by
    nlinarith [mul_nonneg (show 0 ≤ n-1-d by omega) hn.le, mul_self_nonneg d]
  have htop : |a|+b*n < b*n^2 := by nlinarith [mul_le_mul_of_nonneg_left hprod hb.le]
  have h1 : |a| < b*n^2 := by nlinarith [mul_nonneg hb.le hn.le]
  have h2 : |a+b*d| < b*n^2 := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_of_nonneg (mul_nonneg hb.le hd.le)]
    nlinarith [mul_nonneg hb.le (show 0 ≤ n-d by omega)]
  have h3 : |a+b*d-b*n| < b*n^2 := by
    rw [show a+b*d-b*n=a+(-(b*(n-d))) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg, abs_of_nonneg (mul_nonneg hb.le (by omega))]
    nlinarith [mul_nonneg hb.le hd.le]
  rw [abs_mul, abs_mul, show b^3*n^6=(b*n^2)*(b*n^2)*(b*n^2) by ring]
  gcongr

/-- The exceptional supports in the two square-degree cases have the
required uniform bound m¹²=n⁶. -/
theorem square_degree_support_sizes {m : ℤ} (hm : 2 ≤ m) :
    |3*m*(m^2-1)*(m^2-9*m+16)*(m^2+9*m+16)| < m^12 ∧
    |2*m*(m-1)*(m+2)*traceJ m| < m^12 := by
  have hp : 0 < m := by omega
  have h2 : 0 < m^2-1 := by nlinarith [sq_nonneg (m-2)]
  have hj := (traceJ_abs m hm).2
  constructor
  · by_cases hs : m = 2
    · subst m; decide
    have h3 : 3 ≤ m := by omega
    have hsq : 9 ≤ m^2 := by nlinarith [sq_nonneg (m-3)]
    have h4 : 81 ≤ m^4 := by nlinarith [mul_nonneg (show 0 ≤ m^2-9 by omega) (show 0 ≤ m^2+9 by positivity)]
    have h4' : 49*m^2 + 256 < 9*m^4 := by
      nlinarith [mul_nonneg (show 0 ≤ m^2-9 by omega) (show 0 ≤ 6*m^2+5 by positivity)]
    have q : |(m^2-9*m+16)*(m^2+9*m+16)| < 10*m^4 := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg m]
    have hbig : 30 < m^5 := by nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
    rw [mul_assoc (3*m*(m^2-1)), abs_mul,
      abs_of_pos (show 0 < 3*m*(m^2-1) by positivity)]
    calc
      _ < 3*m*m^2*(10*m^4) := by gcongr; omega
      _ = 30*m^7 := by ring
      _ < m^12 := by nlinarith [mul_lt_mul_of_pos_right hbig (pow_pos hp 7)]
  · have hs : m+2 ≤ 2*m := by omega
    rw [abs_mul, abs_of_pos (show 0 < 2*m*(m-1)*(m+2) by
      have : 0<m-1 := by omega
      positivity)]
    have hm1 : 0 < m-1 := by omega
    have hfac : 0 < 2*m*(m-1)*(m+2) := by positivity
    have hfac' : 2*m*(m-1)*(m+2) ≤ 2*m*m*(2*m) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by omega) (by positivity))
        hs (by positivity) (by positivity)
    calc
      _ < (2*m*(m-1)*(m+2))*m^3 := mul_lt_mul_of_pos_left hj hfac
      _ ≤ 2*m*m*(2*m)*m^3 := mul_le_mul_of_nonneg_right hfac' (by positivity)
      _ = 4*m^6 := by ring
      _ < m^12 := by
        have hpow : (2:ℤ)^6 ≤ m^6 := by gcongr
        norm_num at hpow
        nlinarith [mul_lt_mul_of_pos_right (show 4 < m^6 by omega) (pow_pos hp 6)]

end Laguerre
