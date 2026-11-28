import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Numerical mass inequalities for coprime widths

These two elementary inequalities compare the retained width count with
the factorial smooth-part budget. The first uses the square-root totient
density in the primorial range. The second uses the arbitrarily large
semiprime density once the possible valuation bound exceeds `log n/100`.
-/

namespace Laguerre

/-- The primorial width density wins against the smooth-node budget
once the possible exponent bound exceeds a fixed absolute constant. -/
theorem primorial_coprime_width_mass
    {u N E W π v : ℝ}
    (hu : 0 < u) (hN : 0 < N) (hE : 100000000 ≤ E)
    (hEu : E ≤ u/100) (hπ : π ≤ 2*N/u)
    (hW : N ≤ 32*Real.sqrt E*W) (hv : (E-2)*u ≤ v) :
    N*u < (W-π)*v := by
  let R := Real.sqrt E
  have hE0 : 0 ≤ E := by linarith
  have hR : (10000 : ℝ) ≤ R :=
    (Real.le_sqrt (by norm_num) hE0).mpr (by norm_num; exact hE)
  have hR0 : 0 < R := by linarith
  have hR2 : R^2 = E := Real.sq_sqrt hE0
  have huR : 128*R ≤ u := by nlinarith
  have hπ' : π ≤ N/(64*R) := by
    apply hπ.trans
    apply (div_le_div_iff₀ hu (show 0 < 64*R by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left huR hN.le]
  have hW' : N/(32*R) ≤ W :=
    (div_le_iff₀ (show 0 < 32*R by positivity)).mpr (by
      change N ≤ 32*R*W at hW
      nlinarith)
  have hdiff : N/(64*R) ≤ W-π := by
    have he : N/(32*R) = 2*(N/(64*R)) := by ring
    rw [he] at hW'
    linarith
  have hdiff0 : 0 ≤ W-π := (div_nonneg hN.le (by positivity)).trans hdiff
  have hratio : 1 < (E-2)/(64*R) :=
    (one_lt_div (by positivity)).mpr (by nlinarith)
  have hNu : 0 < N*u := mul_pos hN hu
  calc
    N*u < (N*u)*((E-2)/(64*R)) := by nlinarith
    _ = (N/(64*R))*((E-2)*u) := by ring
    _ ≤ (W-π)*((E-2)*u) :=
      mul_le_mul_of_nonneg_right hdiff (mul_nonneg (by linarith) hu.le)
    _ ≤ (W-π)*v := mul_le_mul_of_nonneg_left hv hdiff0

/-- Above `E = log n/100`, the semiprime width density of
`1000n/log n` more than pays for maximal-valuation deletion. -/
theorem semiprime_coprime_width_mass
    {u N E W π v : ℝ}
    (hu : 1000 ≤ u) (hN : 0 < N) (hE : u/100 < E)
    (hπ : π ≤ 2*N/u) (hW : 1000*N/u ≤ W)
    (hv : (E-2)*u ≤ v) :
    N*u < (W-π)*v := by
  have hu0 : 0 < u := by linarith
  have hNu : 0 ≤ N/u := div_nonneg hN.le hu0.le
  have hdiff : 500*N/u ≤ W-π := by
    have hlarge : 1000*N/u = 1000*(N/u) := by ring
    have hsmall : 2*N/u = 2*(N/u) := by ring
    have htarget : 500*N/u = 500*(N/u) := by ring
    rw [hlarge] at hW
    rw [hsmall] at hπ
    rw [htarget]
    linarith
  have hdiff0 : 0 ≤ W-π := (show 0 ≤ 500*N/u by positivity).trans hdiff
  have hEv : u/200 ≤ E-2 := by linarith
  have hv' : u^2/200 ≤ v := by
    have h := mul_le_mul_of_nonneg_right hEv hu0.le
    nlinarith
  have he : (500*N/u)*(u^2/200) = (5/2)*(N*u) := by
    field_simp
    ring
  calc
    N*u < (500*N/u)*(u^2/200) := by rw [he]; nlinarith [mul_pos hN hu0]
    _ ≤ (W-π)*(u^2/200) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ ≤ (W-π)*v := mul_le_mul_of_nonneg_left hv' hdiff0

end Laguerre
