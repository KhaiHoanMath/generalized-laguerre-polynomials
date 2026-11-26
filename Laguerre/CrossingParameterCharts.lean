import Laguerre.SingularRootMatching
import Laguerre.RootBoundaryLimits

/-!
# Upper-side charts at a singular parameter

The principal ramified scale agrees in the upper half-plane with a chart
that is analytic across the negative real axis. This chart evaluates to a
fixed rotation times the positive real ramification variable.
-/

noncomputable section
namespace Laguerre
open Complex Filter Set
open scoped Topology

/-- The logarithm on the upper half-plane written in a chart across the
negative real axis. -/
theorem log_eq_log_neg_add_pi_I_of_im_pos {δ : ℂ} (hδ : 0 < δ.im) :
    Complex.log δ = Complex.log (-δ)+(Real.pi:ℂ)*Complex.I := by
  apply Complex.ext
  · simp only [Complex.log_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,
      add_zero,norm_neg]
  · simp only [Complex.log_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hδ]
    ring

/-- The ramified scale with its cut on the positive parameter axis. -/
def leftCrossingRootScale (N : ℕ) (δ : ℂ) : ℂ :=
  Complex.exp ((Complex.log (-δ)+(Real.pi:ℂ)*Complex.I)/(N:ℂ))

/-- Both ramified charts agree in the upper half-plane. -/
theorem crossingRootScale_eq_left_of_im_pos (N : ℕ) {δ : ℂ} (hδ : 0 < δ.im) :
    crossingRootScale N δ=leftCrossingRootScale N δ := by
  have hδ0 : δ ≠ 0 := by intro he; simp [he] at hδ
  rw [crossingRootScale,Complex.cpow_def_of_ne_zero hδ0,
    log_eq_log_neg_add_pi_I_of_im_pos hδ]
  rfl

/-- The left chart is holomorphic at every negative real parameter. -/
theorem analyticAt_leftCrossingRootScale (N : ℕ) {x : ℝ} (hx : x < 0) :
    AnalyticAt ℂ (leftCrossingRootScale N) (x:ℂ) := by
  have hslit : -(x:ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by simpa using neg_pos.mpr hx)
  exact (((analyticAt_id.neg.clog hslit).add analyticAt_const).div_const).cexp

/-- The upper semicircle rotates a ramified variable by this fixed factor. -/
def crossingRotation (N : ℕ) : ℂ :=
  Complex.exp (((Real.pi:ℂ)*Complex.I)/(N:ℂ))

/-- The rotation has exactly the required negative power. -/
theorem crossingRotation_pow {N : ℕ} (hN : 0 < N) :
    (crossingRotation N)^N = -1 := by
  have hNc : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [crossingRotation,← Complex.exp_nat_mul]
  rw [show (N:ℂ)*(((Real.pi:ℂ)*Complex.I)/(N:ℂ))=(Real.pi:ℂ)*Complex.I by
    field_simp]
  exact Complex.exp_pi_mul_I

/-- On the negative side the upper chart is a fixed rotation times a
positive real ramification variable. -/
theorem leftCrossingRootScale_neg_pow {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : 0 < r) :
    leftCrossingRootScale N (-((r:ℂ)^N)) = crossingRotation N*(r:ℂ) := by
  have hNc : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [leftCrossingRootScale,neg_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_log (pow_nonneg hr.le N),Real.log_pow]
  push_cast
  rw [show ((N:ℂ)*(Real.log r:ℂ)+(Real.pi:ℂ)*Complex.I)/(N:ℂ) =
      ((Real.pi:ℂ)*Complex.I)/(N:ℂ)+(Real.log r:ℂ) by field_simp; ring]
  rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hr]
  rfl

/-- The principal ramified chart recovers the positive real variable on
the right side of the crossing. -/
theorem crossingRootScale_pos_pow {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : 0 < r) :
    crossingRootScale N ((r:ℂ)^N) = (r:ℂ) := by
  have hNc : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrc : (r:ℂ)^N ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [crossingRootScale,Complex.cpow_def_of_ne_zero hrc,← Complex.ofReal_pow,
    ← Complex.ofReal_log (pow_nonneg hr.le N),Real.log_pow]
  push_cast
  rw [show (N:ℂ)*(Real.log r:ℂ)*(N:ℂ)⁻¹=(Real.log r:ℂ) by field_simp]
  rw [← Complex.ofReal_exp,Real.exp_log hr]

end Laguerre
