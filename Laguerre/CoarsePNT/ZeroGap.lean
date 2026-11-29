/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Sanftenberg
-/
import RiemannGaussian.EtaCenteredEulerExpansion

/-!
# Elementary low-height exclusion for the coarse prime-error chain

This separate namespace extracts only the elementary centered-Euler argument
from `ZetaCenteredEulerZeroFree` at RiemannGaussian commit
bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6. It imports no phase optimizer or
finite zero certificate. The actual zero type and the proved inequality
`3 < im(rho)^2` are unchanged.
-/

namespace RiemannGaussian.CoarsePNT.ZeroGap
noncomputable section
open Complex
open scoped Classical

/-- The full complex Euler center supplies a lower bound for the actual eta
value after the explicit analytic remainder has been paid. -/
theorem norm_pairedEtaCore_ge_centered_euler {s : ℂ} (hs : 0 < s.re) :
    ‖1 / 2 + s / 4‖ - ‖s‖ * ‖s + 1‖ / (4 * (s.re + 1)) ≤ ‖pairedEtaCore s‖ := by
  have h := norm_pairedEtaCore_sub_centered_euler_le hs
  have htri := norm_sub_norm_le (1 / 2 + s / 4) (pairedEtaCore s)
  rw [norm_sub_rev] at htri
  linarith

private theorem centered_euler_square_identity (s : ℂ) :
    (4 * (s.re + 1)) ^ 2 * ‖1 / 2 + s / 4‖ ^ 2 - (‖s‖ * ‖s + 1‖) ^ 2 =
      4 * (s.re + 1) ^ 3 - s.re ^ 2 * s.im ^ 2 - s.im ^ 4 := by
  simp only [mul_pow, Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  ring

/-- A general explicit polynomial region where the actual eta function is
nonzero, obtained by retaining the complex center before estimating. -/
theorem pairedEtaCore_ne_zero_of_centered_euler {s : ℂ} (hs : 0 < s.re)
    (hregion : s.im ^ 4 + s.re ^ 2 * s.im ^ 2 < 4 * (s.re + 1) ^ 3) :
    pairedEtaCore s ≠ 0 := by
  intro hz
  have h := norm_pairedEtaCore_ge_centered_euler hs
  rw [hz, norm_zero] at h
  have hle : 4 * (s.re + 1) * ‖1 / 2 + s / 4‖ ≤ ‖s‖ * ‖s + 1‖ := by
    have h' : ‖1 / 2 + s / 4‖ ≤ ‖s‖ * ‖s + 1‖ / (4 * (s.re + 1)) := by linarith
    have := (le_div_iff₀ (show 0 < 4 * (s.re + 1) by positivity)).mp h'
    linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ 4 * (s.re + 1) * ‖1 / 2 + s / 4‖ by positivity) hle
  have hid := centered_euler_square_identity s
  nlinarith

private theorem low_height_mem_centered_euler {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (ht : s.im ^ 2 ≤ 3) :
    s.im ^ 4 + s.re ^ 2 * s.im ^ 2 < 4 * (s.re + 1) ^ 3 := by
  have hσsq : (1 / 4 : ℝ) ≤ s.re ^ 2 := by nlinarith
  have hσcube : (1 / 8 : ℝ) ≤ s.re ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs 3
    norm_num at this
    exact this
  have ht4 := mul_self_le_mul_self (sq_nonneg s.im) ht
  have hmix := mul_le_mul_of_nonneg_left ht (sq_nonneg s.re)
  nlinarith

/-- The actual eta function is nonzero at every point to the right of the
critical line whose squared ordinate is at most three, including the line. -/
theorem pairedEtaCore_ne_zero_of_im_sq_le_three {s : ℂ}
    (hs : 1 / 2 ≤ s.re) (ht : s.im ^ 2 ≤ 3) : pairedEtaCore s ≠ 0 :=
  pairedEtaCore_ne_zero_of_centered_euler (by linarith)
    (low_height_mem_centered_euler hs ht)

/-- Every actual nontrivial zero obeys the polynomial constraint obtained
from the complex Euler center, with its real coordinate retained. -/
theorem nontrivialZetaZero_centered_euler_constraint (rho : NontrivialZetaZero) :
    4 * (rho.1.re + 1) ^ 3 ≤ rho.1.im ^ 4 + rho.1.re ^ 2 * rho.1.im ^ 2 := by
  by_contra h
  have hne := pairedEtaCore_ne_zero_of_centered_euler
    (NontrivialZetaZero.zero_lt_re rho) (lt_of_not_ge h)
  apply hne
  rw [pairedEtaCore_eq_factor_riemannZeta_of_re_pos_of_ne_one
    (NontrivialZetaZero.zero_lt_re rho) rho.2.2.2, rho.2.1, mul_zero]

/-- Every genuine nontrivial zeta zero has squared ordinate strictly
greater than three; functional-equation reflection covers the left half. -/
theorem nontrivialZetaZero_im_sq_gt_three (rho : NontrivialZetaZero) :
    3 < rho.1.im ^ 2 := by
  have hright (ρ : NontrivialZetaZero) (hρ : 1 / 2 ≤ ρ.1.re) : 3 < ρ.1.im ^ 2 := by
    by_contra h
    exact (not_lt_of_ge (nontrivialZetaZero_centered_euler_constraint ρ))
      (low_height_mem_centered_euler hρ (le_of_not_gt h))
  by_cases hρ : 1 / 2 ≤ rho.1.re
  · exact hright rho hρ
  · have h := hright (NontrivialZetaZero.conjugatePartner rho) (by
      simp only [NontrivialZetaZero.conjugatePartner_coe, Complex.sub_re,
        Complex.one_re, Complex.conj_re]
      linarith)
    simpa only [NontrivialZetaZero.conjugatePartner_coe, Complex.sub_im,
      Complex.one_im, Complex.conj_im, zero_sub, neg_neg] using h

/-- Every actual nontrivial zero has absolute ordinate above one,
without a finite numerical zero certificate. -/
theorem nontrivialZetaZero_one_lt_abs_im (rho : NontrivialZetaZero) :
    1 < |rho.1.im| := by
  have h := nontrivialZetaZero_im_sq_gt_three rho
  nlinarith [sq_abs rho.1.im, abs_nonneg rho.1.im]

end
end RiemannGaussian.CoarsePNT.ZeroGap
