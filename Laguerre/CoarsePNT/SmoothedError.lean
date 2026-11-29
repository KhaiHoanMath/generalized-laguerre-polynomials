/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Sanftenberg

Separate coarse-mass proof chain adapted from RiemannGaussian commit
bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6. The actual zero-edge premise is
explicit, so different proved margins can share this analytic argument.
The sharp upstream statements are unchanged.
-/
import Laguerre.CoarsePNT.ExplicitFormula
import Laguerre.CoarsePNT.ZeroTail

/-!
# Smoothed prime error from the coarse mass and a pointwise zero edge

The arithmetic side is the original finite von-Mangoldt primitive. The
complete zero series, analytic multiplicities, both ordinate signs, and
the high-zero tail are all retained. This module does not assume a prime
estimate or choose a zero-free region implicitly.
-/

namespace RiemannGaussian.CoarsePNT.SmoothedError
noncomputable section
open Complex
open scoped Classical

private theorem norm_term_le_actual (ρ : NontrivialZetaZero) (t : ℝ) :
    ‖CoarsePNT.ZeroPrimitive.term ρ t‖ ≤
      (Real.exp (ρ.1.re*t)+1)*((analyticZetaZeroMultiplicity ρ : ℝ)/‖(ρ.1 : ℂ)‖^2) := by
  have hh := norm_sub_le (Complex.exp ((ρ.1 : ℂ)*t)) 1
  rw [Complex.norm_exp] at hh
  norm_num [Complex.mul_re] at hh
  unfold CoarsePNT.ZeroPrimitive.term CoarsePNT.ZeroPrimitive.atom
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow]
  have hc := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (sq_nonneg ‖(ρ.1 : ℂ)‖))
    (Nat.cast_nonneg (analyticZetaZeroMultiplicity ρ))
  convert! hc using 1
  ring

private theorem norm_term_le_split {T t δ : ℝ} (ht : 0 ≤ t)
    (hedge : ∀ ρ : NontrivialZetaZero, |ρ.1.im| ≤ T → ρ.1.re ≤ 1-δ)
    (ρ : NontrivialZetaZero) :
    ‖CoarsePNT.ZeroPrimitive.term ρ t‖ ≤
      (Real.exp ((1-δ)*t)+1)*
        ((analyticZetaZeroMultiplicity ρ : ℝ)/‖(ρ.1 : ℂ)‖^2)+
      Real.exp t*CoarsePNT.ZeroTail.term T ρ := by
  have hw : 0 ≤ (analyticZetaZeroMultiplicity ρ : ℝ)/‖(ρ.1 : ℂ)‖^2 := by positivity
  by_cases hρ : T ≤ |ρ.1.im|
  · rw [CoarsePNT.ZeroTail.term, if_pos hρ]
    have hh := CoarsePNT.ZeroPrimitive.norm_term_le ρ ht
    have hp := mul_nonneg (Real.exp_nonneg ((1-δ)*t)) hw
    nlinarith only [hh, hp]
  · rw [CoarsePNT.ZeroTail.term, if_neg hρ, mul_zero, add_zero]
    apply (norm_term_le_actual ρ t).trans
    apply mul_le_mul_of_nonneg_right _ hw
    exact add_le_add (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hedge ρ (le_of_not_ge hρ)) ht)) le_rfl

/-- A complete zero-primitive estimate at any cutoff with a proved edge. -/
theorem norm_zero_value_lt {T t δ : ℝ} (hT : 2 ≤ T) (ht : 0 ≤ t)
    (hedge : ∀ ρ : NontrivialZetaZero, |ρ.1.im| ≤ T → ρ.1.re ≤ 1-δ) :
    ‖CoarsePNT.ZeroPrimitive.value t‖ <
      (1/16 : ℝ)*(Real.exp ((1-δ)*t)+1)+
        Real.exp t*((8+2*Real.log T)/T) := by
  have ha := CoarsePNT.ZeroMass.norm_square_mass_summable.mul_left
    (Real.exp ((1-δ)*t)+1)
  have hb := (CoarsePNT.ZeroTail.summable_term T).mul_left (Real.exp t)
  have hh := (CoarsePNT.ZeroPrimitive.summable_norm_term ht).tsum_le_tsum
    (norm_term_le_split ht hedge) (ha.add hb)
  rw [ha.tsum_add hb, tsum_mul_left, tsum_mul_left] at hh
  have ha' := mul_lt_mul_of_pos_left CoarsePNT.ZeroMass.norm_square_mass_lt
    (show 0 < Real.exp ((1-δ)*t)+1 by positivity)
  have hb' := mul_le_mul_of_nonneg_left (CoarsePNT.ZeroTail.value_le hT)
    (Real.exp_nonneg t)
  apply ((norm_tsum_le_tsum_norm (CoarsePNT.ZeroPrimitive.summable_norm_term ht)).trans hh).trans_lt
  simpa only [mul_comm, CoarsePNT.ZeroTail.value] using add_lt_add_of_lt_of_le ha' hb'

/-- Actual smoothed prime error, conditional only on the displayed pointwise
zero edge. All reciprocal-zero and tail estimates are proved in this chain. -/
theorem norm_prime_sub_main_lt {T t δ : ℝ} (hT : 2 ≤ T) (ht : 0 ≤ t)
    (hedge : ∀ ρ : NontrivialZetaZero, |ρ.1.im| ≤ T → ρ.1.re ≤ 1-δ) :
    ‖(RosserSchoenfeldPrimePrimitive.value t : ℂ)-CoarsePNT.ExplicitFormula.mainTerm t‖ <
      (1/16 : ℝ)*(Real.exp ((1-δ)*t)+1)+
        Real.exp t*((8+2*Real.log T)/T)+Real.pi^2/24 := by
  rw [CoarsePNT.ExplicitFormula.prime_eq_spectral ht,
    CoarsePNT.ExplicitFormula.spectral]
  have he : CoarsePNT.ExplicitFormula.mainTerm t-
      CoarsePNT.ZeroPrimitive.value t+CoarsePNT.TrivialPrimitive.value t-
      CoarsePNT.ExplicitFormula.mainTerm t =
        -CoarsePNT.ZeroPrimitive.value t+CoarsePNT.TrivialPrimitive.value t := by ring
  rw [he]
  calc
    _ ≤ ‖CoarsePNT.ZeroPrimitive.value t‖+‖CoarsePNT.TrivialPrimitive.value t‖ := by
      simpa only [norm_neg] using norm_add_le
        (-CoarsePNT.ZeroPrimitive.value t) (CoarsePNT.TrivialPrimitive.value t)
    _ < _ := add_lt_add_of_lt_of_le (norm_zero_value_lt hT ht hedge)
      (CoarsePNT.TrivialPrimitive.norm_value_le ht)

end
end RiemannGaussian.CoarsePNT.SmoothedError
