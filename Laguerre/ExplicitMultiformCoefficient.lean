import Laguerre.MultiformRankReduction

/-!
# A computable natural coefficient for the simultaneous logarithm estimate

This module replaces the finite choices in the existing rank
induction by explicit natural majorants and a cumulative natural recursion.
It does not extract the eventual degree cutoff in the Laguerre theorem.
-/

namespace Laguerre.Multiform.Explicit
open Finset

/-- Natural majorant for the primitive-basis lattice factor. -/
def shortBasisFactorNat (r ρ : ℕ) : ℕ :=
  2 * ρ.factorial ^ 2 * r ^ ρ

/-- Natural uniform primitive-basis factor at a prescribed ambient rank. -/
def shortBasisUniformNat (r : ℕ) : ℕ :=
  1 + ∑ ρ ∈ Finset.range (r + 1),
    shortBasisFactorNat r ρ * (r + 1).factorial ^ 2

def quotientLogEnvelopeNat (r : ℕ) : ℕ :=
  shortBasisUniformNat r + 1 + r * (r + 4) + (r + 1)

def quotientBudgetNat (r K : ℕ) : ℕ :=
  (r.factorial + r * (r + 2 * K)) + K + r.factorial + 4 * r + 4

def balancedQuotientConstantNat (r L : ℕ) : ℕ :=
  shortBasisUniformNat r * L ^ 2 +
    quotientBudgetNat r (quotientLogEnvelopeNat r) * L + 1

/-- An explicit natural constant for one nonsquare rank-reduction step. -/
def rankReductionConstantNat (r t : ℕ) : ℕ :=
  3 + constructionErrorConstant r t +
    balancedQuotientConstantNat r (constructionScaleBound r t)

/-- One natural descent constant controls every form count at this rank. -/
def rankReductionUniformNat (r : ℕ) : ℕ :=
  1 + ∑ t ∈ Finset.range (r + 1), rankReductionConstantNat r t

theorem shortBasisFactor_le_nat (r ρ : ℕ) :
    shortBasisFactor r ρ ≤ (shortBasisFactorNat r ρ : ℝ) := by
  have hp : (2 : ℝ) ^ (1 - (ρ : ℤ)) ≤ 2 := by
    simpa only [zpow_one] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℤ) - (ρ : ℤ) ≤ 1 by omega)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (sq_nonneg (ρ.factorial : ℝ)))
    (pow_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ρ)
  simpa only [shortBasisFactor, shortBasisFactorNat, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using hm

theorem shortBasisUniform_le_nat (r : ℕ) :
    shortBasisUniform r ≤ (shortBasisUniformNat r : ℝ) := by
  unfold shortBasisUniform shortBasisUniformNat
  push_cast
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun ρ _ =>
    mul_le_mul_of_nonneg_right (shortBasisFactor_le_nat r ρ)
      (sq_nonneg ((r + 1).factorial : ℝ)))

theorem quotientLogEnvelope_le_nat (r : ℕ) :
    quotientLogEnvelope r ≤ (quotientLogEnvelopeNat r : ℝ) := by
  unfold quotientLogEnvelope quotientLogEnvelopeNat
  push_cast
  linarith [shortBasisUniform_le_nat r]

theorem quotientBudget_le_nat {r K : ℕ} {x : ℝ} (hx : x ≤ K) :
    quotientBudget r x ≤ (quotientBudgetNat r K : ℝ) := by
  unfold quotientBudget quotientCoefficientExponent quotientBudgetNat
  push_cast
  have hm := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  nlinarith only [hm, hx]

theorem balancedQuotientConstant_le_nat (r L : ℕ) :
    balancedQuotientConstant r (L : ℝ) ≤
      (balancedQuotientConstantNat r L : ℝ) := by
  have hC := mul_le_mul_of_nonneg_right (shortBasisUniform_le_nat r)
    (sq_nonneg (L : ℝ))
  have hQ := mul_le_mul_of_nonneg_right
    (quotientBudget_le_nat (r := r) (quotientLogEnvelope_le_nat r))
    (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  unfold balancedQuotientConstant balancedQuotientConstantNat
  push_cast
  linarith only [hC, hQ]

theorem rankReductionConstant_le_nat (r t : ℕ) :
    rankReductionConstant r t ≤ (rankReductionConstantNat r t : ℝ) := by
  unfold rankReductionConstant rankReductionConstantNat
  push_cast
  linarith [balancedQuotientConstant_le_nat r (constructionScaleBound r t)]

theorem rankReductionUniformNat_pos (r : ℕ) : 1 ≤ rankReductionUniformNat r := by
  unfold rankReductionUniformNat
  omega

theorem rankReductionConstantNat_le_uniform {r t : ℕ} (ht : t ≤ r) :
    rankReductionConstantNat r t ≤ rankReductionUniformNat r := by
  have hsum := Finset.single_le_sum
    (s := Finset.range (r + 1)) (f := fun t => rankReductionConstantNat r t)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : t < r + 1))
  unfold rankReductionUniformNat
  omega

theorem rational_rank_reduction_nat {r t : ℕ} (ht : 1 ≤ t) (htr : t < r) :
    RationalRankReduction r t (rankReductionUniformNat r : ℝ) := by
  apply (rational_rank_reduction ht htr).mono
  exact (rankReductionConstant_le_nat r t).trans
    (by exact_mod_cast rankReductionConstantNat_le_uniform htr.le)

/-- The elementary square-system coefficient, as a natural number. -/
def squareCoefficientNat (r : ℕ) : ℕ := r * r.factorial + r + 2

/-- A cumulative computable coefficient. At rank `r + 1`, the preceding
coefficient controls every smaller rank, and the explicit power pays for
all losses in `rank_loss_budget`. -/
def multiformCoefficientNat : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
      multiformCoefficientNat r + squareCoefficientNat (r + 1) +
        multiformCoefficientNat r * (rankReductionUniformNat (r + 1)) ^ (4 * (r + 1) + 1) +
        rankReductionUniformNat (r + 1) + 1

theorem multiformCoefficientNat_pos (r : ℕ) : 1 ≤ multiformCoefficientNat r := by
  cases r <;> simp only [multiformCoefficientNat] <;> omega

theorem multiformCoefficientNat_le_succ (r : ℕ) :
    multiformCoefficientNat r ≤ multiformCoefficientNat (r + 1) := by
  rw [multiformCoefficientNat]
  omega

theorem squareCoefficientNat_le (r : ℕ) :
    squareCoefficientNat (r + 1) ≤ multiformCoefficientNat (r + 1) := by
  rw [multiformCoefficientNat]
  omega

theorem descentCoefficientNat_le (r : ℕ) :
    multiformCoefficientNat r * (rankReductionUniformNat (r + 1)) ^ (4 * (r + 1) + 1) +
        rankReductionUniformNat (r + 1) + 1 ≤ multiformCoefficientNat (r + 1) := by
  rw [multiformCoefficientNat]
  omega

/-- The quantitative induction step with a prescribed preceding coefficient.
Its proof reuses the existing complete rank-loss calculation. -/
theorem estimate_of_explicit_rank_step {r t : ℕ} (hr : 1 ≤ r)
    {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hred : RationalRankReduction r t K)
    (hprior : ∀ ρ, ρ < r → ∀ d, 1 ≤ d → d ≤ ρ →
      RationalMultiformEstimate ρ d C (4 * ρ)) :
    RationalMultiformEstimate r t (C * K ^ (4 * r + 1) + K + 1) (4 * r) := by
  let Cbig := C * K ^ (4 * r + 1) + K + 1
  have hK0 : 0 ≤ K := by linarith
  intro S
  have hx := S.geometricHeight_ge_one
  have hy := S.logParameter_ge_one
  by_contra! hsmall
  let δ := Real.exp (-(Cbig * S.geometricHeight * S.logParameter ^ (4 * r)))
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hCK : K ≤ Cbig := by
    dsimp only [Cbig]
    have hh : 0 ≤ C * K ^ (4 * r + 1) := by positivity
    linarith
  have hδsmall : δ ≤ Real.exp (-(K * S.geometricHeight * S.logParameter ^ 3)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hp := pow_le_pow_right₀ S.logParameter_ge_one (show 3 ≤ 4 * r by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCK
      (by linarith [S.geometricHeight_ge_one])) hp (by positivity) (by positivity)
  obtain ⟨ρ, d, S', _, hρ, hd, hdρ, hroot, hlog, hforms⟩ :=
    hred S δ hδ hsmall hδsmall
  obtain ⟨i, hi⟩ := hprior ρ hρ d hd hdρ S'
  have hbudget := rank_loss_budget (C := C) hρ
    S.geometricHeight_ge_one S.logParameter_ge_one
    (by linarith [S'.geometricHeight_ge_one])
    (by linarith [S'.logParameter_ge_one]) hK hC hroot hlog
  have hupper : Real.exp (K * S.logParameter) * δ ≤
      Real.exp (-(C * S'.geometricHeight * S'.logParameter ^ (4 * ρ))) := by
    rw [show δ = Real.exp (-(Cbig * S.geometricHeight * S.logParameter ^ (4 * r))) from rfl,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmain : 0 ≤ S.geometricHeight * S.logParameter ^ (4 * r) := by
      have hx := S.geometricHeight_ge_one
      have hy := S.logParameter_ge_one
      positivity
    dsimp only [Cbig]
    nlinarith only [hbudget, hmain]
  exact (not_lt_of_ge ((hforms i).trans hupper)) hi

/-- The natural recursion controls every rank up to `R`, retaining each
rank's original logarithmic exponent `4*r`. No finite choice is used. -/
theorem multiformCoefficientNat_correct (R : ℕ) :
    ∀ r, r ≤ R → ∀ t, 1 ≤ t → t ≤ r →
      RationalMultiformEstimate r t (multiformCoefficientNat R : ℝ) (4 * r) := by
  induction R with
  | zero =>
      intro r hr t ht htr
      omega
  | succ R ih =>
      intro r hr t ht htr
      by_cases hrR : r ≤ R
      · exact (ih r hrR t ht htr).mono_constant
          (by exact_mod_cast multiformCoefficientNat_le_succ R)
      have heq : r = R + 1 := by omega
      subst r
      by_cases hsq : t = R + 1
      · subst t
        have hE := (square_rationalMultiformEstimate (show 1 ≤ R + 1 by omega)).mono_exponent
          (by positivity) (show 1 ≤ 4 * (R + 1) by omega)
        apply hE.mono_constant
        have hn := squareCoefficientNat_le R
        unfold squareCoefficientNat at hn
        exact_mod_cast hn
      · have hlt : t < R + 1 := by omega
        have hE := estimate_of_explicit_rank_step (r := R + 1) (t := t)
          (by omega) (K := (rankReductionUniformNat (R + 1) : ℝ))
          (C := (multiformCoefficientNat R : ℝ))
          (by exact_mod_cast rankReductionUniformNat_pos (R + 1))
          (Nat.cast_nonneg _) (rational_rank_reduction_nat ht hlt)
          (fun ρ hρ d hd hdρ => ih ρ (by omega) d hd hdρ)
        apply hE.mono_constant
        exact_mod_cast descentCoefficientNat_le R

/-- A fully explicit natural coefficient and one logarithmic exponent cover
every pair of ranks in the prescribed finite range. -/
theorem rational_multiform_estimate_up_to {R r t : ℕ}
    (hr : r ≤ R) (ht : 1 ≤ t) (htr : t ≤ r) :
    RationalMultiformEstimate r t (multiformCoefficientNat R : ℝ) (4 * R) :=
  (multiformCoefficientNat_correct R r hr t ht htr).mono_exponent
    (Nat.cast_nonneg _) (by omega)

/-- The explicit natural coefficient for all actual nearby-node ranks. -/
def weakEightCoefficient : ℕ := multiformCoefficientNat 33

theorem weakEightCoefficient_pos : 0 < weakEightCoefficient :=
  multiformCoefficientNat_pos 33

/-- The actual eight-form estimate, with a computable natural coefficient
instead of an existentially chosen real constant. -/
theorem weak_integral_eight_explicit :
    Laguerre.WeakIntegralEightLogarithmEstimate (weakEightCoefficient : ℝ) 132 := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  exact (rational_multiform_estimate_up_to (R := 33) h33
    (by norm_num : 1 ≤ 8) (by omega)).natural_bases
      a ha hind b hb A B hA hB hheight hcoeff

end Laguerre.Multiform.Explicit
