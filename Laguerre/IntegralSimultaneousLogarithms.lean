import Laguerre.SquareSimultaneousLogarithms

/-!
# Integer coefficient matrices suffice for the remaining simultaneous estimate

The logarithmic bases in the nearby-node construction are positive integers,
but their coordinate matrices have rational entries. Clearing one row at a
time preserves row independence. At ranks at most 33, an eight-form lower
bound for integer matrices therefore supplies the rational-matrix input,
with one controlled absolute enlargement of its coefficient.

The analytic lower bound remains a hypothesis. This module proves the
arithmetic reduction and does not assert that lower bound.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- Clear each row using the product of its reduced denominators. The
denominator bound depends on the number of columns, not the number of rows. -/
theorem clear_rational_matrix_rows {m r : ℕ} (b : Fin m → Fin r → ℚ)
    {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ i j, rationalPolynomialHeight (b i j) ≤ B) :
    ∃ q : Fin m → ℕ, ∃ M : Fin m → Fin r → ℤ,
      (∀ i, 0 < q i ∧ (q i : ℝ) ≤ B^r) ∧
      (∀ i j, (M i j : ℚ) = (q i : ℚ) * b i j) ∧
      (∀ i j, |(M i j : ℝ)| ≤ B^r) := by
  let q : Fin m → ℕ := fun i => ∏ j, (b i j).den
  let M : Fin m → Fin r → ℤ :=
    fun i j => (b i j).num * (q i / (b i j).den : ℕ)
  have hq (i : Fin m) : 0 < q i := Finset.prod_pos (fun j _ => (b i j).pos)
  have hqb (i : Fin m) : (q i : ℝ) ≤ B^r := by
    dsimp only [q]
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin r, B := Finset.prod_le_prod (fun j _ => by positivity)
        (fun j _ => (le_max_right _ _).trans (hb i j))
      _ = B^r := by simp
  have hscale (i j) : (M i j : ℚ) = (q i : ℚ) * b i j := by
    have hdvd : (b i j).den ∣ q i :=
      Finset.dvd_prod_of_mem (fun j => (b i j).den) (Finset.mem_univ j)
    have hden : (((q i / (b i j).den : ℕ) : ℚ) * ((b i j).den : ℚ)) = (q i : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : ((b i j).num : ℚ) = b i j * ((b i j).den : ℚ) := by
      have he := Rat.num_div_den (b i j)
      exact (div_eq_iff (by exact_mod_cast (b i j).den_ne_zero)).mp he
    simp only [M, Int.cast_mul, Int.cast_natCast]
    rw [hrat]
    calc
      _ = b i j * ((((q i / (b i j).den : ℕ) : ℚ)) * ((b i j).den : ℚ)) := by ring
      _ = _ := by rw [hden]; ring
  refine ⟨q, M, fun i => ⟨hq i, hqb i⟩, hscale, ?_⟩
  intro i j
  have hother : q i / (b i j).den = ∏ k ∈ univ.erase j, (b i k).den := by
    dsimp only [q]
    rw [← Finset.mul_prod_erase univ (fun k => (b i k).den) (mem_univ j),
      Nat.mul_div_cancel_left _ (b i j).pos]
  have hotherB : ((∏ k ∈ univ.erase j, (b i k).den : ℕ) : ℝ) ≤ B^(r-1) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _k ∈ univ.erase j, B := Finset.prod_le_prod (fun k _ => by positivity)
        (fun k _ => (le_max_right _ _).trans (hb i k))
      _ = _ := by simp
  simp only [M, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, hother]
  calc
    _ ≤ B * B^(r-1) := mul_le_mul ((le_max_left _ _).trans (hb i j))
      hotherB (by positivity) (by positivity)
    _ = B^r := by
      rw [← pow_succ']
      congr 1
      have := j.isLt
      omega

/-- The nonsquare eight-form input restricted to integral coefficient
matrices. Independence of the rows is over `ℚ`, and no denominator
height is hidden in the coefficient bound. -/
def IntegralNonsquareEightLogarithmEstimate (K : ℝ) : Prop :=
  ∀ r : ℕ, 9 ≤ r → r ≤ 33 →
    ∀ a : Fin r → ℕ, (∀ j, 0 < a j) →
      LinearIndependent ℚ (fun j => Real.log (a j : ℝ)) →
    ∀ b : Fin 8 → Fin r → ℤ,
      LinearIndependent ℚ (fun i j => (b i j : ℚ)) →
    ∀ A : Fin r → ℝ, ∀ B : ℝ, (∀ j, 2 ≤ A j) → 4 ≤ B →
      (∀ j, Real.log (a j : ℝ) ≤ A j) →
      (∀ i j, |(b i j : ℝ)| ≤ B) →
      let Ω := ∏ j, A j
      ∃ i : Fin 8,
        Real.exp (-(K * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) <
          |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)|

/-- Increasing the absolute coefficient weakens the requested lower bound. -/
theorem IntegralNonsquareEightLogarithmEstimate.mono {K L : ℝ}
    (h : IntegralNonsquareEightLogarithmEstimate K) (hKL : K ≤ L) :
    IntegralNonsquareEightLogarithmEstimate L := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  obtain ⟨i, hi⟩ := h r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  let Ω := ∏ j, A j
  have hΩ : 1 ≤ Ω := Finset.one_le_prod (fun j _ => by linarith [hA j])
  have hΩlog : 0 ≤ Ω * Real.log Ω :=
    mul_nonneg (by linarith) (Real.log_nonneg hΩ)
  have hBΩ : 0 ≤ Real.log (B*Ω) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hΩ)
  refine ⟨i, lt_of_le_of_lt ?_ hi⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg hΩlog _)) hBΩ))

/-- The rational-matrix input includes integral matrices without loss
of the coefficient. -/
theorem integralNonsquare_of_nonsquare {K : ℝ}
    (h : NonsquareEightIntegerLogarithmEstimate K) :
    IntegralNonsquareEightLogarithmEstimate K := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  have hcoeffQ (i j) : rationalPolynomialHeight (b i j : ℚ) ≤ B := by
    simp only [rationalPolynomialHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_one]
    exact max_le (hcoeff i j) (by linarith)
  obtain ⟨i, hi⟩ := h r hr h33 a ha hind (fun i j => (b i j : ℚ)) hb
    A B hA hB hheight hcoeffQ
  exact ⟨i, by simpa only [Rat.cast_intCast] using hi⟩

/-- Positive row scaling preserves the full rank of the rational
coefficient matrix after its denominators have been cleared. -/
theorem linearIndependent_cleared_rows {m r : ℕ}
    (b : Fin m → Fin r → ℚ) (q : Fin m → ℕ) (M : Fin m → Fin r → ℤ)
    (hq : ∀ i, 0 < q i)
    (hscale : ∀ i j, (M i j : ℚ) = (q i : ℚ) * b i j)
    (hb : LinearIndependent ℚ b) :
    LinearIndependent ℚ (fun i j => (M i j : ℚ)) := by
  let u : Fin m → ℚˣ := fun i => Units.mk0 (q i : ℚ) (by exact_mod_cast (hq i).ne')
  have he : (fun i j => (M i j : ℚ)) = fun i => u i • b i := by
    funext i j
    simpa only [u, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul] using hscale i j
  rw [he]
  exact hb.units_smul u

/-- An integral-matrix estimate at coefficient `K ≥ 0` proves the
rational-matrix estimate at coefficient `33 K + 33`. -/
theorem nonsquareEight_of_integral {K : ℝ} (hK : 0 ≤ K)
    (h : IntegralNonsquareEightLogarithmEstimate K) :
    NonsquareEightIntegerLogarithmEstimate (33*K+33) := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  let Ω := ∏ j, A j
  let T := (Ω * Real.log Ω)^(1/(8 : ℝ))
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hΩlarge : (512 : ℝ) ≤ Ω := by
    calc
      (512 : ℝ) = (2 : ℝ)^9 := by norm_num
      _ ≤ (2 : ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
      _ = ∏ _j : Fin r, (2 : ℝ) := by simp
      _ ≤ Ω := Finset.prod_le_prod (fun j _ => by norm_num) (fun j _ => hA j)
  have hΩ0 : 0 < Ω := by linarith
  have hΩ1 : 1 ≤ Ω := by linarith
  have hlogΩ1 : 1 ≤ Real.log Ω :=
    (Real.le_log_iff_exp_le hΩ0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hT1 : 1 ≤ T := Real.one_le_rpow (by nlinarith) (by norm_num)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogBΩ : Real.log B ≤ Real.log (B*Ω) :=
    Real.log_le_log hB0 (le_mul_of_one_le_right hB0.le hΩ1)
  have hlogBΩ0 : 0 ≤ Real.log (B*Ω) := hlogB.trans hlogBΩ
  obtain ⟨q, M, hq, hscale, hM⟩ := clear_rational_matrix_rows b hB1 hcoeff
  have hBind : LinearIndependent ℚ (fun i j => (M i j : ℚ)) :=
    linearIndependent_cleared_rows b q M (fun i => (hq i).1) hscale hb
  have hq33 (i) : (q i : ℝ) ≤ B^33 :=
    (hq i).2.trans (pow_le_pow_right₀ hB1 h33)
  have hM33 (i j) : |(M i j : ℝ)| ≤ B^33 :=
    (hM i j).trans (pow_le_pow_right₀ hB1 h33)
  have hB33 : 4 ≤ B^33 :=
    hB.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB1 (by decide : 1 ≤ 33))
  obtain ⟨i, hi⟩ := h r hr h33 a ha hind M hBind A (B^33) hA hB33 hheight hM33
  change Real.exp (-(K*T*Real.log (B^33*Ω))) <
    |∑ j, (M i j : ℝ) * Real.log (a j : ℝ)| at hi
  have hscaleR (j) : (M i j : ℝ) = (q i : ℝ) * (b i j : ℝ) := by
    exact_mod_cast hscale i j
  simp_rw [hscaleR, mul_assoc] at hi
  rw [← Finset.mul_sum, abs_mul, Nat.abs_cast] at hi
  rw [← mul_assoc K T] at hi
  refine ⟨i, ?_⟩
  change Real.exp (-((33*K+33)*T*Real.log (B*Ω))) <
    |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)|
  by_contra! hsmall
  have hscaled := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (q i) : (0 : ℝ) ≤ q i)
  have hupper : (q i : ℝ) * |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)| ≤
      B^33 * Real.exp (-((33*K+33)*T*Real.log (B*Ω))) :=
    hscaled.trans (mul_le_mul_of_nonneg_right (hq33 i) (Real.exp_pos _).le)
  have hlog33 : Real.log (B^33*Ω) ≤ 33*Real.log (B*Ω) := by
    rw [Real.log_mul (pow_ne_zero 33 hB0.ne') hΩ0.ne', Real.log_pow,
      Real.log_mul hB0.ne' hΩ0.ne']
    norm_num only [Nat.cast_ofNat]
    linarith
  have hpay : 33*Real.log B ≤ 33*T*Real.log (B*Ω) := by
    have hh : Real.log B ≤ T*Real.log (B*Ω) :=
      hlogBΩ.trans (le_mul_of_one_le_left hlogBΩ0 hT1)
    linarith
  have hKbound := mul_le_mul_of_nonneg_left hlog33 (mul_nonneg hK (by linarith : 0 ≤ T))
  have hexp : B^33 * Real.exp (-((33*K+33)*T*Real.log (B*Ω))) ≤
      Real.exp (-(K*T*Real.log (B^33*Ω))) := by
    calc
      _ = Real.exp (33*Real.log B + -((33*K+33)*T*Real.log (B*Ω))) := by
        rw [Real.exp_add, show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hB0]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hpay, hKbound])
  exact (not_lt_of_ge (hupper.trans hexp)) hi

/-- Existence of one absolute coefficient for integer matrices is
equivalent to existence of one for rational matrices. This equivalence
does not construct either logarithmic lower bound. -/
theorem exists_nonsquareEight_iff_integral :
    (∃ K : ℝ, NonsquareEightIntegerLogarithmEstimate K) ↔
      ∃ K : ℝ, IntegralNonsquareEightLogarithmEstimate K := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, integralNonsquare_of_nonsquare hK⟩
  · rintro ⟨K, hK⟩
    exact ⟨33*max 1 K+33, nonsquareEight_of_integral
      (le_trans (by norm_num) (le_max_left 1 K)) (hK.mono (le_max_right 1 K))⟩

end Laguerre
