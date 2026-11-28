import Laguerre.BoundedRankSimultaneousLogarithms
import Laguerre.NearbyFullSpanRank

/-!
# The square eight-form case is elementary

An invertible rational coefficient matrix is cleared one row at a time.
Its integer determinant has absolute value at least one, and the
adjugate bounds the inverse quantitatively. Thus the rank-eight case
does not require a transcendence theorem.
-/

noncomputable section
namespace Laguerre
open Finset Matrix Real
open scoped Classical

private theorem square_int_adjugate_bound (M : Matrix (Fin 8) (Fin 8) ℤ) {V : ℝ}
    (hV : 1 ≤ V) (hM : ∀ i j, |(M i j : ℝ)| ≤ V) (i j : Fin 8) :
    |(M.adjugate i j : ℝ)| ≤ (8 : ℕ).factorial * V^8 := by
  let C := M.updateRow j (Pi.single i 1)
  let R := C.map (Int.castRingHom ℝ)
  have hR (k l) : |R k l| ≤ V := by
    by_cases hk : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simpa [R, C] using hV
      · simpa [R, C, Pi.single_apply, hl] using zero_le_one.trans hV
    · simpa [R, C, Matrix.updateRow_ne hk] using hM k l
  have hh := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)) (A := R) hR
  rw [Matrix.adjugate_apply]
  change |(C.det : ℝ)| ≤ _
  rw [show (C.det : ℝ) = R.det from (Int.castRingHom ℝ).map_det C]
  simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using hh

/-- Clearing each row of an eight by eight rational matrix uses a
denominator at most `B^8` and gives integer entries at most `B^9`. -/
private theorem square_clear_rows (b : Matrix (Fin 8) (Fin 8) ℚ) {B : ℝ}
    (hB : 1 ≤ B) (hb : ∀ i j, rationalPolynomialHeight (b i j) ≤ B) :
    ∃ q : Fin 8 → ℕ, ∃ M : Matrix (Fin 8) (Fin 8) ℤ,
      (∀ i, 0 < q i ∧ (q i : ℝ) ≤ B^8) ∧
      (∀ i j, (M i j : ℚ) = (q i : ℚ) * b i j) ∧
      (∀ i j, |(M i j : ℝ)| ≤ B^9) := by
  let q : Fin 8 → ℕ := fun i => ∏ j, (b i j).den
  let M : Matrix (Fin 8) (Fin 8) ℤ :=
    fun i j => (b i j).num * (q i / (b i j).den : ℕ)
  have hq (i : Fin 8) : 0 < q i := Finset.prod_pos (fun j _ => (b i j).pos)
  have hqb (i : Fin 8) : (q i : ℝ) ≤ B^8 := by
    dsimp only [q]
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin 8, B := Finset.prod_le_prod (fun j _ => by positivity)
        (fun j _ => (le_max_right _ _).trans (hb i j))
      _ = B^8 := by simp
  have hscale (i j : Fin 8) : (M i j : ℚ) = (q i : ℚ) * b i j := by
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
  have hbabs (i j : Fin 8) : |(b i j : ℝ)| ≤ B := by
    have hden1 : (1 : ℝ) ≤ (b i j).den := by exact_mod_cast (b i j).pos
    have hden0 : (0 : ℝ) < (b i j).den := by exact_mod_cast (b i j).pos
    have hnum := (le_max_left _ _).trans (hb i j)
    rw [← Rat.num_div_den (b i j), Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_of_pos hden0]
    exact (div_le_self (abs_nonneg _) hden1).trans hnum
  refine ⟨q, M, fun i => ⟨hq i, hqb i⟩, hscale, ?_⟩
  intro i j
  have he : (M i j : ℝ) = (q i : ℝ) * (b i j : ℝ) := by exact_mod_cast hscale i j
  rw [he, abs_mul, Nat.abs_cast]
  calc
    _ ≤ B^8 * B := mul_le_mul (hqb i) (hbabs i j) (abs_nonneg _) (by positivity)
    _ = B^9 := by ring

/-- An invertible eight by eight rational matrix cannot map a vector
with one coordinate of magnitude at least one half into a vector whose
coordinates all have magnitude at most `1/(B^100)`. -/
theorem square_rational_matrix_small_forms_impossible
    (b : Matrix (Fin 8) (Fin 8) ℚ) (hb : LinearIndependent ℚ b)
    {B : ℝ} (hB : 4 ≤ B) (hheight : ∀ i j, rationalPolynomialHeight (b i j) ≤ B)
    (x : Fin 8 → ℝ) (hx : (1 : ℝ)/2 ≤ |x 0|)
    (hsmall : ∀ i, |∑ j, (b i j : ℝ) * x j| ≤ 1 / B^100) : False := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨q, M, hq, hscale, hM⟩ := square_clear_rows b hB1 hheight
  let MQ : Matrix (Fin 8) (Fin 8) ℚ := M.map (Int.castRingHom ℚ)
  let MR : Matrix (Fin 8) (Fin 8) ℝ := M.map (Int.castRingHom ℝ)
  have hmap : MQ = diagonal (fun i => (q i : ℚ)) * b := by
    ext i j
    simp only [diagonal_mul]
    exact hscale i j
  have hbd : b.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det b).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hb)).ne_zero
  have hmd : M.det ≠ 0 := by
    have hcast : MQ.det = (M.det : ℚ) := (Int.castRingHom ℚ).map_det M |>.symm
    have hh : MQ.det ≠ 0 := by
      rw [hmap, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hq i).1.ne')) hbd
    intro hz
    exact hh (by rw [hcast, hz, Int.cast_zero])
  have hdet : (1 : ℝ) ≤ |(M.det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hmd
  have hscaleR (i j : Fin 8) : MR i j = (q i : ℝ) * (b i j : ℝ) := by
    change (M i j : ℝ) = (q i : ℝ) * (b i j : ℝ)
    exact_mod_cast hscale i j
  have hform (i : Fin 8) : |(MR *ᵥ x) i| ≤ B^8 / B^100 := by
    change |∑ j, MR i j * x j| ≤ _
    simp_rw [hscaleR, mul_assoc]
    rw [← Finset.mul_sum, abs_mul, Nat.abs_cast]
    calc
      _ ≤ B^8 * (1 / B^100) :=
        mul_le_mul (hq i).2 (hsmall i) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hadj (i j : Fin 8) : |MR.adjugate i j| ≤ (8 : ℕ).factorial * B^72 := by
    have hh := square_int_adjugate_bound M (one_le_pow₀ hB1) hM i j
    have he : MR.adjugate i j = (M.adjugate i j : ℝ) := by
      exact congrFun (congrFun ((Int.castRingHom ℝ).map_adjugate M).symm i) j
    rw [he]
    simpa only [← pow_mul] using hh
  have hid : MR.adjugate *ᵥ (MR *ᵥ x) = (M.det : ℝ) • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have he : MR.det = (M.det : ℝ) := (Int.castRingHom ℝ).map_det M |>.symm
    rw [he]
  have hlower : (1 : ℝ)/2 ≤ |(MR.adjugate *ᵥ (MR *ᵥ x)) 0| := by
    rw [hid, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact hx.trans (le_mul_of_one_le_left (abs_nonneg _) hdet)
  have hupper : |(MR.adjugate *ᵥ (MR *ᵥ x)) 0| ≤
      8 * (8 : ℕ).factorial * B^80 / B^100 := by
    change |∑ i, MR.adjugate 0 i * (MR *ᵥ x) i| ≤ _
    calc
      _ ≤ ∑ i, |MR.adjugate 0 i * (MR *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 8, ((8 : ℕ).factorial * B^72) * (B^8 / B^100) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hadj 0 i) (hform i) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hnumb : (8 : ℝ) * (8 : ℕ).factorial / B^20 < 1/2 := by
    apply (div_lt_iff₀ (pow_pos hB0 20)).mpr
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hB 20
    norm_num at hp ⊢
    linarith
  have he : (8 : ℝ) * (8 : ℕ).factorial * B^80 / B^100 =
      8 * (8 : ℕ).factorial / B^20 := by
    rw [show (100 : ℕ) = 80 + 20 by norm_num, pow_add]
    field_simp
  rw [he] at hupper
  exact (not_lt_of_ge (hlower.trans hupper)) hnumb

/-- The full square eight-form simultaneous estimate holds with the
absolute coefficient `100`, by elementary rational linear algebra. -/
theorem square_eight_integer_logarithm_estimate
    (a : Fin 8 → ℕ) (ha : ∀ j, 0 < a j)
    (hind : LinearIndependent ℚ (fun j => Real.log (a j : ℝ)))
    (b : Fin 8 → Fin 8 → ℚ) (hb : LinearIndependent ℚ b)
    (A : Fin 8 → ℝ) (B : ℝ) (hA : ∀ j, 2 ≤ A j) (hB : 4 ≤ B)
    (hcoeff : ∀ i j, rationalPolynomialHeight (b i j) ≤ B) :
    let Ω := ∏ j, A j
    ∃ i : Fin 8,
      Real.exp (-((100 : ℝ) * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) <
        |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)| := by
  let Ω := ∏ j, A j
  change ∃ i : Fin 8,
    Real.exp (-((100 : ℝ) * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) <
      |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)|
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hΩ : (256 : ℝ) ≤ Ω := by
    calc
      (256 : ℝ) = ∏ _j : Fin 8, (2 : ℝ) := by norm_num
      _ ≤ Ω := Finset.prod_le_prod (fun j _ => by norm_num) (fun j _ => hA j)
  have hΩ0 : 0 < Ω := by linarith
  have hΩ1 : 1 ≤ Ω := by linarith
  have hlogΩ : 1 ≤ Real.log Ω :=
    (Real.le_log_iff_exp_le hΩ0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hroot : 1 ≤ (Ω * Real.log Ω)^(1/(8 : ℝ)) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogBΩ : Real.log B ≤ Real.log (B * Ω) :=
    Real.log_le_log hB0 (le_mul_of_one_le_right hB0.le hΩ1)
  have hbudget : 100 * Real.log B ≤
      100 * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω) := by
    exact mul_le_mul (by linarith) hlogBΩ hlogB (by positivity)
  have hexp : Real.exp (-(100 * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) ≤
      1 / B^100 := by
    calc
      _ ≤ Real.exp (-(100 * Real.log B)) := Real.exp_le_exp.mpr (neg_le_neg hbudget)
      _ = 1 / B^100 := by
        rw [Real.exp_neg, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hB0, one_div]
  have hane : a 0 ≠ 1 := by
    intro he
    exact (hind.ne_zero 0) (by simp only [he, Nat.cast_one, Real.log_one])
  have ha2 : 2 ≤ a 0 := by have := ha 0; omega
  have hx : (1 : ℝ)/2 ≤ |Real.log (a 0 : ℝ)| := by
    have hlo : Real.log 2 ≤ Real.log (a 0 : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast ha2)
    have hpos : 0 ≤ Real.log (a 0 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ a 0 by omega))
    rw [abs_of_nonneg hpos]
    linarith [Real.log_two_gt_d9]
  by_contra! hsmall
  exact square_rational_matrix_small_forms_impossible b hb hB hcoeff
    (fun j => Real.log (a j : ℝ)) hx (fun i => (hsmall i).trans hexp)

/-- Only ranks strictly larger than the number of forms retain a
transcendence obligation. This definition states that remaining
obligation and does not assume it globally. -/
def NonsquareEightIntegerLogarithmEstimate (K : ℝ) : Prop :=
  ∀ r : ℕ, 9 ≤ r → r ≤ 33 →
    ∀ a : Fin r → ℕ, (∀ j, 0 < a j) →
      LinearIndependent ℚ (fun j => Real.log (a j : ℝ)) →
    ∀ b : Fin 8 → Fin r → ℚ, LinearIndependent ℚ b →
    ∀ A : Fin r → ℝ, ∀ B : ℝ, (∀ j, 2 ≤ A j) → 4 ≤ B →
      (∀ j, Real.log (a j : ℝ) ≤ A j) →
      (∀ i j, rationalPolynomialHeight (b i j) ≤ B) →
      let Ω := ∏ j, A j
      ∃ i : Fin 8,
        Real.exp (-(K * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) <
          |∑ j, (b i j : ℝ) * Real.log (a j : ℝ)|

/-- Adding the proved square case enlarges the coefficient only by a
fixed maximum and supplies the entire bounded-rank interface. -/
theorem boundedRankEight_of_nonsquare {K : ℝ}
    (h : NonsquareEightIntegerLogarithmEstimate K) :
    BoundedRankEightIntegerLogarithmEstimate (max 100 K) := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  let Ω := ∏ j, A j
  have hΩ : 1 ≤ Ω := Finset.one_le_prod (fun j _ => by linarith [hA j])
  have hΩlog : 0 ≤ Ω * Real.log Ω :=
    mul_nonneg (by linarith) (Real.log_nonneg hΩ)
  have hBΩ : 0 ≤ Real.log (B * Ω) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hΩ)
  have hmono {C D : ℝ} (hCD : C ≤ D) :
      Real.exp (-(D * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) ≤
      Real.exp (-(C * (Ω * Real.log Ω)^(1/(8 : ℝ)) * Real.log (B * Ω))) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hΩlog _)) hBΩ))
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    obtain ⟨i, hi⟩ := square_eight_integer_logarithm_estimate a ha hind b hb A B hA hB hcoeff
    exact ⟨i, (hmono (le_max_left 100 K)).trans_lt hi⟩
  · obtain ⟨i, hi⟩ := h r (by omega) h33 a ha hind b hb A B hA hB hheight hcoeff
    exact ⟨i, (hmono (le_max_right 100 K)).trans_lt hi⟩

/-- The actual nearby-node basis has rank at least nine, so its weighted
estimate follows directly from the nonsquare input with the original
coefficient. The elementary square-case fallback is unnecessary here. -/
theorem weightedNearbyPowerEstimate_of_nonsquare
    {K : ℝ} (hK : 0 < K) (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    WeightedNearbyPowerEstimate := by
  refine ⟨132 * 64000^8 * K^8, by positivity, ?_⟩
  intro n s H hn hs hL hH hHL W
  obtain ⟨D, hrnine⟩ := W.exists_simultaneousData_rank_nine hn hs hL hHL
  let a : Fin D.rank → ℕ := fun j => W.logBase (D.basisIndex j)
  let A : Fin D.rank → ℝ := fun j => W.logHeightCap (D.basisIndex j)
  let B : ℝ := nearbyCoefficientHeight n s
  have ha (j : Fin D.rank) : 0 < a j := W.logBase_pos hs (D.basisIndex j)
  have hA (j : Fin D.rank) : 2 ≤ A j := W.logHeightCap_ge_two hn hs hL hH _
  have hheight (j : Fin D.rank) : Real.log (a j : ℝ) ≤ A j :=
    W.logBase_le_heightCap hn hs hL _
  have hB : 4 ≤ B := nearbyCoefficientHeight_ge_four hn hs hL
  have hcoeff (i : Fin 8) (j : Fin D.rank) :
      rationalPolynomialHeight (D.coefficient i j) ≤ B :=
    D.coefficient_height_uniform hn hs hL i j
  obtain ⟨i, hi⟩ := hSL D.rank hrnine D.rank_upper a ha
    D.basis_independent D.coefficient D.coefficient_independent A B hA hB hheight hcoeff
  change Real.exp (-(K * (D.omega * Real.log D.omega)^(1/(8 : ℝ)) *
    Real.log (B * D.omega))) <
      |∑ j, (D.coefficient i j : ℝ) * Real.log (W.logBase (D.basisIndex j))| at hi
  rw [← D.represents i] at hi
  have hraw := hi.trans_le (W.logForm_small hs i).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog := Real.log_lt_log (Real.exp_pos _) hraw
  rw [Real.log_exp, Real.log_div hn0.ne' hs0.ne'] at hlog
  have hΩ : 1 ≤ D.omega := D.omega_ge_one hn hs hL hH
  have hlower : Real.log s - Real.log n ≤ K *
      (D.omega * Real.log D.omega)^(1/(8 : ℝ)) * Real.log (B * D.omega) := by
    linarith only [hlog]
  obtain ⟨hu, hLs, -, -⟩ := nearby_log_height_domain hn hs hL
  have hT : 0 ≤ Real.log ((n : ℝ) * Real.log s) := Real.log_nonneg (by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [hn1, hLs])
  exact simultaneous_eight_weighted_inequality (by linarith)
    hT hΩ (by linarith) hL
    (D.omega_weighted_bound hn hs hL hH) (D.log_omega_bound hn hs hL hH hHL)
    (D.log_height_omega_bound hn hs hL hH hHL) hlower


end Laguerre
