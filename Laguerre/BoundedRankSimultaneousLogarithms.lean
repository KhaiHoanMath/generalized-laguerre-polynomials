import Laguerre.NearbyLoxtonReduction

/-!
# The bounded-rank simultaneous estimate sufficient for nearby nodes

Only eight forms, between eight and thirty-three independent positive
integer bases, and one arbitrary positive absolute coefficient are
needed. The existing universal rational Loxton interface is stronger
than this statement. The reduction below is proved; the bounded-rank
lower bound is retained as an explicit hypothesis.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- A simultaneous lower bound restricted to the ranks, positive integer
bases, and eight independent forms used in the nearby-node argument.
The height variables are logarithmic heights. This is a proposition
whose proof remains an explicit mathematical input. -/
def BoundedRankEightIntegerLogarithmEstimate (K : ℝ) : Prop :=
  ∀ r : ℕ, 8 ≤ r → r ≤ 33 →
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

/-- The literal universal Loxton estimate supplies the bounded-rank
version with one fixed coefficient. -/
theorem SimultaneousRationalLogarithmLowerBound.boundedRankEight
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    BoundedRankEightIntegerLogarithmEstimate ((528 : ℝ)^6600) := by
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  let α : Fin r → ℚ := fun j => a j
  let E : Fin r → ℝ := fun j => Real.exp (A j)
  have hα (j : Fin r) : 0 < α j := by dsimp [α]; exact_mod_cast ha j
  have hαind : LinearIndependent ℚ (fun j => Real.log (α j : ℝ)) := by
    simpa only [α, Rat.cast_natCast] using hind
  have hE (j : Fin r) : 4 ≤ E j := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_two]
    exact h2.trans (Real.exp_le_exp.mpr (hA j))
  have hαheight (j : Fin r) : rationalPolynomialHeight (α j) ≤ E j := by
    change rationalPolynomialHeight (a j : ℚ) ≤ Real.exp (A j)
    rw [rationalPolynomialHeight_natCast _ (ha j)]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast ha j)).mp (hheight j)
  obtain ⟨i, hi⟩ := hSL r 8 (by omega) (by norm_num)
    α hα hαind b hb E B hE hB hαheight hcoeff
  simp only [E, Real.log_exp, α, Rat.cast_natCast] at hi
  refine ⟨i, ?_⟩
  let Ω := ∏ j, A j
  have hΩ : 1 ≤ Ω := Finset.one_le_prod (fun j _ => by linarith [hA j])
  have hΩlog : 0 ≤ Ω * Real.log Ω :=
    mul_nonneg (by linarith) (Real.log_nonneg hΩ)
  have hBΩ : 0 ≤ Real.log (B * Ω) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hΩ)
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (loxton_rank_constant_le h33)
      (Real.rpow_nonneg hΩlog (1/(8 : ℝ)))) hBΩ
  exact (Real.exp_le_exp.mpr (neg_le_neg hscale)).trans_lt hi

/-- All arithmetic and numerical steps only need the restricted
bounded-rank estimate, with an arbitrary fixed positive coefficient. -/
theorem weightedNearbyPowerEstimate_of_bounded_rank_eight
    {K : ℝ} (hK : 0 < K) (hSL : BoundedRankEightIntegerLogarithmEstimate K) :
    WeightedNearbyPowerEstimate := by
  refine ⟨132 * 64000^8 * K^8, by positivity, ?_⟩
  intro n s H hn hs hL hH hHL W
  obtain ⟨D⟩ := W.exists_simultaneousData hn hs hL hHL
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
  obtain ⟨i, hi⟩ := hSL D.rank D.rank_lower D.rank_upper a ha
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
