import Laguerre.HermiteBranchDisk

/-!
# Uniform polynomial bounds on the Hermite disk

A coefficient estimate from the exact scaled recurrence gives a numerical
bound for every actual branch on its common disk. The bound is deliberately
coarse; its logarithm has order `n log n`, which is sufficient for polynomial
composition bounds in the integral-jet argument.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex
open scoped NNReal

theorem hermiteScaling_coeff_norm_le {v : ℂ} (hv : ‖v‖ ≤ 1) (n k : ℕ) :
    ‖(hermiteScaling n v).coeff k‖ ≤ (n.factorial:ℝ)*2^n := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    simp only [hermiteScaling_zero_degree, coeff_one, Nat.factorial_zero, Nat.cast_one,
      pow_zero, mul_one]
    split_ifs <;> norm_num
  | one =>
    simp only [hermiteScaling_one_degree, coeff_X, Nat.factorial_one, Nat.cast_one,
      pow_one, one_mul]
    split_ifs <;> norm_num
  | more n ih ih' =>
    have hX (m : ℕ) (h : ∀ j, ‖(hermiteScaling m v).coeff j‖ ≤ (m.factorial:ℝ)*2^m) :
        ‖(X * hermiteScaling m v).coeff k‖ ≤ (m.factorial:ℝ)*2^m := by
      cases k with
      | zero => simp only [coeff_X_mul_zero, norm_zero]; positivity
      | succ k => simpa only [coeff_X_mul] using h k
    have he : hermiteScaling (n+2) v =
        X * hermiteScaling (n+1) v + C ((n+1:ℕ)*v) * hermiteScaling (n+1) v +
        C ((n+1:ℕ):ℂ) * hermiteScaling n v -
        C ((n+1:ℕ):ℂ) * (C v * (X * hermiteScaling n v)) := by
      rw [hermiteScaling_add_two]
      ring
    have hX₁ := hX (n+1) ih'
    have hX₀ := hX n ih
    have h₂ : ‖((n+1:ℕ):ℂ)*v*(hermiteScaling (n+1) v).coeff k‖ ≤
        ((n+1:ℕ):ℝ)*(((n+1).factorial:ℝ)*2^(n+1)) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ ((n+1:ℕ):ℝ)*1*(((n+1).factorial:ℝ)*2^(n+1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) (ih' k)
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₃ : ‖((n+1:ℕ):ℂ)*(hermiteScaling n v).coeff k‖ ≤
        ((n+1:ℕ):ℝ)*((n.factorial:ℝ)*2^n) := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (ih k) (by positivity)
    have h₄ : ‖((n+1:ℕ):ℂ)*(v*(X*hermiteScaling n v).coeff k)‖ ≤
        ((n+1:ℕ):ℝ)*((n.factorial:ℝ)*2^n) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul hv hX₀ (norm_nonneg _) zero_le_one)
        (by positivity)
    rw [he, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_C_mul, coeff_C_mul]
    calc
      _ ≤ ‖(X * hermiteScaling (n+1) v).coeff k‖ +
          ‖((n+1:ℕ):ℂ)*v*(hermiteScaling (n+1) v).coeff k‖ +
          ‖((n+1:ℕ):ℂ)*(hermiteScaling n v).coeff k‖ +
          ‖((n+1:ℕ):ℂ)*(v*(X * hermiteScaling n v).coeff k)‖ := by
        exact (norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ ((n+1).factorial:ℝ)*2^(n+1) +
          ((n+1:ℕ):ℝ)*(((n+1).factorial:ℝ)*2^(n+1)) +
          ((n+1:ℕ):ℝ)*((n.factorial:ℝ)*2^n) +
          ((n+1:ℕ):ℝ)*((n.factorial:ℝ)*2^n) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          add_le_add (add_le_add (add_le_add hX₁ h₂) h₃) h₄
      _ ≤ ((n+2).factorial:ℝ)*2^(n+2) := by
        have hh : 2*((n:ℝ)+3) ≤ 4*((n:ℝ)+2) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hb := mul_le_mul_of_nonneg_right hh
          (show 0 ≤ ((n:ℝ)+1)*((n.factorial:ℝ)*2^n) by positivity)
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          pow_succ]
        nlinarith only [hb]

/-- A bound for every root, uniform over the closed unit parameter disk. -/
theorem hermiteScaling_root_norm_lt {n : ℕ} {v z : ℂ} (hv : ‖v‖ ≤ 1)
    (hz : (hermiteScaling n v).IsRoot z) :
    ‖z‖ < (n.factorial:ℝ)*2^n+1 := by
  have h := hz.norm_lt_cauchyBound (hermiteScaling_monic_degree n v).monic.ne_zero
  let B : ℝ≥0 := ⟨(n.factorial:ℝ)*2^n, by positivity⟩
  have hsup : (Finset.range (hermiteScaling n v).natDegree).sup
      (fun k => ‖(hermiteScaling n v).coeff k‖₊) ≤ B := by
    apply Finset.sup_le
    intro k hk
    exact hermiteScaling_coeff_norm_le hv n k
  have hbound : (hermiteScaling n v).cauchyBound ≤ B+1 := by
    simpa only [Polynomial.cauchyBound,
      (hermiteScaling_monic_degree n v).monic.leadingCoeff, nnnorm_one, div_one] using
        add_le_add hsup (le_refl (1:ℝ≥0))
  exact h.trans_le hbound

/-- A convenient power-of-degree bound for polynomial compositions. -/
theorem hermiteScaling_root_norm_lt_power {n : ℕ} (hn : 2 ≤ n) {v z : ℂ}
    (hv : ‖v‖ ≤ 1) (hz : (hermiteScaling n v).IsRoot z) :
    ‖z‖ < (n:ℝ)^(2*n+1) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have htwo : (2:ℝ)^n ≤ (n:ℝ)^n := pow_le_pow_left₀ (by norm_num) hn' n
  have hmul := mul_le_mul hfac htwo (by positivity : 0 ≤ (2:ℝ)^n)
    (by positivity : 0 ≤ (n:ℝ)^n)
  have hpow : (1:ℝ) ≤ (n:ℝ)^(2*n) := one_le_pow₀ (by linarith)
  have hcoef : (n.factorial:ℝ)*2^n ≤ (n:ℝ)^(2*n) := by
    simpa only [←pow_add, two_mul] using hmul
  apply (hermiteScaling_root_norm_lt hv hz).trans_le
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (n:ℝ)^(2*n))]

/-- The disk required by the odd-part Cauchy estimate lies strictly
inside the proved common branch disk. -/
theorem oddPartRadius_lt_hermite_disk {n : ℕ} (hn : 2 ≤ n) :
    Interpolation.oddPartRadius n < 1/((n:ℝ)+1) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold Interpolation.oddPartRadius
  rw [one_div]
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  nlinarith

end Laguerre
