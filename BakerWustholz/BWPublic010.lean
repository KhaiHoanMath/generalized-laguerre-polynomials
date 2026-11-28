/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic009
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.num19_int_JP_lo -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Real

/-! ### Elementary bounds on `ξ = pxi r = 1 - 0.536/r` and on `exp (-0.536)`.

These are the pure real-arithmetic inputs to the §19 integer-step numerics
(`0 ≤ j ≤ r-2`, `J ≤ 50 log(2rd)`), specialised to the constant `16.05` used by
the `extrap_int_h1` consumer. -/

private lemma bwLocal470_pxi_pos_lo {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  rw [pxi, sub_pos]
  have h : 0.536 / (r:ℝ) ≤ 0.536/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrR
  linarith

private lemma bwLocal470_pxi_le_one_lo (r : ℕ) : pxi r ≤ 1 := by
  rw [pxi]
  have h : (0:ℝ) ≤ 0.536 / (r:ℝ) := by positivity
  linarith

private lemma bwLocal470_exp_neg_536_ge_lo : (0.5847 : ℝ) ≤ Real.exp (-0.536) := by
  have h := Real.exp_bound (x := (-0.536:ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

private lemma bwLocal470_pxi_mono_lo {r r₀ : ℕ} (h : r₀ ≤ r) (hr₀ : 1 ≤ r₀) : pxi r₀ ≤ pxi r := by
  rw [pxi, pxi]
  have h1 : (0:ℝ) < r₀ := by exact_mod_cast (by omega : 0 < r₀)
  have h3 : (r₀:ℝ) ≤ r := by exact_mod_cast h
  have : 0.536 / (r:ℝ) ≤ 0.536 / (r₀:ℝ) := div_le_div_of_nonneg_left (by norm_num) h1 h3
  linarith

private lemma bwLocal470_pxi_pow_pred_lower_lo {r : ℕ} (hr : 2 ≤ r) : Real.exp (-0.536) ≤ pxi r ^ (r - 1) := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hrne : (r:ℝ) ≠ 0 := ne_of_gt hrpos
  have hx0 : 0 < pxi r := bwLocal470_pxi_pos_lo hr
  have h1 : (0:ℝ) < 1 - 0.536/(r:ℝ) := by
    rw [sub_pos, div_lt_one hrpos]; linarith
  have h2 : Real.log ((1 - 0.536/(r:ℝ))⁻¹) ≤ (1 - 0.536/(r:ℝ))⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_inv] at h2
  have h3 : (1 - 0.536/(r:ℝ))⁻¹ - 1 = 0.536/((r:ℝ) - 0.536) := by
    have hne : (1 - 0.536/(r:ℝ)) ≠ 0 := ne_of_gt h1
    have hne2 : ((r:ℝ) - 0.536) ≠ 0 := by apply ne_of_gt; linarith
    field_simp
    ring
  rw [h3] at h2
  have h4 : (1 - 0.536/(r:ℝ)) = pxi r := by simp [pxi]
  rw [h4] at h2
  have hrk : (0:ℝ) < (r:ℝ) - 0.536 := by linarith
  have hfac : (0:ℝ) ≤ ((r-1:ℕ):ℝ) := by positivity
  have hr1c : ((r-1:ℕ):ℝ) = (r:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hle : ((r-1:ℕ):ℝ) * (0.536/((r:ℝ) - 0.536)) ≤ 0.536 := by
    rw [hr1c, ← mul_div_assoc, div_le_iff₀ hrk]
    nlinarith
  have h5 : ((r-1:ℕ):ℝ) * (-Real.log (pxi r)) ≤ 0.536 :=
    le_trans (mul_le_mul_of_nonneg_left h2 hfac) hle
  have hp : 0 < pxi r ^ (r-1) := pow_pos hx0 _
  rw [← Real.log_le_log_iff (Real.exp_pos _) hp, Real.log_exp, Real.log_pow]
  linarith

private lemma bwLocal470_two_pxi_pow_r_ge_one_lo {r : ℕ} (hr : 2 ≤ r) : 1 ≤ 2 * pxi r ^ r := by
  have hx0 : 0 < pxi r := bwLocal470_pxi_pos_lo hr
  rcases lt_or_ge r 5 with h5 | h5
  · interval_cases r <;> norm_num [pxi]
  · have hlow : Real.exp (-0.536) ≤ pxi r ^ (r-1) := bwLocal470_pxi_pow_pred_lower_lo hr
    have he : (0.5847:ℝ) ≤ pxi r ^ (r-1) := le_trans bwLocal470_exp_neg_536_ge_lo hlow
    have hx5 : (1 - 0.536/5 : ℝ) ≤ pxi r := by
      rw [pxi]
      have hrR : (5:ℝ) ≤ (r:ℝ) := by exact_mod_cast h5
      have : 0.536/(r:ℝ) ≤ 0.536/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrR
      linarith
    have hmul : pxi r ^ (r-1) * pxi r = pxi r ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h1 : (0.5847:ℝ) * (1 - 0.536/5) ≤ pxi r ^ r := by
      rw [← hmul]
      exact mul_le_mul he hx5 (by norm_num) (le_of_lt (pow_pos hx0 _))
    nlinarith [h1]

/-- The key numeric inequality for `0 ≤ j ≤ 5`: `2^j (16.05 ξ^j - 9.30) ≥ 4.99`,
by a finite check at the minimal admissible `r = j + 2`. -/
private lemma bwLocal470_pxi_mul_two_pow_lower_small {r j : ℕ} (_hr : 2 ≤ r) (hj : j ≤ 5) (hjr : j + 2 ≤ r) :
    4.99 ≤ 16.05 * (2 * pxi r) ^ j - 9.30 * (2:ℝ)^j := by
  have hx2 : (0:ℝ) ≤ pxi (j+2) := le_of_lt (bwLocal470_pxi_pos_lo (by omega))
  have hmono : pxi (j+2) ≤ pxi r := bwLocal470_pxi_mono_lo hjr (by omega)
  have hpj : pxi (j+2) ^ j ≤ pxi r ^ j := pow_le_pow_left₀ hx2 hmono j
  have h2j : (0:ℝ) ≤ (2:ℝ)^j := by positivity
  have hstep : (2:ℝ)^j * (16.05 * pxi (j+2)^j - 9.30) ≤ (2:ℝ)^j * (16.05 * pxi r ^ j - 9.30) :=
    mul_le_mul_of_nonneg_left (by linarith) h2j
  have hkey : 4.99 ≤ (2:ℝ)^j * (16.05 * pxi (j+2)^j - 9.30) := by
    interval_cases j <;> norm_num [pxi]
  have hfin : (2:ℝ)^j * (16.05 * pxi r ^ j - 9.30) = 16.05 * (2 * pxi r) ^ j - 9.30 * (2:ℝ)^j := by
    rw [mul_pow]; ring
  rw [hfin] at hstep
  linarith

/-- The key numeric inequality for `j ≥ 6`: `2^j (16.05 ξ^j - 9.30) ≥ 4.99`, using
`ξ^j ≥ ξ^{r-1} ≥ e^{-0.536} ≥ 0.5847` and `2^j ≥ 64`. -/
private lemma bwLocal470_pxi_mul_two_pow_lower_big {r j : ℕ} (hr : 2 ≤ r) (hj : 6 ≤ j) (hjr : j + 2 ≤ r) :
    4.99 ≤ 16.05 * (2 * pxi r) ^ j - 9.30 * (2:ℝ)^j := by
  have hx0 : 0 < pxi r := bwLocal470_pxi_pos_lo hr
  have hx1 : pxi r ≤ 1 := bwLocal470_pxi_le_one_lo r
  have hjr' : j ≤ r - 2 := by omega
  have hp : pxi r ^ (r-2) ≤ pxi r ^ j := pow_le_pow_of_le_one (le_of_lt hx0) hx1 hjr'
  have hp2 : pxi r ^ (r-1) ≤ pxi r ^ (r-2) := pow_le_pow_of_le_one (le_of_lt hx0) hx1 (by omega)
  have hlow : Real.exp (-0.536) ≤ pxi r ^ (r-1) := bwLocal470_pxi_pow_pred_lower_lo hr
  have he : (0.5847:ℝ) ≤ pxi r ^ j := by
    have h1 : (0.5847:ℝ) ≤ pxi r ^ (r-1) := le_trans bwLocal470_exp_neg_536_ge_lo hlow
    linarith
  have h2j : (64:ℝ) ≤ (2:ℝ)^j := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj
    norm_num at h
    linarith [h]
  have hc : (0:ℝ) ≤ 16.05 * pxi r ^ j - 9.30 := by linarith
  have hkey : 64 * 0.084 ≤ (2:ℝ)^j * (16.05 * pxi r ^ j - 9.30) := by
    calc 64 * 0.084 ≤ 64 * (16.05 * pxi r ^ j - 9.30) := by linarith
      _ ≤ (2:ℝ)^j * (16.05 * pxi r ^ j - 9.30) := mul_le_mul_of_nonneg_right h2j hc
  have hfin : (2:ℝ)^j * (16.05 * pxi r ^ j - 9.30) = 16.05 * (2 * pxi r) ^ j - 9.30 * (2:ℝ)^j := by
    rw [mul_pow]; ring
  rw [hfin] at hkey
  linarith

theorem num19_int_JP_lo {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J : ℝ) ≤ 50 * Real.log (2 * r * d)) (j : ℕ) (hj : j + 2 ≤ r) :
    0.735 * pxi r ^ (j + 1 + r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * d) +
      9.30 * (2 : ℝ) ^ j * ((2 * pxi r ^ r)⁻¹) ^ J - 16.05 * (2 * pxi r) ^ j ≤ -1 := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hx0 : 0 < pxi r := bwLocal470_pxi_pos_lo hr
  have hx1 : pxi r ≤ 1 := bwLocal470_pxi_le_one_lo r
  have hLpos : 0 < Real.log (2 * r * d) := by
    apply Real.log_pos
    nlinarith [hrR, hdR]
  have hcJ : 0.044 * (J:ℝ) / Real.log (2 * r * d) ≤ 2.2 := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hJ]
  have hT1 : 0.735 * pxi r ^ (j + 1 + r * J) ≤ 0.735 := by
    have h := pow_le_one₀ (le_of_lt hx0) hx1 (n := j + 1 + r*J)
    nlinarith [h]
  have hT4 : 9.30 * (2:ℝ)^j * ((2 * pxi r ^ r)⁻¹)^J ≤ 9.30 * (2:ℝ)^j := by
    have hb : 1 ≤ 2 * pxi r ^ r := bwLocal470_two_pxi_pow_r_ge_one_lo hr
    have hbin : ((2 * pxi r ^ r)⁻¹)^J ≤ 1 := by
      rw [inv_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hb)
    have h930 : (0:ℝ) ≤ 9.30 * (2:ℝ)^j := by positivity
    calc 9.30 * (2:ℝ)^j * ((2*pxi r^r)⁻¹)^J ≤ 9.30 * (2:ℝ)^j * 1 :=
          mul_le_mul_of_nonneg_left hbin h930
      _ = 9.30 * (2:ℝ)^j := by ring
  have hkey : 4.99 ≤ 16.05 * (2 * pxi r) ^ j - 9.30 * (2:ℝ)^j := by
    rcases lt_or_ge j 6 with h6 | h6
    · exact bwLocal470_pxi_mul_two_pow_lower_small hr (by omega) hj
    · exact bwLocal470_pxi_mul_two_pow_lower_big hr h6 hj
  linarith [hT1, hcJ, hT4, hkey]

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_xi -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Work.BW.num_xi` (BW §19–20 decimals for `ξ = 1 - 0.536/r`)

BW's reference: A. Baker, G. Wüstholz, *Logarithmic forms and group varieties*, J. reine
angew. Math. 442 (1993), 19–62, §19–20 (pp. 54–59).

The five facts recorded in `num_xi` bound `ξ = 1 - 0.536/r` (`pxi r`) and `b = 2ξ^r`.
All are pure real arithmetic. The two genuinely analytic ingredients are

* `num_xi_aux_step`, the compound-interest monotonicity `(1 - a/n)^n ≤ (1 - a/(n+1))^{n+1}`
  (`0 < a ≤ 1`, `n ≥ 2`), proved from Bernoulli's inequality — it shows that
  `n ↦ (1 - 0.536/n)^n` is increasing, so `ξ^r ≥ 0.732² = 0.535824 ≥ 0.535` (statements
  `0.535 ≤ ξ^r`, `2ξ^r ≥ 1.07` and, via inversion, `ξ^{-r} ≤ 1.87`);
* the one-sided `log(1-t)` bounds `-t/(1-t) ≤ log(1-t) ≤ -t` (`t < 1`) together with the
  third-order Taylor bound `e^x ≥ 1 + x + x²/2`, which give `ξ^{r-1} ≤ 0.732` and
  `ξ^j ≥ e^{-0.536}` for `j ≤ r-1`.
-/

namespace Work.BW

/-- **Step of the compound-interest monotonicity.** For `0 < a ≤ 1` and `n ≥ 2`,
`(1 - a/n)^n ≤ (1 - a/(n+1))^{n+1}`. Proved from Bernoulli's inequality: write `X = 1 - a/n`,
`Y = X + d` with `d = a/(n(n+1))`, so that `X + (n+1)d = 1`; then
`Y^{n+1} = X^n (1 + d/X)^n (X+d) ≥ X^n (1 + n d/X)(X+d) = X^n (X + (n+1)d) = X^n`. -/
theorem num_xi_aux_step {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    (1 - a / (n:ℝ)) ^ n ≤ (1 - a / ((n:ℝ)+1)) ^ (n+1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have han_lt : a / (n:ℝ) < 1 := by rw [div_lt_one hn0]; linarith
  set X := 1 - a/(n:ℝ) with hXdef
  have hXpos : 0 < X := by rw [hXdef]; linarith
  set d := a/((n:ℝ)*((n:ℝ)+1)) with hddef
  have hdpos : 0 < d := by rw [hddef]; exact div_pos ha0 (by positivity)
  have hnne : (n:ℝ) ≠ 0 := ne_of_gt hn0
  have hYeq : 1 - a/((n:ℝ)+1) = X + d := by rw [hXdef, hddef]; field_simp; ring
  have hXd1 : X + d + (n:ℝ)*d = 1 := by rw [hXdef, hddef]; field_simp; ring
  have hBern : (1 + (n:ℝ) * (d/X)) ≤ (1 + d/X)^n :=
    one_add_mul_le_pow (by have : 0 < d/X := div_pos hdpos hXpos; linarith) n
  have hXne : X ≠ 0 := ne_of_gt hXpos
  have hpow : (X + d)^n = X^n * (1 + d/X)^n := by
    have hrw : X + d = X * (1 + d/X) := by
      rw [mul_add, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ d hXne]
    rw [hrw, mul_pow]
  have hA : X^n * (1 + (n:ℝ)*(d/X)) ≤ X^n * (1 + d/X)^n :=
    mul_le_mul_of_nonneg_left hBern (pow_nonneg (le_of_lt hXpos) n)
  have hratio1 : 1 ≤ (X+d)/X := by rw [le_div_iff₀ hXpos]; linarith
  have hprod : 1 ≤ (1 + (n:ℝ)*(d/X))*(X+d) := by
    have he : (1 + (n:ℝ)*(d/X))*(X+d) = (X+d) + (n:ℝ)*d*((X+d)/X) := by field_simp
    rw [he]
    have hextra : 0 ≤ (n:ℝ)*d*((X+d)/X - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (le_of_lt hdpos)) (by linarith)
    nlinarith [hXd1]
  have hmain1 : X^n ≤ X^n * ((1 + (n:ℝ)*(d/X))*(X+d)) := by
    nth_rewrite 1 [show X^n = X^n * 1 by ring]
    exact mul_le_mul_of_nonneg_left hprod (pow_nonneg (le_of_lt hXpos) n)
  have hmain2 : X^n * ((1 + (n:ℝ)*(d/X))*(X+d)) ≤ (X+d)^(n+1) := by
    rw [pow_succ, hpow]
    have h2 : (X^n * (1 + (n:ℝ)*(d/X))) * (X+d) ≤ (X^n * (1 + d/X)^n) * (X+d) :=
      mul_le_mul_of_nonneg_right hA (by linarith [hdpos, hXpos])
    rwa [mul_assoc] at h2
  rw [hYeq]
  linarith [hmain1, hmain2]

/-- `log(1-t) ≥ -t/(1-t)` for `t < 1`, from `log x ≤ x - 1` at `x = (1-t)⁻¹`. -/
theorem num_xi_aux_log_lower {t : ℝ} (ht1 : t < 1) :
    -(t / (1 - t)) ≤ Real.log (1 - t) := by
  have h1 : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  linarith

/-- `log(1-t) ≤ -t` for `t < 1`, from `log x ≤ x - 1` at `x = 1-t`. -/
theorem num_xi_aux_log_upper {t : ℝ} (ht1 : t < 1) : Real.log (1 - t) ≤ -t := by
  have h1 : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos h1
  linarith

/-- `exp(-2·0.536/3) ≤ 0.732`, via the third-order Taylor lower bound `e^x ≥ 1 + x + x²/2`. -/
theorem num_xi_aux_exp_bound : Real.exp (-(2*0.536/3)) ≤ 0.732 := by
  have hsum : (1.37:ℝ) ≤ Real.exp (2*0.536/3) := by
    have hx : (0:ℝ) ≤ 2*0.536/3 := by norm_num
    have h := Real.sum_le_exp_of_nonneg hx 3
    have hval : (∑ i ∈ Finset.range 3, (2*0.536/3)^i/(i.factorial:ℝ))
        = 1 + 2*0.536/3 + (2*0.536/3)^2/2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
    rw [hval] at h
    nlinarith [h]
  rw [Real.exp_neg]
  have hinv : (Real.exp (2*0.536/3))⁻¹ ≤ (1.37:ℝ)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hsum
  have hnum : (1.37:ℝ)⁻¹ ≤ 0.732 := by norm_num
  linarith

/-- BW §19–20 facts about `ξ = 1 − 0·536/r` and `b = 2ξ^r`: `ξ^{-r} ≤ 1·87` (p. 58), `ξ^r ≥ 0·535` (p. 57), `ξ^{r-1} ≤ 0·732` (p. 56), `ξ^j ≥ e^{-0·536}` for `j ≤ r−1` (p. 54–55), `b ≥ 1·07` (p. 59). -/
theorem num_xi {r : ℕ} (hr : 2 ≤ r) :
    pxi r ^ (-(r : ℤ)) ≤ 1.87 ∧ 0.535 ≤ pxi r ^ r ∧ pxi r ^ (r - 1) ≤ 0.732 ∧
      (∀ j, j ≤ r - 1 → Real.exp (-0.536) ≤ pxi r ^ j) ∧ 1.07 ≤ 2 * pxi r ^ r := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h1n : 1 ≤ r := by omega
  have hxir : pxi r = 1 - (0.536:ℝ)/r := rfl
  have hxi_pos : 0 < pxi r := by
    rw [hxir]
    have : (0.536:ℝ)/r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hxi_le1 : pxi r ≤ 1 := by
    rw [hxir]
    have : (0:ℝ) ≤ (0.536:ℝ)/r := by positivity
    linarith
  have hxi_nonneg : 0 ≤ pxi r := le_of_lt hxi_pos
  -- (2)  `0.535 ≤ ξ^r`:  the sequence `n ↦ (1 - 0.536/n)^n` (n ≥ 2) is increasing,
  -- its minimum being attained at `n = 2`, where it equals `0.732² = 0.535824 ≥ 0.535`.
  have hmono : (1 - (0.536:ℝ)/2)^2 ≤ (1 - (0.536:ℝ)/r)^r := by
    refine Nat.le_induction (m := 2)
      (P := fun n _ => (1 - (0.536:ℝ)/2)^2 ≤ (1 - (0.536:ℝ)/n)^n)
      (le_refl _) (fun n hn ih => le_trans ih (by
        have h := num_xi_aux_step (a := 0.536) (by norm_num) (by norm_num) (n := n) hn
        simpa [Nat.cast_add, Nat.cast_one] using h)) r hr
  have h2 : 0.535 ≤ pxi r ^ r := by
    rw [hxir]
    have hbase : (0.535:ℝ) ≤ (1 - 0.536/2)^2 := by norm_num
    linarith
  -- (3)  `ξ^{r-1} ≤ 0.732`:  `r = 2` is an equality; for `r ≥ 3`,
  -- `ξ^{r-1} = e^{(r-1)log ξ} ≤ e^{-(r-1)0.536/r} ≤ e^{-2·0.536/3} ≤ 0.732`.
  have h3 : pxi r ^ (r - 1) ≤ 0.732 := by
    rcases eq_or_lt_of_le hr with h | h
    · subst h; norm_num [pxi]
    · have hr3 : (3:ℝ) ≤ r := by exact_mod_cast h
      have hlog : Real.log (pxi r) ≤ -(0.536/r) := by
        rw [hxir]
        exact num_xi_aux_log_upper (by rw [div_lt_one hr0]; linarith)
      have hcore : ((r-1:ℕ):ℝ) * Real.log (pxi r) ≤ -(2*0.536/3) := by
        have hfac : (0:ℝ) ≤ ((r-1:ℕ):ℝ) := by positivity
        have hfrac : (2:ℝ)/3 ≤ ((r-1:ℕ):ℝ)/r := by
          rw [Nat.cast_sub h1n, le_div_iff₀ hr0]; push_cast; linarith
        have hmul : 0.536*((2:ℝ)/3) ≤ 0.536*(((r-1:ℕ):ℝ)/r) :=
          mul_le_mul_of_nonneg_left hfrac (by norm_num)
        have step1 : ((r-1:ℕ):ℝ) * Real.log (pxi r) ≤ ((r-1:ℕ):ℝ) * (-(0.536/r)) :=
          mul_le_mul_of_nonneg_left hlog hfac
        calc ((r-1:ℕ):ℝ)*Real.log (pxi r) ≤ ((r-1:ℕ):ℝ)*(-(0.536/r)) := step1
          _ = -(0.536*(((r-1:ℕ):ℝ)/r)) := by ring
          _ ≤ -(2*0.536/3) := by nlinarith [hmul]
      have hexp : pxi r ^ (r-1) = Real.exp (((r-1:ℕ):ℝ)*Real.log (pxi r)) := by
        rw [← Real.exp_log (pow_pos hxi_pos (r-1)), Real.log_pow]
      rw [hexp]
      calc Real.exp (((r-1:ℕ):ℝ)*Real.log (pxi r)) ≤ Real.exp (-(2*0.536/3)) :=
            Real.exp_le_exp.mpr hcore
        _ ≤ 0.732 := num_xi_aux_exp_bound
  -- (4)  `ξ^j ≥ e^{-0.536}` for `j ≤ r-1`:  `ξ^j ≥ ξ^{r-1}` since `0 ≤ ξ ≤ 1`, and
  -- `(r-1)log ξ ≥ -(r-1)·0.536/r/(1-0.536/r) ≥ -0.536` by `log(1-t) ≥ -t/(1-t)`.
  have h4 : ∀ j, j ≤ r - 1 → Real.exp (-0.536) ≤ pxi r ^ j := by
    intro j hj
    have hbase : Real.exp (-0.536) ≤ pxi r ^ (r-1) := by
      have hexp : pxi r ^ (r-1) = Real.exp (((r-1:ℕ):ℝ)*Real.log (pxi r)) := by
        rw [← Real.exp_log (pow_pos hxi_pos (r-1)), Real.log_pow]
      rw [hexp]
      apply Real.exp_le_exp.mpr
      rw [hxir]
      have ht1 : (0.536:ℝ)/r < 1 := by rw [div_lt_one hr0]; linarith
      have hlog := num_xi_aux_log_lower ht1
      have hfac : (0:ℝ) ≤ ((r-1:ℕ):ℝ) := by positivity
      have hstep : ((r-1:ℕ):ℝ)*(-(((0.536:ℝ)/r)/(1 - (0.536:ℝ)/r))) ≤
          ((r-1:ℕ):ℝ)*Real.log (1 - (0.536:ℝ)/r) := mul_le_mul_of_nonneg_left hlog hfac
      have hkey : ((r-1:ℕ):ℝ)*(((0.536:ℝ)/r)/(1 - (0.536:ℝ)/r)) ≤ 0.536 := by
        have hd : 0 < 1 - (0.536:ℝ)/r := by rw [sub_pos, div_lt_one hr0]; linarith
        rw [div_eq_mul_inv, ← mul_assoc, mul_inv_le_iff₀ hd]
        rw [Nat.cast_sub h1n, Nat.cast_one]
        field_simp
        nlinarith [hr1]
      linarith
    calc Real.exp (-0.536) ≤ pxi r ^ (r-1) := hbase
      _ ≤ pxi r ^ j := pow_le_pow_of_le_one hxi_nonneg hxi_le1 hj
  -- (1)  `ξ^{-r} ≤ 1.87`:  `ξ^{-r} = (ξ^r)⁻¹ ≤ (0.535)⁻¹ ≤ 1.87`.
  have h1 : pxi r ^ (-(r:ℤ)) ≤ 1.87 := by
    have hz : pxi r ^ (-(r:ℤ)) = (pxi r ^ r)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hz]
    have hp : 0 < pxi r ^ r := pow_pos hxi_pos r
    have hle : (pxi r ^ r)⁻¹ ≤ (0.535:ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).mpr h2
    have hnum : (0.535:ℝ)⁻¹ ≤ 1.87 := by norm_num
    linarith
  -- (5)  `1.07 ≤ 2ξ^r`:  `2·0.535 = 1.07 ≤ 2ξ^r`.
  have h5 : 1.07 ≤ 2 * pxi r ^ r := by linarith
  exact ⟨h1, h2, h3, h4, h5⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_blaschke_eta -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_blaschke_eta`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW


/-- Auxiliary numeric fact: `Real.log 608 ≤ 6.5`. -/
private lemma bwLocal472_log_608_le : Real.log 608 ≤ 6.5 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have h19 : Real.log 19 = Real.log 16 + Real.log (19/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog1916 : Real.log (19/16) ≤ 19/16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h608 : Real.log 608 = Real.log 32 + Real.log 19 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h608, h19, h16, h32]; linarith

/-- Auxiliary: linear upper bound for `Real.log` on `[608, ∞)`. -/
private lemma bwLocal472_log_le_lin (x : ℝ) (hx : 608 ≤ x) : Real.log x ≤ 5.5 + x / 608 := by
  have hx608 : 0 < x / 608 := by positivity
  have hprod : x = 608 * (x / 608) := by field_simp
  rw [hprod, Real.log_mul (by norm_num) (ne_of_gt hx608)]
  have hdiv : Real.log (x / 608) ≤ x / 608 - 1 := Real.log_le_sub_one_of_pos hx608
  have h608 := bwLocal472_log_608_le
  linarith

/-- BW p. 54–58, the `η = 1/3` factors and the `S'` quantities: for `S' ≥ 608`, `T' ≥ 0`: `log(¾(4π/27)^{-(T'+1)}) ≤ 0·002S'(T'+1)`; `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·42S'(T'+1)`; `log(2S'(S'e^{S'})^{2(T'+1)}) ≤ 2·04S'(T'+1)` (BW's 3·41 and 2·03 are false at `S' = 608`, `T' = 0`: 3·419, 2·033; they hold for large `T'`); and `(23)` gives `(2S'+1)(T'+1) log 3·6 ≥ 2·6·297·log 3·6·x ≥ 16·13x` for `T'+1 ≥ 6·297x/…` (stated as `2 log 3·6 · 6·297 ≥ 16·13`, `2 log 7·2 · 6·297 ≥ 24·86`). -/
theorem num_blaschke_eta (Sp : ℝ) (hS : 608 ≤ Sp) (Tp : ℕ) :
    Real.log (3 / 4 * (4 * Real.pi / 27)⁻¹ ^ (Tp + 1)) ≤ 0.002 * Sp * (Tp + 1) ∧
      Real.log ((2 * Sp + 1) * (Sp * (2 * Real.exp 1) ^ Sp) ^ (2 * (Tp + 1))) ≤
        3.42 * Sp * (Tp + 1) ∧
      Real.log (2 * Sp * (Sp * Real.exp Sp) ^ (2 * (Tp + 1))) ≤ 2.04 * Sp * (Tp + 1) ∧
      16.13 ≤ 2 * 6.297 * Real.log 3.6 ∧ 24.86 ≤ 2 * 6.297 * Real.log 7.2 := by

  have hSp_pos : 0 < Sp := by linarith
  have hn0 : (0:ℝ) ≤ (↑Tp + 1) := by positivity
  have hn : (1:ℝ) ≤ (↑Tp + 1) := by
    have h : (0:ℝ) ≤ (Tp:ℝ) := Nat.cast_nonneg Tp
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1)
    have h34pos : (0:ℝ) < 3/4 := by norm_num
    have hbpos : (0:ℝ) < (4 * Real.pi / 27)⁻¹ := inv_pos.mpr (by positivity)
    rw [Real.log_mul (ne_of_gt h34pos) (ne_of_gt (pow_pos hbpos _)), Real.log_pow]
    push_cast
    have hlog34 : Real.log (3/4) ≤ -0.25 := by
      have h := Real.log_le_sub_one_of_pos h34pos
      linarith
    have hlogb : Real.log ((4 * Real.pi / 27)⁻¹) ≤ 1.216 := by
      have hb_eq : (4 * Real.pi / 27)⁻¹ = 27 / (4 * Real.pi) := by field_simp
      rw [hb_eq]
      have hpos : (0:ℝ) < 27 / (4 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
      have hb2 : 27 / (4 * Real.pi) ≤ 2.216 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.pi)]
        nlinarith
      linarith
    have hSp2 : (1.216:ℝ) ≤ 0.002 * Sp := by nlinarith
    nlinarith [hlog34, hlogb, hSp2, hn0]
  · -- (2)
    have h1pos : (0:ℝ) < 2*Sp+1 := by linarith
    have h2pos : (0:ℝ) < Sp * (2 * Real.exp 1) ^ Sp :=
      mul_pos hSp_pos (Real.rpow_pos_of_pos (by positivity) Sp)
    rw [Real.log_mul (ne_of_gt h1pos) (ne_of_gt (pow_pos h2pos _)), Real.log_pow]
    rw [Real.log_mul (ne_of_gt hSp_pos) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) Sp))]
    rw [Real.log_rpow (by positivity : (0:ℝ) < 2 * Real.exp 1) Sp]
    push_cast
    rw [mul_add]
    have hlogSp : Real.log Sp ≤ 5.5 + Sp / 608 := bwLocal472_log_le_lin Sp hS
    have hlog2e : Real.log (2 * Real.exp 1) ≤ 1.6931471808 := by
      have h : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
      rw [h]; linarith [Real.log_two_lt_d9]
    have hlog2Sp1 : Real.log (2*Sp+1) ≤ 6.194 + Sp/608 := by
      have heq : 2*Sp+1 = 2*(Sp + 1/2) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity)]
      have hSp_half : (608:ℝ) ≤ Sp + 1/2 := by linarith
      have hlin := bwLocal472_log_le_lin (Sp + 1/2) hSp_half
      have h2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
      linarith
    have hb1 : 2*(↑Tp+1) * Real.log Sp ≤ 2*(↑Tp+1) * (5.5 + Sp/608) :=
      mul_le_mul_of_nonneg_left hlogSp (by positivity)
    have hb2 : 2*(↑Tp+1) * (Sp * Real.log (2*Real.exp 1)) ≤
        2*(↑Tp+1) * (Sp * 1.6931471808) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2e hSp_pos.le) (by positivity)
    have hSpn1 : 608 * (↑Tp+1) ≤ Sp*(↑Tp+1) := mul_le_mul_of_nonneg_right hS hn0
    have hSpn2 : Sp ≤ Sp*(↑Tp+1) := by nlinarith [hSp_pos, hn]
    linarith [hb1, hb2, hlog2Sp1, hSpn1, hSpn2]
  · -- (3)
    have h2Sp : (0:ℝ) < 2*Sp := by linarith
    have hh : (0:ℝ) < Sp * Real.exp Sp := mul_pos hSp_pos (Real.exp_pos Sp)
    rw [Real.log_mul (ne_of_gt h2Sp) (ne_of_gt (pow_pos hh _)), Real.log_pow]
    rw [Real.log_mul (by norm_num) (ne_of_gt hSp_pos)]
    rw [Real.log_mul (ne_of_gt hSp_pos) (Real.exp_ne_zero Sp), Real.log_exp]
    push_cast
    rw [mul_add]
    have hlogSp : Real.log Sp ≤ 5.5 + Sp / 608 := bwLocal472_log_le_lin Sp hS
    have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
    have hSpn1 : 608 * (↑Tp+1) ≤ Sp*(↑Tp+1) := mul_le_mul_of_nonneg_right hS hn0
    have hSpn2 : Sp ≤ Sp*(↑Tp+1) := by nlinarith [hSp_pos, hn]
    have hb1 : 2*(↑Tp+1) * Real.log Sp ≤ 2*(↑Tp+1) * (5.5 + Sp/608) :=
      mul_le_mul_of_nonneg_left hlogSp (by positivity)
    linarith [hlog2, hlogSp, hb1, hSpn1, hSpn2]
  · -- (4)
    have h36 : Real.log 3.6 = Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
      have h1 : (3.6:ℝ) = 18/5 := by norm_num
      rw [h1, Real.log_div (by norm_num : (18:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
      have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
        rw [show (18:ℝ) = 2 * 3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]
        norm_num
      rw [h18]
    rw [h36]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · -- (5)
    have h72 : Real.log 7.2 = 2 * Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
      have h1 : (7.2:ℝ) = 36/5 := by norm_num
      rw [h1, Real.log_div (by norm_num : (36:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
      have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
        rw [show (36:ℝ) = 2^2 * 3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]
        norm_num
      rw [h36]
    rw [h72]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]


end Work.BW

end

/- SOURCE: Submission.Work.BW.fAt_differentiable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## `z ↦ fAt ℓ P z` is entire

`fAt ℓ P z = P(z, e^{zℓ₁}, …, e^{zℓ_r})` is a complex polynomial in the
coordinate functions `z, e^{zℓ₁}, …, e^{zℓ_r}`, hence differentiable.

The auxiliary statement below is proved by induction on the multivariate
polynomial: constants and the sums/monomial-multiplications that
`MvPolynomial.induction_on` generates are assembled from
`Differentiable.const`, `.add` and `.mul`, while each coordinate function of
`ptC ℓ ·` is either the identity or `z ↦ exp (z * ℓ i)`. -/

theorem fAt_differentiable {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    Differentiable ℂ (fun z => fAt ℓ P z) := by
  have key : ∀ Q : MvPolynomial (Fin (r + 1)) ℂ,
      Differentiable ℂ (fun z => MvPolynomial.eval (ptC ℓ z) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; fun_prop
    | add p q hp hq => simp only [map_add]; fun_prop (disch := assumption)
    | mul_X p n hp =>
      have hn : Differentiable ℂ (fun z => ptC ℓ z n) := by
        induction n using Fin.cases with
        | zero => simp only [ptC, Fin.cons_zero]; fun_prop
        | succ j => simp only [ptC, Fin.cons_succ]; fun_prop
      simp only [map_mul, MvPolynomial.eval_X]
      fun_prop (disch := assumption)
  exact key P

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_Y24_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Auxiliary logarithm bound: if `0 < a ≤ t` and `log a ≤ L` then
`log t ≤ L + t/a - 1`.  Obtained from `log y ≤ y - 1` applied to `y = t/a`. -/
lemma bw_log_le_of_log_le {a t L : ℝ} (ha : 0 < a) (hat : a ≤ t) (hL : Real.log a ≤ L) :
    Real.log t ≤ L + t / a - 1 := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hta : 0 < t / a := div_pos ht ha
  have h1 : Real.log (t / a) = Real.log t - Real.log a :=
    Real.log_div (ne_of_gt ht) (ne_of_gt ha)
  have h2 : Real.log (t / a) ≤ t / a - 1 := Real.log_le_sub_one_of_pos hta
  linarith

theorem log_Y24_le {Sp X : ℝ} (hSp : 608 ≤ Sp) (hX1 : 1 ≤ X) (hX2 : X ≤ 2.003) (Tp : ℕ) :
    ((Tp : ℝ) + 1) * Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * Sp ^ 2 *
        Real.exp (2 * Sp) * X ^ (2 * Sp + 1)) +
      Real.log ((2 * Sp + 1) * ((Tp : ℝ) + 1)) ≤
    3.43 * Sp * ((Tp : ℝ) + 1) + (((Tp : ℝ) + 1) * (0.05 * Sp + 1) + Real.log ((Tp : ℝ) + 1)) := by
  set n : ℝ := (Tp : ℝ) + 1 with hn
  have hTp : (0:ℝ) ≤ (Tp:ℝ) := Nat.cast_nonneg Tp
  have hn1 : (1:ℝ) ≤ n := by rw [hn]; linarith
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hSp0 : 0 < Sp := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  -- bound on `log X`
  have hlogX : Real.log X ≤ 7/10 := by
    have h2 : 0 < X / 2 := by linarith
    have h1 : Real.log X = Real.log 2 + Real.log (X/2) := by
      rw [← Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (ne_of_gt h2)]
      congr 1; ring
    have h3 : Real.log (X/2) ≤ X/2 - 1 := Real.log_le_sub_one_of_pos h2
    have h4 : X / 2 - 1 ≤ 2.003/2 - 1 := by linarith
    linarith [Real.log_two_lt_d9]
  -- bound on the constant factor `(2π/3)⁻¹ * (1-1/3)⁻¹ ^ 2 = 27/(8π)`
  have hlogC : Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2) ≤ 1 := by
    have hCpos : 0 < (2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 := by positivity
    have hle : (2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 ≤ 2 := by
      have h1 : (1 - (1/3:ℝ))⁻¹ ^ 2 = 9/4 := by norm_num
      have h2 : (2 * Real.pi / 3)⁻¹ ≤ (1/2 : ℝ) := by
        have : (2:ℝ)⁻¹ = 1/2 := by norm_num
        rw [← this, inv_le_inv₀ (by positivity) (by norm_num)]
        linarith [Real.pi_gt_three]
      calc (2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 = (2 * Real.pi / 3)⁻¹ * (9/4) := by rw [h1]
        _ ≤ (1/2) * (9/4) := by apply mul_le_mul_of_nonneg_right h2; norm_num
        _ ≤ 2 := by norm_num
    have h4 := Real.log_le_sub_one_of_pos hCpos
    linarith
  -- linear upper bound for `log Sp`
  have hlogSp : Real.log Sp ≤ 9 + Sp/608 := by
    have h608 : Real.log (608:ℝ) ≤ 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      have h3 : (2:ℝ)^10 ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) h2 10
      have h4 : Real.exp 10 = (Real.exp 1)^10 := by rw [← Real.exp_nat_mul (1:ℝ) 10]; norm_num
      rw [h4]; norm_num at h3 ⊢; linarith
    have := bw_log_le_of_log_le (a := 608) (by norm_num) hSp h608
    linarith
  -- linear upper bound for `log (2Sp+1)`
  have hlog2 : Real.log (2*Sp+1) ≤ 11 + (2*Sp+1)/1217 := by
    have h1217 : Real.log (1217:ℝ) ≤ 12 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      have h3 : (2:ℝ)^12 ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num) h2 12
      have h4 : Real.exp 12 = (Real.exp 1)^12 := by rw [← Real.exp_nat_mul (1:ℝ) 12]; norm_num
      rw [h4]; norm_num at h3 ⊢; linarith
    have h : (1217:ℝ) ≤ 2*Sp+1 := by linarith
    have := bw_log_le_of_log_le (a := 1217) (by norm_num) h h1217
    linarith
  -- expansion of the logarithm of the big product
  have hAeq : Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 * Sp^2 * Real.exp (2*Sp) * X^(2*Sp+1))
      = Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2) + 2*Real.log Sp + 2*Sp + (2*Sp+1)*Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow Sp 2, Real.log_exp, Real.log_rpow hX0]
    push_cast; ring
  -- upper bound on `log A`
  have hlogA : Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 * Sp^2 * Real.exp (2*Sp) * X^(2*Sp+1))
      ≤ 1 + 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) := by
    rw [hAeq]
    have hmm := mul_le_mul_of_nonneg_left hlogX (by linarith : (0:ℝ) ≤ 2*Sp+1)
    linarith
  have hFbound : 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp + 1) ≤ 18.7 - (583/7600)*Sp := by
    linarith [hlogSp]
  have hFneg : 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp + 1) ≤ 0 := by
    have hsp : (18.7 : ℝ) - (583/7600)*Sp ≤ 0 := by
      have hcoef : (0:ℝ) < (583/7600 : ℝ) := by norm_num
      have hm := mul_le_mul_of_nonneg_left hSp (le_of_lt hcoef)
      have hval : (18.7 : ℝ) ≤ (583/7600 : ℝ) * 608 := by norm_num
      linarith
    linarith [hFbound]
  have hFE : 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp + 1) + Real.log (2*Sp+1) ≤ 0 := by
    have hsp : (29.7 : ℝ) + 1/1217 ≤ (583/7600 - 2/1217)*Sp := by
      have hcoef : (0:ℝ) < 583/7600 - 2/1217 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hSp (le_of_lt hcoef)
      have hval : (29.7 : ℝ) + 1/1217 ≤ (583/7600 - 2/1217)*608 := by norm_num
      linarith
    linarith [hFbound, hlog2, hsp]
  -- the main estimate, with `log n` cancelled on both sides
  have hcore : n*(Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 * Sp^2 * Real.exp (2*Sp) * X^(2*Sp+1))) + Real.log (2*Sp+1)
      ≤ 3.43*Sp*n + n*(0.05*Sp+1) := by
    have h1 : n * Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1/3:ℝ))⁻¹ ^ 2 * Sp^2 * Real.exp (2*Sp) * X^(2*Sp+1))
        ≤ n * (1 + 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10)) :=
      mul_le_mul_of_nonneg_left hlogA (le_of_lt hn0)
    have hFG : n * (1 + 2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10))
        ≤ n*(3.48*Sp+1) + (2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp+1)) := by
      have hm : n * (2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp+1))
          ≤ (2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp+1)) := by
        have h : (n-1)*(2*Real.log Sp + 2*Sp + (2*Sp+1)*(7/10) + 1 - (3.48*Sp+1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hFneg
        nlinarith [h]
      nlinarith [hm]
    have hG : n*(3.48*Sp+1) = 3.43*Sp*n + n*(0.05*Sp+1) := by ring
    linarith [h1, hFG, hFE, hG]
  have hlogmul : Real.log ((2*Sp+1)*n) = Real.log (2*Sp+1) + Real.log n :=
    Real.log_mul (by linarith) (ne_of_gt hn0)
  rw [hlogmul]
  linarith [hcore]

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_int_h1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 4000000

/-- BW §19, the `h1` half of the extrapolation step at descent level `J`: with
`S' = ⌊2^j ξ^{-rJ} S⌋`, `T' = ⌊(1-ξ) ξ^j ξ^{rJ} T⌋`, `R = 7.2 S'` and `δ = R - |s|`, the
`𝒥`-condition `log(R/δ) + U - W < -log 2` of `extrap_core` follows from the JP-arithmetic
hypothesis `hJP`.  The log-term is bounded by `log(7.2/5.19) ≤ 0.4`, the three archimedean
pieces of `U` by `num_T` (giving `dhT ≤ 0.735 SD`), the level-`J` scaled term
`1.008 (7.2S'+|s|)2^{-J}D ≤ 9.2736·2^j(2ξ^r)^{-J}SD`, and `W` by
`(2S'+1)(T'+1)(log 7.2S' - log max(|s|,S')) ≥ 16.06 (2ξ)^j SD`. -/
theorem extrap_int_h1 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : (J : ℝ) ≤ 50 * Real.log (2 * r * d))
    (j : ℕ) (hj : j + 2 ≤ r) (Sp : ℕ)
    (hSp : (Sp : ℝ) = ⌊2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)⌋₊)
    (Tp : ℕ)
    (hTp : (Tp : ℝ) = ⌊(1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ)⌋₊)
    (s : ℤ) (hss : ((|s| : ℤ) : ℝ) ≤ 2 ^ (j + 1) * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))
    (hJP : 0.735 * pxi r ^ (j + 1 + r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * d) +
      9.30 * (2 : ℝ) ^ j * ((2 * pxi r ^ r)⁻¹) ^ J - 16.05 * (2 * pxi r) ^ j ≤ -1) :
    Real.log (7.2 * (Sp : ℝ) / (7.2 * (Sp : ℝ) - ((|s| : ℤ) : ℝ))) +
      ((d : ℝ) * (h : ℝ) * pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r d σ : ℝ) +
        1.055 * (pS r d h : ℝ) * pD r d σ +
        1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r d σ +
        0.044 * (J : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ)
      - (2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1) *
          (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ)))
      < -Real.log 2 := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hξform : pxi r = 1 - 0.536/(r:ℝ) := rfl
  have hξpos : 0 < pxi r := by
    rw [hξform]
    have : 0.536/(r:ℝ) ≤ 0.268 := by rw [div_le_iff₀ hr0]; linarith
    linarith
  have hξle1 : pxi r ≤ 1 := by
    rw [hξform]
    have : 0 ≤ 0.536/(r:ℝ) := by positivity
    linarith
  set ξ : ℝ := pxi r with hξ
  set S : ℝ := (pS r d h : ℝ) with hS
  set D : ℝ := pD r d σ with hD
  set T : ℝ := (pT r d σ : ℝ) with hT
  set x : ℝ := 2 ^ j * ξ ^ (-((r * J : ℕ) : ℤ)) * S with hx
  set y : ℝ := (1 - ξ) * ξ ^ j * ξ ^ (r * J) * T with hy
  obtain ⟨hT1, hT2, hT3, hT4⟩ := num_T hr hd hh σ hσ
  have hS608 : (608:ℝ) ≤ S := by rw [hS]; exact hT4
  have hSpos : 0 < S := by linarith
  have hdhT : (d:ℝ)*(h:ℝ)*T ≤ 0.735*S*D := by rw [← hD, ← hS, ← hT] at hT3; exact hT3
  have hdT1 : 6.297 * D ≤ (1 - ξ) * T := by rw [← hD, ← hξ, ← hT] at hT1; exact hT1
  have hD1 : (1:ℝ) ≤ D := by
    have hh := (num_D_lower hr hd σ hσ).1
    rw [← hD] at hh
    have hlog : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := by
      have h4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by nlinarith only [hr2, hd1]
      have hl4 : (1:ℝ) ≤ Real.log 4 := by
        have h4' : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
        rw [h4']; linarith [Real.log_two_gt_d9]
      exact le_trans hl4 (Real.log_le_log (by norm_num) h4)
    have hr4 : (4:ℝ) ≤ (r:ℝ)^r := by
      have h1 : (2:ℝ)^2 ≤ (r:ℝ)^2 := by nlinarith only [hr2]
      have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) (by omega)
      calc (4:ℝ) = (2:ℝ)^2 := by norm_num
        _ ≤ (r:ℝ)^2 := h1
        _ ≤ (r:ℝ)^r := h2
    have h32 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (by omega : 3 ≤ r+1)
      calc (32768:ℝ) = 32^3 := by norm_num
        _ ≤ 32^(r+1) := h
    have hA : (1:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) := by
      have h1 : (1:ℝ) ≤ 2 * (r:ℝ)^r := by linarith
      have h12 : (1:ℝ) ≤ (2 * (r:ℝ)^r) * 32^(r+1) := by
        have := mul_le_mul h1 (by linarith : (1:ℝ) ≤ 32^(r+1)) (by norm_num) (by positivity)
        simpa using this
      have := mul_le_mul h12 hd1 (by norm_num) (by positivity)
      simpa [mul_assoc] using this
    have hmul : (1:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) := by
      have := mul_le_mul hA hlog (by norm_num) (by positivity)
      simpa using this
    linarith
  have hDpos : 0 < D := by linarith
  have hSp_le : (Sp:ℝ) ≤ x := by rw [hSp]; exact Nat.floor_le (by positivity)
  have hSp_lt : x < (Sp:ℝ) + 1 := by rw [hSp]; exact Nat.lt_floor_add_one x
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hTp_le : (Tp:ℝ) ≤ y := by rw [hTp]; exact Nat.floor_le hy0
  have hTp_lt : y < (Tp:ℝ) + 1 := by rw [hTp]; exact Nat.lt_floor_add_one y
  have hsl : ((|s| : ℤ) : ℝ) ≤ 2 * x := by
    have h2 : (2:ℝ) ^ (j+1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    calc ((|s| : ℤ) : ℝ) ≤ 2 ^ (j + 1) * ξ ^ (-((r * J : ℕ) : ℤ)) * S := by
          simpa only [hξ, hS] using hss
      _ = 2 * x := by rw [h2, hx]; ring
  have hx608 : 608 ≤ x := by
    have h2j : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hz : (1:ℝ) ≤ ξ ^ (-((r * J : ℕ) : ℤ)) := by
      have h4 : ξ ^ ((r*J : ℕ) : ℤ) ≤ 1 := by
        rw [zpow_natCast]; exact pow_le_one₀ hξpos.le hξle1
      have h5 : 0 < ξ ^ ((r*J : ℕ) : ℤ) := zpow_pos hξpos _
      rw [zpow_neg]
      exact (one_le_inv₀ h5).mpr h4
    calc (608:ℝ) = 1 * 1 * 608 := by norm_num
      _ ≤ 2 ^ j * ξ ^ (-((r * J : ℕ) : ℤ)) * S := by gcongr
  have hlogterm : Real.log (7.2 * (Sp : ℝ) / (7.2 * (Sp : ℝ) - ((|s| : ℤ) : ℝ))) ≤ 0.4 := by
    have hspos : 0 < 7.2 * (Sp:ℝ) := by linarith
    have hden : 0 < 7.2*(Sp:ℝ) - ((|s|:ℤ):ℝ) := by nlinarith only [hsl, hSp_lt, hx608]
    have hle : 7.2*(Sp:ℝ)/(7.2*(Sp:ℝ) - ((|s|:ℤ):ℝ)) ≤ 7.2/5.19 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0:ℝ) < 5.19)]
      nlinarith only [hsl, hSp_lt, hx608]
    calc Real.log (7.2 * (Sp : ℝ) / (7.2 * (Sp : ℝ) - ((|s| : ℤ) : ℝ)))
        ≤ Real.log (7.2/5.19) := Real.log_le_log (div_pos hspos hden) hle
      _ ≤ 7.2/5.19 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ ≤ 0.4 := by norm_num
  have hLAM : (1.278:ℝ) ≤ Real.log (7.2 * (Sp:ℝ)) - Real.log (max ((|s|:ℤ):ℝ) (Sp:ℝ)) := by
    have hSp607 : (607:ℝ) < (Sp:ℝ) := by linarith
    have hSp608 : (608:ℝ) ≤ (Sp:ℝ) := by
      have : (607:ℕ) < Sp := by exact_mod_cast hSp607
      exact_mod_cast (by omega : 608 ≤ Sp)
    have hMpos : 0 < max ((|s|:ℤ):ℝ) (Sp:ℝ) := by
      have : (0:ℝ) < (Sp:ℝ) := by linarith
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hSp0 : (0:ℝ) < 7.2*(Sp:ℝ) := by linarith
    have hMle : max ((|s|:ℤ):ℝ) (Sp:ℝ) ≤ 2*x := by
      refine max_le hsl ?_
      linarith
    have hSpx : (607/608) * x ≤ (Sp:ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 608)]
      nlinarith only [hSp_lt, hx608, hSp_le]
    have hratio : 3.6 * (607/608) ≤ 7.2 * (Sp:ℝ) / max ((|s|:ℤ):ℝ) (Sp:ℝ) := by
      rw [le_div_iff₀ hMpos]
      nlinarith only [hMle, hSpx]
    have hpos1 : (0:ℝ) < 3.6 * (607/608) := by norm_num
    have hlog : Real.log (3.6 * (607/608)) ≤
        Real.log (7.2*(Sp:ℝ)) - Real.log (max ((|s|:ℤ):ℝ) (Sp:ℝ)) := by
      rw [← Real.log_div (ne_of_gt hSp0) (ne_of_gt hMpos)]
      exact Real.log_le_log hpos1 hratio
    have hnum : (1.278:ℝ) ≤ Real.log (3.6 * (607/608)) := by
      have h36 : Real.log 3.6 = Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
        have h1 : (3.6:ℝ) = 18/5 := by norm_num
        rw [h1, Real.log_div (by norm_num : (18:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
        have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
          rw [show (18:ℝ) = 2 * 3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]
          norm_num
        rw [h18]
      have h607 : -(1/607:ℝ) ≤ Real.log (607/608) := by
        have h1 : Real.log (608/607) ≤ 608/607 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        have h2 : Real.log (607/608) = -Real.log (608/607) := by
          rw [show (607:ℝ)/608 = (608/607)⁻¹ by norm_num, Real.log_inv]
        rw [h2]
        have : (608:ℝ)/607 - 1 = 1/607 := by norm_num
        linarith
      have hmul : Real.log (3.6 * (607/608)) = Real.log 3.6 + Real.log (607/608) :=
        Real.log_mul (by norm_num) (by norm_num)
      rw [hmul, h36]
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9, h607]
    linarith
  have hpowid : ξ ^ (-((r*J:ℕ):ℤ)) * ((2:ℝ)^J)⁻¹ = ((2*ξ^r)⁻¹)^J := by
    have h1 : ((2*ξ^r)⁻¹)^J = (2*ξ^r) ^ (-(J:ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
    have h3 : (2:ℝ) ^ (-(J:ℤ)) = ((2:ℝ)^J)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have key : ((ξ ^ r) ^ (-(J:ℤ))) = ξ ^ (-((r*J:ℕ):ℤ)) := by
      rw [← zpow_natCast (a := ξ) r, ← zpow_mul]
      rw [show ((r:ℤ) * (-(J:ℤ))) = -((r*J:ℕ):ℤ) by push_cast; ring]
    rw [h1, mul_zpow, h3, key]
    ring
  have hxdiv : x / 2^J = (2:ℝ)^j * ((2*ξ^r)⁻¹)^J * S := by
    rw [hx, div_eq_mul_inv, ← hpowid]
    ring
  have hscaled : 1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * D ≤
      9.2736 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J * S * D := by
    have h9 : 7.2*(Sp:ℝ) + ((|s|:ℤ):ℝ) ≤ 9.2*x := by nlinarith only [hSp_le, hsl]
    have h2J : (0:ℝ) < (2:ℝ)^J := by positivity
    have h1 : (7.2*(Sp:ℝ) + ((|s|:ℤ):ℝ))/2^J ≤ 9.2*x/2^J := div_le_div_of_nonneg_right h9 h2J.le
    have h2 : (9.2*x)/2^J = 9.2 * ((2:ℝ)^j * ((2*ξ^r)⁻¹)^J * S) := by
      rw [show (9.2*x)/2^J = 9.2*(x/2^J) by ring, hxdiv]
    calc 1.008 * ((7.2*(Sp:ℝ) + ((|s|:ℤ):ℝ))/2^J) * D
        ≤ 1.008 * (9.2*x/2^J) * D := by gcongr
      _ = 9.2736 * (2:ℝ)^j * ((2*ξ^r)⁻¹)^J * S * D := by rw [h2]; ring
  have hbracket : (d : ℝ) * (h : ℝ) * ξ ^ (j + 1) * ξ ^ (r * J) * T + 1.055 * S * D +
      1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * D +
      0.044 * (J : ℝ) / Real.log (2 * r * d) * S * D ≤ (16.05 * (2 * ξ) ^ j - 1) * S * D := by
    have hpowadd : ξ ^ (j + 1) * ξ ^ (r * J) = ξ ^ (j + 1 + r * J) := by rw [← pow_add]
    have hξj : 0 ≤ ξ ^ (j + 1) := by positivity
    have hξr : 0 ≤ ξ ^ (r * J) := by positivity
    have hpow_e : 0 ≤ (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J := by positivity
    have hSD0 : 0 ≤ S * D := mul_nonneg hSpos.le hDpos.le
    have hc3 : (d : ℝ) * (h : ℝ) * ξ ^ (j + 1) * ξ ^ (r * J) * T ≤
        0.735 * ξ ^ (j + 1) * ξ ^ (r * J) * (S * D) := by
      have hh := mul_le_mul_of_nonneg_right hdhT (mul_nonneg hξj hξr)
      nlinarith only [hh]
    have hsc : 9.2736 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J * S * D ≤
        9.30 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J * S * D := by
      nlinarith only [hpow_e, hSD0]
    have hJP2 : 0.735 * ξ ^ (j + 1) * ξ ^ (r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * d) +
          9.30 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J - 16.05 * (2 * ξ) ^ j ≤ -1 := by
      have hh := hJP
      rw [← hpowadd] at hh
      rw [← mul_assoc] at hh
      exact hh
    have hmid : (d : ℝ) * (h : ℝ) * ξ ^ (j + 1) * ξ ^ (r * J) * T + 1.055 * S * D +
        1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * D +
        0.044 * (J : ℝ) / Real.log (2 * r * d) * S * D
        ≤ (0.735 * ξ ^ (j + 1) * ξ ^ (r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * d) +
            9.30 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J) * S * D := by
      nlinarith only [hc3, hscaled, hsc]
    have hbb : (0.735 * ξ ^ (j + 1) * ξ ^ (r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * d) +
            9.30 * (2 : ℝ) ^ j * ((2 * ξ ^ r)⁻¹) ^ J) * S * D ≤ (16.05 * (2 * ξ) ^ j - 1) * S * D := by
      nlinarith only [hJP2, hSD0]
    linarith [hmid, hbb]
  have hq_le : 6.297 * (ξ ^ j * ξ ^ (r * J)) * D ≤ y := by
    have hfac : 0 ≤ ξ ^ j * ξ ^ (r * J) := by positivity
    have hh := mul_le_mul_of_nonneg_right hdT1 hfac
    rw [hy]
    nlinarith only [hh]
  have hNeg : 16.06 * (2 * ξ) ^ j * S * D ≤
      (2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ))) := by
    have hcancel : ξ ^ (-((r*J:ℕ):ℤ)) * ξ ^ (r*J) = 1 := by
      rw [← zpow_natCast (a := ξ) (r*J), ← zpow_add₀ (ne_of_gt hξpos), neg_add_cancel, zpow_zero]
    have hxj : 0 < ξ^j := pow_pos hξpos j
    have hrJ : 0 < ξ^(r*J) := pow_pos hξpos _
    have hA : 2*x*(1215/1216) ≤ 2*x - 1 := by nlinarith only [hx608]
    have h2x1 : 0 ≤ 2*x - 1 := by linarith
    have hq0 : 0 ≤ 6.297*(ξ^j*ξ^(r*J))*D := by positivity
    have hTpq : 6.297*(ξ^j*ξ^(r*J))*D ≤ (Tp:ℝ)+1 := le_trans hq_le hTp_lt.le
    have hΛ0 : 0 ≤ Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ)) := by
      linarith
    have h2Sp : 2*x - 1 ≤ 2*(Sp:ℝ) + 1 := by linarith [hSp_lt]
    have hstep1 : 2*x*(1215/1216) * (6.297*(ξ^j*ξ^(r*J))*D) * 1.278 ≤ (2*x - 1) * (6.297*(ξ^j*ξ^(r*J))*D) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ))) := by
      have h1 : 2*x*(1215/1216) * (6.297*(ξ^j*ξ^(r*J))*D) ≤ (2*x - 1) * (6.297*(ξ^j*ξ^(r*J))*D) :=
        mul_le_mul hA le_rfl hq0 h2x1
      exact mul_le_mul h1 hLAM (by norm_num) (mul_nonneg h2x1 hq0)
    have hstep2 : (2*x - 1) * (6.297*(ξ^j*ξ^(r*J))*D) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ))) ≤
        (2*(Sp:ℝ)+1) * ((Tp:ℝ)+1) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ))) := by
      have h1 : (2*x-1)*(6.297*(ξ^j*ξ^(r*J))*D) ≤ (2*(Sp:ℝ)+1)*((Tp:ℝ)+1) :=
        mul_le_mul h2Sp hTpq hq0 (by positivity)
      exact mul_le_mul h1 le_rfl hΛ0 (by positivity)
    have hstep3 : 16.06 * (2*ξ)^j * S * D ≤ 2*x*(1215/1216) * (6.297*(ξ^j*ξ^(r*J))*D) * 1.278 := by
      rw [mul_pow]
      rw [hx]
      have hid : 2 * (2 ^ j * ξ ^ (-((r*J:ℕ):ℤ)) * S) * (1215 / 1216) *
            (6.297 * (ξ ^ j * ξ ^ (r * J)) * D) * 1.278
          = (2*(1215/1216)*6.297*1.278) * ((2:ℝ)^j * ξ^j * S * D) *
              (ξ ^ (-((r*J:ℕ):ℤ)) * ξ ^ (r * J)) := by ring
      rw [hid, hcancel, mul_one]
      have hcoef : (16.06:ℝ) ≤ 2*(1215/1216)*6.297*1.278 := by norm_num
      have hX : 0 ≤ (2:ℝ)^j * ξ^j * S * D := by positivity
      nlinarith only [hcoef, hX]
    linarith [hstep1, hstep2, hstep3]
  have hpow2 : 0 ≤ (2 * ξ) ^ j := by positivity
  have hSD : (2:ℝ) ≤ S * D := by nlinarith only [hS608, hD1]
  nlinarith only [hlogterm, hbracket, hNeg, hpow2, hSD, Real.log_two_lt_d9]

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_int_h2_xi_facts -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Elementary facts about `ξ = pxi r = 1 - 0.536/r` and the exponents occurring in
`extrap_int_h2` (all pure algebra/numerics; `num_xi` gives `1.07 ≤ 2ξ^r`, `ξ > 0`, `ξ ≤ 1`).
Routes: `pxi r ^ (-((r*J:ℕ):ℤ)) * pxi r ^ (r*J) = 1` by `zpow_neg` + `zpow_natCast` +
`inv_mul_cancel₀` (`pxi r ≠ 0`); `pxi r ^ (-((r*J:ℕ):ℤ)) / 2^J = ((2 * pxi r ^ r)⁻¹)^J` by
`div_eq_mul_inv`, `mul_pow`, `inv_pow`, `zpow_neg`, `zpow_natCast`, `mul_pow` (`(ξ^r)^J = ξ^(r*J)`);
`1 ≤ ξ^{-(rJ)}` by `one_le_inv₀`-style from `0 < ξ^(rJ) ≤ 1`; `2^j ≤ 2^(r-2)` from `hj` by
`pow_le_pow_right₀`. -/
theorem extrap_int_h2_xi_facts {r : ℕ} (hr : 2 ≤ r) (J j : ℕ) (hj : j + 2 ≤ r) :
    0 < pxi r ∧ pxi r ≤ 1 ∧
    (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) ∧
    pxi r ^ (-((r * J : ℕ) : ℤ)) * pxi r ^ (r * J) = 1 ∧
    pxi r ^ j * pxi r ^ (r * J) = pxi r ^ (j + r * J) ∧
    pxi r ^ (-((r * J : ℕ) : ℤ)) / (2 : ℝ) ^ J = ((2 * pxi r ^ r)⁻¹) ^ J ∧
    (0 : ℝ) ≤ pxi r ^ j ∧ pxi r ^ j ≤ 1 ∧
    (0 : ℝ) < pxi r ^ (r * J) ∧ pxi r ^ (r * J) ≤ 1 ∧
    (1 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (r - 2) ∧
    1.07 ≤ 2 * pxi r ^ r ∧ ((2 * pxi r ^ r)⁻¹) ^ J ≤ 1 := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h2r : (2:ℝ) ≤ r := by exact_mod_cast hr
  -- `ξ = 1 - 0.536/r ∈ (0,1]` for `r ≥ 2`.
  have hxipos : 0 < pxi r := by
    rw [pxi]
    have : (0.536:ℝ)/r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hxile1 : pxi r ≤ 1 := by
    rw [pxi]
    have : (0:ℝ) ≤ (0.536:ℝ)/r := by positivity
    linarith
  have hxine : pxi r ≠ 0 := ne_of_gt hxipos
  have hxi0 : 0 ≤ pxi r := le_of_lt hxipos
  -- BW's `b = 2ξ^r ≥ 1.07` (from `num_xi`).
  have hb : 1.07 ≤ 2 * pxi r ^ r := (num_xi hr).2.2.2.2
  -- `1 ≤ ξ^{-(rJ)}` since `0 < ξ^{rJ} ≤ 1`.
  have h1 : (1:ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hxipos (r*J))).mpr (pow_le_one₀ hxi0 hxile1)
  -- `ξ^{-(rJ)} * ξ^{rJ} = 1`.
  have h2 : pxi r ^ (-((r * J : ℕ) : ℤ)) * pxi r ^ (r * J) = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero (r*J) hxine)]
  refine ⟨hxipos, hxile1, h1, h2, (pow_add _ _ _).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb, ?_⟩
  -- `ξ^{-(rJ)} / 2^J = ((2ξ^r)⁻¹)^J`.
  · rw [zpow_neg, zpow_natCast, div_eq_mul_inv, inv_pow, mul_pow, mul_inv_rev, pow_mul]
  · exact pow_nonneg hxi0 j
  · exact pow_le_one₀ hxi0 hxile1
  · exact pow_pos hxipos (r*J)
  · exact pow_le_one₀ hxi0 hxile1
  · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  · exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  -- `((2ξ^r)⁻¹)^J ≤ 1` since `1 ≤ 2ξ^r`.
  · apply pow_le_one₀
    · exact inv_nonneg.mpr (by positivity)
    · exact inv_le_one_of_one_le₀ (by linarith [hb])

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_int_h2_bounds_trim -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `ξ = 1 - 0.536/r` is positive for `r ≥ 2`. -/
private lemma bwLocal477_pxi_pos_trim {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [pxi, sub_pos, div_lt_one hr0]
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  linarith

/-- `ξ = 1 - 0.536/r ≤ 1`. -/
private lemma bwLocal477_pxi_le_one_trim (r : ℕ) : pxi r ≤ 1 := by
  have hr0 : (0:ℝ) ≤ (r:ℝ) := by positivity
  rw [pxi]
  have : 0 ≤ (0.536:ℝ) / r := div_nonneg (by norm_num) hr0
  linarith

/-- `D ≥ 608` under `r ≥ 2`, `d ≥ 1`, `σ_j ≥ 1/d`:
`D ≥ 2 r^r 32^{r+1} d log(2rd) ≥ 2·4·32768·1·(4/3) ≥ 608`. -/
private lemma bwLocal477_pD_ge_608 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : (608:ℝ) ≤ pD r d σ := by
  have hlow := pD_low hr hd σ hσ
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^(2:ℕ) ≤ (r:ℝ)^(2:ℕ) := pow_le_pow_left₀ (by norm_num) hr2 2
    have h2 : (r:ℝ)^(2:ℕ) ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) hr
    calc (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
      _ ≤ (r:ℝ)^(2:ℕ) := h1
      _ ≤ (r:ℝ)^r := h2
  have h32 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 32 by norm_num) (show 3 ≤ r + 1 by omega)
    norm_num at h
    exact h
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog : (4/3:ℝ) ≤ Real.log (2*r*d) := log_2rd_ge hr hd
  have h608 : (608:ℝ) ≤ 2 * (4:ℝ) * 32768 * 1 * (4/3) := by norm_num
  have hmono : 2 * (4:ℝ) * 32768 * 1 * (4/3)
      ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2*r*d) := by
    gcongr
  linarith [hlow, hmono, h608]

/-- Trimmed floor/parameter bundle for `extrap_int_h2`: the facts that `Work.BW.extrap_int_h2`
actually consumes (the sibling `BW/extrap_int_h2_bounds` states the same facts *plus* two
`Real.log` estimates that `extrap_int_h2` does not use; this trimmed node is the one the caller
`608 ≤ Sp`: `Sp = ⌊2^j ξ^{-rJ} S⌋₊`, `2^j ≥ 1`, `ξ^{-rJ} ≥ 1`, `608 ≤ pS` (`num_T`) and `Nat.le_floor`.
`Sp ≤ 2^j ξ^{-rJ} S`: `Nat.floor_le` (argument nonnegative). `Sp ≤ 2^j (qD) S`: `hq3` gives
`ξ^{-rJ} ≤ q·pD`; multiply.
`|s| ≤ 2Sp+1`: `hss` gives `|s| ≤ 2·(2^jξ^{-rJ}S) = 2A < 2Sp + 2` (`Nat.lt_floor_add_one`), and
both sides are integers, so `≤ 2Sp+1` (`Int.cast_lt`).
`max 1 (|s|/Sp) ≤ 2.003`: `|s|/Sp ≤ (2Sp+1)/Sp = 2 + 1/Sp ≤ 2 + 1/608`.
`Tp ≤ (1-ξ)ξ^jξ^{rJ}(pT)`: `Nat.floor_le`. `Tp+1 ≤ 7D`: `(1-ξ)T ≤ 6.3D` (`num_T`) and `D ≥ 1`.
`608 ≤ D`, `0 < D`: `num_D_lower` with `r ≥ 2`, `d ≥ 1`, `log 4 > 1`. `608 ≤ S`, `0 < S`:
`num_T`. `2^j q ≤ 2^(r-2)`: `q ≤ ((2ξ^r)^{-1})^J/r ≤ 1/r ≤ 1` (using `1.07 ≤ 2ξ^r`, `num_xi`) and
`2^j ≤ 2^(r-2)` from `hj`. `608 ≤ S·D`, `0 < S·D`: from the above. -/
theorem extrap_int_h2_bounds_trim {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (h : ℕ) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (j : ℕ) (hj : j + 2 ≤ r) (Sp : ℕ)
    (hSp : (Sp : ℝ) = ⌊2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)⌋₊)
    (Tp : ℕ)
    (hTp : (Tp : ℝ) = ⌊(1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ)⌋₊)
    (s : ℤ) (hss : ((|s| : ℤ) : ℝ) ≤ 2 ^ (j + 1) * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))
    (q : ℝ) (hq1 : q ≤ ((2 * pxi r ^ r)⁻¹) ^ J / r)
    (hq3 : pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r d σ ≤ q) :
    (608 : ℝ) ≤ (Sp : ℝ) ∧
    (Sp : ℝ) ≤ 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) ∧
    (Sp : ℝ) ≤ 2 ^ j * (q * pD r d σ) * (pS r d h : ℝ) ∧
    ((|s| : ℤ) : ℝ) ≤ 2 * (Sp : ℝ) + 1 ∧
    max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ)) ≤ 2.003 ∧
    (Tp : ℝ) ≤ (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ) ∧
    (Tp : ℝ) + 1 ≤ 7 * pD r d σ ∧
    (0 : ℝ) ≤ (pT r d σ : ℝ) ∧
    0 < pD r d σ ∧ (608 : ℝ) ≤ pD r d σ ∧
    0 < (pS r d h : ℝ) ∧ (608 : ℝ) ≤ (pS r d h : ℝ) ∧
    (2 : ℝ) ^ j * q ≤ (2 : ℝ) ^ (r - 2) ∧
    0 < (pS r d h : ℝ) * pD r d σ ∧ (608 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hxi_pos : 0 < pxi r := bwLocal477_pxi_pos_trim hr
  have hxi_nonneg : 0 ≤ pxi r := le_of_lt hxi_pos
  have hxi_le_one : pxi r ≤ 1 := bwLocal477_pxi_le_one_trim r
  -- §`S` and `T` facts from `num_T`
  obtain ⟨_, hT_up, _, hS_ge⟩ := num_T hr hd hh σ hσ
  have hS_pos : 0 < (pS r d h : ℝ) := by linarith [hS_ge]
  -- §`D` facts
  have hD_pos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD_ge_one : (1:ℝ) ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hD_ge : (608:ℝ) ≤ pD r d σ := bwLocal477_pD_ge_608 hr hd σ hσ
  -- the factor `E = ξ^{-rJ}`
  set E : ℝ := pxi r ^ (-((r * J : ℕ) : ℤ)) with hEdef
  have hE_pos : 0 < E := by rw [hEdef]; exact zpow_pos hxi_pos _
  have hE_ge_one : (1:ℝ) ≤ E := by
    rw [hEdef]
    have hz : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hz, one_le_inv₀ (pow_pos hxi_pos (r * J))]
    exact pow_le_one₀ hxi_nonneg hxi_le_one
  -- the argument `A = 2^j ξ^{-rJ} S` of the floor defining `Sp`
  have hA_nonneg : (0:ℝ) ≤ (2:ℝ)^j * E * (pS r d h : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (le_of_lt hE_pos)) (le_of_lt hS_pos)
  have hA_ge : (608:ℝ) ≤ (2:ℝ)^j * E * (pS r d h : ℝ) := by
    have h2j1 : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)
    calc (608:ℝ) = 1 * 1 * 608 := by ring
      _ ≤ (2:ℝ)^j * E * (pS r d h : ℝ) :=
          mul_le_mul (mul_le_mul h2j1 hE_ge_one (by norm_num) (by positivity))
            hS_ge (by norm_num) (mul_nonneg (by positivity) (le_of_lt hE_pos))
  -- §conjunct 1: `608 ≤ Sp`
  have hSp_ge608 : (608:ℝ) ≤ (Sp:ℝ) := by
    rw [hSp]
    exact_mod_cast (Nat.le_floor hA_ge)
  -- §conjunct 2
  have hSp_le_A : (Sp:ℝ) ≤ (2:ℝ)^j * E * (pS r d h : ℝ) := by
    rw [hSp]; exact Nat.floor_le hA_nonneg
  -- §conjunct 3
  have hE_le_qD : E ≤ q * pD r d σ := (div_le_iff₀ hD_pos).mp hq3
  have hSp_le_qDS : (Sp:ℝ) ≤ (2:ℝ)^j * (q * pD r d σ) * (pS r d h : ℝ) := by
    calc (Sp:ℝ) ≤ (2:ℝ)^j * E * (pS r d h : ℝ) := hSp_le_A
      _ ≤ (2:ℝ)^j * (q * pD r d σ) * (pS r d h : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE_le_qD (by positivity : (0:ℝ) ≤ (2:ℝ)^j))
            (by linarith [hS_ge] : (0:ℝ) ≤ (pS r d h : ℝ))
  -- §conjunct 4: `|s| ≤ 2Sp + 1`
  have hss2 : ((|s|:ℤ):ℝ) ≤ 2 * ((2:ℝ)^j * E * (pS r d h : ℝ)) := by
    calc ((|s|:ℤ):ℝ) ≤ (2:ℝ)^(j+1) * E * (pS r d h : ℝ) := hss
      _ = 2 * ((2:ℝ)^j * E * (pS r d h : ℝ)) := by rw [pow_succ]; ring
  have hA_lt : (2:ℝ)^j * E * (pS r d h : ℝ) < (Sp:ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((2:ℝ)^j * E * (pS r d h : ℝ))
    rw [← hSp] at h
    exact h
  have h2A_lt : ((|s|:ℤ):ℝ) < 2 * (Sp:ℝ) + 2 := by linarith [hss2, hA_lt]
  have hs_le : ((|s|:ℤ):ℝ) ≤ 2 * (Sp:ℝ) + 1 := by
    have hcast : (((2*Sp+2:ℕ):ℤ):ℝ) = 2 * (Sp:ℝ) + 2 := by push_cast; ring
    have hc : ((|s|:ℤ):ℝ) < (((2*Sp+2:ℕ):ℤ):ℝ) := by rw [hcast]; exact h2A_lt
    have hn_lt : (|s|:ℤ) < ((2*Sp+2:ℕ):ℤ) := (Int.cast_lt).mp hc
    have hn_le : (|s|:ℤ) ≤ ((2*Sp+1:ℕ):ℤ) := by
      have he : ((2*Sp+2:ℕ):ℤ) = ((2*Sp+1:ℕ):ℤ) + 1 := by push_cast; ring
      omega
    calc ((|s|:ℤ):ℝ) ≤ (((2*Sp+1:ℕ):ℤ):ℝ) := by exact_mod_cast hn_le
      _ = 2 * (Sp:ℝ) + 1 := by push_cast; ring
  -- §conjunct 5: `max 1 (|s|/Sp) ≤ 2.003`
  have hSp_pos : (0:ℝ) < (Sp:ℝ) := by linarith [hSp_ge608]
  have hratio : ((|s|:ℤ):ℝ) / (Sp:ℝ) ≤ 2.003 := by
    rw [div_le_iff₀ hSp_pos]
    nlinarith [hs_le, hSp_ge608]
  have hmax : max 1 (((|s|:ℤ):ℝ) / (Sp:ℝ)) ≤ 2.003 := by
    rw [max_le_iff]; exact ⟨by norm_num, hratio⟩
  -- §conjunct 6: `Tp ≤ (1-ξ) ξ^j ξ^{rJ} T`
  have hTp_le : (Tp:ℝ) ≤ (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ) := by
    rw [hTp]
    apply Nat.floor_le
    have h1m : 0 ≤ 1 - pxi r := by linarith [hxi_le_one]
    have hjnn : 0 ≤ pxi r ^ j := pow_nonneg hxi_nonneg j
    have hJnn : 0 ≤ pxi r ^ (r*J) := pow_nonneg hxi_nonneg (r*J)
    have hTnn : 0 ≤ (pT r d σ : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg h1m hjnn) hJnn) hTnn
  -- §conjunct 7: `Tp + 1 ≤ 7 D`
  have hTp_le_63 : (Tp:ℝ) ≤ 6.3 * pD r d σ := by
    have hprod : pxi r ^ j * pxi r ^ (r*J) ≤ 1 := by
      rw [← pow_add]; exact pow_le_one₀ hxi_nonneg hxi_le_one
    have h1m : 0 ≤ 1 - pxi r := by linarith [hxi_le_one]
    have hTnn : 0 ≤ (pT r d σ : ℝ) := Nat.cast_nonneg _
    have hle : (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ)
        ≤ (1 - pxi r) * (pT r d σ : ℝ) := by
      have hX : (1 - pxi r) * (pxi r ^ j * pxi r ^ (r*J)) ≤ (1 - pxi r) * 1 :=
        mul_le_mul_of_nonneg_left hprod h1m
      calc (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ)
          = ((1 - pxi r) * (pxi r ^ j * pxi r ^ (r*J))) * (pT r d σ : ℝ) := by ring
        _ ≤ ((1 - pxi r) * 1) * (pT r d σ : ℝ) := mul_le_mul_of_nonneg_right hX hTnn
        _ = (1 - pxi r) * (pT r d σ : ℝ) := by ring
    linarith [hTp_le, hle, hT_up]
  have hTp_add : (Tp:ℝ) + 1 ≤ 7 * pD r d σ := by
    nlinarith [hTp_le_63, hD_ge]
  -- §conjunct 11: `2^j q ≤ 2^{r-2}`
  have hb1 : (1:ℝ) ≤ 2 * pxi r ^ r := by linarith [(num_xi hr).2.2.2.2]
  have hq_pos : 0 < q := by
    have hEdiv : 0 < E / pD r d σ := div_pos hE_pos hD_pos
    linarith [hEdiv, hq3]
  have hq_le_one : q ≤ 1 := by
    have hbpos : (0:ℝ) < 2 * pxi r ^ r := by linarith [hb1]
    have hinv : ((2 * pxi r ^ r)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hb1
    have hpow : ((2 * pxi r ^ r)⁻¹) ^ J ≤ 1 :=
      pow_le_one₀ (le_of_lt (inv_pos.mpr hbpos)) hinv
    have hr1 : (1:ℝ) ≤ (r:ℝ) := by linarith [hr2]
    have hstep : ((2 * pxi r ^ r)⁻¹) ^ J / (r:ℝ) ≤ 1 := by
      rw [div_le_one hr0]; linarith [hpow, hr1]
    linarith [hq1, hstep]
  have h2j_le : (2:ℝ)^j ≤ (2:ℝ)^(r-2) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ r - 2)
  have hconj11 : (2:ℝ)^j * q ≤ (2:ℝ)^(r-2) := by
    have h2nn : (0:ℝ) ≤ (2:ℝ)^(r-2) := by positivity
    calc (2:ℝ)^j * q ≤ (2:ℝ)^(r-2) * q := mul_le_mul_of_nonneg_right h2j_le (le_of_lt hq_pos)
      _ ≤ (2:ℝ)^(r-2) * 1 := mul_le_mul_of_nonneg_left hq_le_one h2nn
      _ = (2:ℝ)^(r-2) := by ring
  -- §conjunct 12
  have hSD_ge : (608:ℝ) ≤ (pS r d h : ℝ) * pD r d σ := by
    calc (608:ℝ) = 608 * 1 := by ring
      _ ≤ (pS r d h : ℝ) * pD r d σ :=
          mul_le_mul hS_ge hD_ge_one (by norm_num) (by linarith [hS_ge])
  have hSD_pos : 0 < (pS r d h : ℝ) * pD r d σ := mul_pos hS_pos hD_pos
  exact ⟨hSp_ge608, hSp_le_A, hSp_le_qDS, hs_le, hmax, hTp_le, hTp_add,
    Nat.cast_nonneg _, hD_pos, hD_ge, hS_pos, hS_ge, hconj11, hSD_pos, hSD_ge⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_int_h2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 2000000 in
theorem extrap_int_h2 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : (J : ℝ) ≤ 50 * Real.log (2 * r * d))
    (j : ℕ) (hj : j + 2 ≤ r) (Sp : ℕ)
    (hSp : (Sp : ℝ) = ⌊2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)⌋₊)
    (Tp : ℕ)
    (hTp : (Tp : ℝ) = ⌊(1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ)⌋₊)
    (s : ℤ) (hss : ((|s| : ℤ) : ℝ) ≤ 2 ^ (j + 1) * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ ((2 * pxi r ^ r)⁻¹) ^ J / r)
    (hq3 : pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r d σ ≤ q)
    (hI : 3.422 * 2 ^ j * (6.3 * pxi r ^ j + q) + 0.735 * pxi r ^ (j + r * J) + 1.133 +
        3.03 * 2 ^ j * ((2 * pxi r ^ r)⁻¹) ^ J + 0.044 * (J : ℝ) / Real.log (2 * r * d) - 9 * 2 ^ r ≤
        -2.2 * 2 ^ r) :
    (d : ℝ) * (h : ℝ) * pxi r ^ j * pxi r ^ (r * J) * (pT r d σ : ℝ) +
        (1.133 - 9 * 2 ^ r) * (pS r d h : ℝ) * pD r d σ +
        1.01 * (((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r d σ +
        0.044 * (J : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ +
      ((Tp : ℝ) + 1) * Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 *
        Real.exp (2 * (Sp : ℝ)) * (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1)) +
      Real.log ((2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1)) < 0 := by
  obtain ⟨hSp608, hSp_le, hSp_le_q, hZ_le, hX_le, hTp_le, hTp1_le, hT0, hD0, hD608, hS0, hS608,
    hQ2q, hSD0, hSD608⟩ :=
      extrap_int_h2_bounds_trim hr hd h hh σ hσ J j hj Sp hSp Tp hTp s hss q hq1 hq3
  obtain ⟨hxi0, hxi1, hY1, hYE, hPE, hYB, hP0, hP1, hE0, hE1, hQ21, hQ2le, h2xir, hB1⟩ :=
      extrap_int_h2_xi_facts hr J j hj
  obtain ⟨hT1, hT2, hT3, hS608'⟩ := num_T hr hd hh σ hσ
  have hX1 : (1 : ℝ) ≤ max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ)) := le_max_left _ _
  have hlogY := log_Y24_le hSp608 hX1 hX_le Tp
  set Q2 : ℝ := (2 : ℝ) ^ j with hQ2
  set QJ : ℝ := (2 : ℝ) ^ J with hQJ
  set Pr2 : ℝ := (2 : ℝ) ^ (r - 2) with hPr2
  set Pr : ℝ := (2 : ℝ) ^ r with hPr
  set Pj : ℝ := pxi r ^ j with hPj
  set Ex : ℝ := pxi r ^ (r * J) with hEx
  set Yx : ℝ := pxi r ^ (-((r * J : ℕ) : ℤ)) with hYx
  set Bx : ℝ := ((2 * pxi r ^ r)⁻¹) ^ J with hBx
  set Sx : ℝ := (pS r d h : ℝ) with hSx
  set Dx : ℝ := pD r d σ with hDx
  set Tx : ℝ := (pT r d σ : ℝ) with hTx
  set sR : ℝ := (Sp : ℝ) with hsR
  set tR : ℝ := (Tp : ℝ) with htR
  set zz : ℝ := ((|s| : ℤ) : ℝ) with hzz
  set LL : ℝ := Real.log (2 * r * d) with hLL
  set XX : ℝ := max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ)) with hXX
  set LG : ℝ := Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 *
    Real.exp (2 * (Sp : ℝ)) * XX ^ (2 * (Sp : ℝ) + 1)) with hLG
  set LB : ℝ := Real.log ((2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1)) with hLB
  set LTp : ℝ := Real.log ((Tp : ℝ) + 1) with hLTp
  have hQ20 : (0 : ℝ) < Q2 := by rw [hQ2]; positivity
  have hQJ0 : (0 : ℝ) < QJ := by rw [hQJ]; positivity
  have hPr2pos : (0 : ℝ) ≤ Pr2 := by linarith [hQ21, hQ2le]
  have hpow2 : Pr = Pr2 * 4 := by
    rw [hPr, hPr2, show r = (r - 2) + 2 by omega, pow_add]; norm_num
  have htR0 : (0 : ℝ) ≤ tR := by rw [htR]; positivity
  have hPr4 : (4 : ℝ) ≤ Pr := by
    rw [hPr]
    have hb : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    norm_num at hb ⊢
    linarith [hb]
  have hB0 : (0 : ℝ) ≤ Bx := by
    rw [hBx]
    exact pow_nonneg (le_of_lt (inv_pos.mpr (by have h := pow_pos hxi0 r; linarith))) J
  have hDxle : Dx ≤ Sx * Dx := by
    have h1 : (1 : ℝ) ≤ Sx := by linarith [hS608]
    have h := mul_le_mul_of_nonneg_right h1 hD0.le
    simpa using h
  have hLTp_le : LTp ≤ 612 + Sx * Dx := by
    have h2 : LTp ≤ Real.log (7 * Dx) := by
      rw [hLTp]
      exact Real.log_le_log (by linarith [htR0]) hTp1_le
    have h3 : Real.log (7 * Dx) = Real.log 7 + Real.log Dx :=
      Real.log_mul (by norm_num) (ne_of_gt hD0)
    have h4 : Real.log 7 ≤ 6 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
      linarith
    have h5 : Real.log Dx ≤ 606 + Dx / 608 := by
      have hL : Real.log 608 ≤ 607 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 608 by norm_num)
        linarith
      have h := bw_log_le_of_log_le (a := 608) (t := Dx) (L := 607) (by norm_num) hD608 hL
      linarith
    linarith [h2, h3, h4, h5, hDxle]
  have hPE0 : (0 : ℝ) ≤ Pj * Ex := mul_nonneg hP0 hE0.le
  have hXY0 : (0 : ℝ) ≤ Q2 * Yx * Sx :=
    mul_nonneg (mul_nonneg (by linarith [hQ21]) (le_trans zero_le_one hY1)) hS0.le
  have hPES0 : (0 : ℝ) ≤ Q2 * Pj * Sx :=
    mul_nonneg (mul_nonneg (by linarith [hQ21]) hP0) hS0.le
  have hA : (d : ℝ) * (h : ℝ) * Pj * Ex * Tx ≤ 0.735 * Pj * Ex * Sx * Dx := by
    have hlt := mul_le_mul_of_nonneg_right hT3 hPE0
    linarith [hlt]
  have hsum : sR + zz ≤ 4 * sR := by linarith [hZ_le, hSp608]
  have hC : 1.01 * ((sR + zz) / QJ) * Dx ≤ 4.04 * Q2 * Bx * Sx * Dx := by
    have h1 : (sR + zz) / QJ ≤ (4 * sR) / QJ := div_le_div_of_nonneg_right hsum hQJ0.le
    have h2 : (4 * sR) / QJ ≤ (4 * (Q2 * Yx * Sx)) / QJ :=
      div_le_div_of_nonneg_right (by linarith [hSp_le]) hQJ0.le
    have h4 : (4 * (Q2 * Yx * Sx)) / QJ = 4 * Q2 * (Yx / QJ) * Sx := by ring
    have h3 : (sR + zz) / QJ ≤ 4 * Q2 * (Yx / QJ) * Sx := by linarith [h1, h2, h4]
    have ha : ((sR + zz) / QJ) * Dx ≤ (4 * Q2 * (Yx / QJ) * Sx) * Dx :=
      mul_le_mul_of_nonneg_right h3 hD0.le
    have hb : 1.01 * ((sR + zz) / QJ) * Dx ≤ 1.01 * ((4 * Q2 * (Yx / QJ) * Sx) * Dx) := by
      have h5 : 1.01 * ((sR + zz) / QJ) * Dx = 1.01 * (((sR + zz) / QJ) * Dx) := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left ha (by norm_num)
    have hc : 1.01 * ((4 * Q2 * (Yx / QJ) * Sx) * Dx) = 4.04 * Q2 * Bx * Sx * Dx := by
      rw [hYB]; ring
    exact le_trans hb (le_of_eq hc)
  have hElog : (tR + 1) * LG + LB ≤ 3.48 * sR * (tR + 1) + (tR + 1) + LTp := by
    have h0 : (tR + 1) * (0.05 * sR + 1) = 0.05 * sR * (tR + 1) + (tR + 1) := by ring
    linarith [hlogY, h0]
  have hI' : 3.422 * Q2 * (6.3 * Pj + q) + 0.735 * (Pj * Ex) + 1.133 + 3.03 * Q2 * Bx
      + 0.044 * (J : ℝ) / LL - 9 * Pr ≤ -2.2 * Pr := by linarith [hI, hPE]
  have hSpq : sR ≤ Q2 * q * Dx * Sx := by
    have h0 : Q2 * (q * Dx) * Sx = Q2 * q * Dx * Sx := by ring
    linarith [hSp_le_q, h0]
  have hSpTp : sR * tR ≤ 6.3 * Q2 * Pj * Sx * Dx := by
    have h1 : sR * tR ≤ (Q2 * Yx * Sx) * ((1 - pxi r) * Pj * Ex * Tx) :=
      mul_le_mul hSp_le hTp_le htR0 hXY0
    have h2 : (Q2 * Yx * Sx) * ((1 - pxi r) * Pj * Ex * Tx)
        = Q2 * Pj * Sx * ((1 - pxi r) * Tx * (Yx * Ex)) := by ring
    have h3 : Q2 * Pj * Sx * ((1 - pxi r) * Tx * (Yx * Ex))
        = Q2 * Pj * Sx * ((1 - pxi r) * Tx) := by rw [hYE, mul_one]
    have h4 : Q2 * Pj * Sx * ((1 - pxi r) * Tx) ≤ Q2 * Pj * Sx * (6.3 * Dx) :=
      mul_le_mul_of_nonneg_left hT2 hPES0
    have h5 : Q2 * Pj * Sx * (6.3 * Dx) = 6.3 * Q2 * Pj * Sx * Dx := by ring
    linarith [h1, h2, h3, h4, h5]
  have hE3 : 3.48 * sR * (tR + 1) + (tR + 1) + LTp
      ≤ 3.48 * (6.3 * Q2 * Pj * Sx * Dx + Q2 * q * Dx * Sx) + 7 * Dx + 612 + Sx * Dx := by
    have h1 : 3.48 * sR * (tR + 1) ≤ 3.48 * (6.3 * Q2 * Pj * Sx * Dx + Q2 * q * Dx * Sx) := by
      have h6 : sR * (tR + 1) = sR * tR + sR := by ring
      have h7 : sR * tR + sR ≤ 6.3 * Q2 * Pj * Sx * Dx + Q2 * q * Dx * Sx := by
        linarith [hSpTp, hSpq]
      linarith [h6, h7]
    linarith [h1, hTp1_le, hLTp_le]
  have hHIm : (3.422 * Q2 * (6.3 * Pj + q) + 0.735 * (Pj * Ex) + 1.133 + 3.03 * Q2 * Bx
      + 0.044 * (J : ℝ) / LL - 9 * Pr) * (Sx * Dx) ≤ -2.2 * Pr * (Sx * Dx) :=
    mul_le_mul_of_nonneg_right hI' hSD0.le
  have hdef1 : 3.48 * 6.3 * Q2 * Pj * Sx * Dx ≤ 3.422 * 6.3 * Q2 * Pj * Sx * Dx
      + 0.3654 * (Pr / 4) * (Sx * Dx) := by
    have h1 : Pr2 = Pr / 4 := by linarith [hpow2]
    have hP2 : Q2 * Pj ≤ Pr / 4 := by
      have h0 := mul_le_mul hQ2le hP1 hP0 hPr2pos
      linarith [h0, h1]
    have h4 : (Q2 * Pj) * (Sx * Dx) ≤ (Pr / 4) * (Sx * Dx) :=
      mul_le_mul_of_nonneg_right hP2 hSD0.le
    have h5 : (Q2 * Pj) * (Sx * Dx) = Q2 * Pj * Sx * Dx := by ring
    linarith [h4, h5]
  have hdef2 : 3.48 * Q2 * q * Dx * Sx ≤ 3.422 * Q2 * q * Dx * Sx + 0.058 * (Pr / 4) * (Sx * Dx) := by
    have h1 : Pr2 = Pr / 4 := by linarith [hpow2]
    have h2 : Q2 * q ≤ Pr / 4 := by linarith [hQ2q, h1]
    have h4 : (Q2 * q) * (Sx * Dx) ≤ (Pr / 4) * (Sx * Dx) :=
      mul_le_mul_of_nonneg_right h2 hSD0.le
    have h5 : (Q2 * q) * (Sx * Dx) = Q2 * q * Dx * Sx := by ring
    linarith [h4, h5]
  have hdefB : 4.04 * Q2 * Bx * Sx * Dx ≤ 3.03 * Q2 * Bx * Sx * Dx + 1.01 * (Pr / 4) * (Sx * Dx) := by
    have h1 : Pr2 = Pr / 4 := by linarith [hpow2]
    have h2 : Q2 * Bx ≤ Pr / 4 := by
      have h0 := mul_le_mul hQ2le hB1 hB0 hPr2pos
      linarith [h0, h1]
    have h4 : (Q2 * Bx) * (Sx * Dx) ≤ (Pr / 4) * (Sx * Dx) :=
      mul_le_mul_of_nonneg_right h2 hSD0.le
    have h5 : (Q2 * Bx) * (Sx * Dx) = Q2 * Bx * Sx * Dx := by ring
    linarith [h4, h5]
  have h7D : 7 * Dx ≤ 7 * (Sx * Dx) / 608 := by
    have h1 : Dx ≤ Sx * Dx / 608 := by
      have h2 : (608 : ℝ) * Dx ≤ Sx * Dx := mul_le_mul_of_nonneg_right hS608 hD0.le
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 608)]
      linarith [h2]
    linarith [h1]
  have hfinal : (d : ℝ) * (h : ℝ) * Pj * Ex * Tx + (1.133 - 9 * Pr) * Sx * Dx
      + 1.01 * ((sR + zz) / QJ) * Dx + 0.044 * (J : ℝ) / LL * Sx * Dx + (tR + 1) * LG + LB
      ≤ -2.2 * Pr * (Sx * Dx) + 1.4334 * (Pr / 4) * (Sx * Dx) + 7 * (Sx * Dx) / 608
        + 612 + Sx * Dx := by
    linarith [hA, hC, hElog, hE3, hHIm, hdef1, hdef2, hdefB, h7D]
  have hPrSD : 4 * (Sx * Dx) ≤ Pr * (Sx * Dx) := mul_le_mul_of_nonneg_right hPr4 hSD0.le
  linarith [hfinal, hPrSD, hSD608]

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_int_step -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `extrap_int_step`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-- BW §19 induction step `j → j+1` (`0 ≤ j ≤ r−2`) at descent level `J` (p. 53–54; p. 58 "goes through with S^{(J)}, T^{(J)} in place of S, T"): vanishing of `g^{(J)}(s;t)` for `|s| ≤ 2^jS^{(J)}`, `|t| ≤ ξ^jT^{(J)}` extends to `|s| ≤ 2^{j+1}S^{(J)}`, `|t| ≤ ξ^{j+1}T^{(J)}`. Proof: suppose `g(s;t) ≠ 0`; `extrap_core` with `f = f^{(J)}(·;t)`, `S' = ⌊2^jS^{(J)}⌋`, `R = 7·2S'`, `F = B(z;S')^{T'+1}`, `T' = [(1−ξ)ξ^jT^{(J)}]`, `η = 1/3`, `κ = 1`; `U` from `est16` (`T* = ξ^jT^{(J)}`), `V` from `est21` (`T'' = ξ^{j+1}T^{(J)}`), `W` from `bprod_real_le`, `Y` from `bprod_ratio24`; conditions from `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`. The hypothesis `hnd` (`2^J ≤ D_j` for some `j`, hence `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`) is needed: see `num19_half`. -/
theorem extrap_int_step {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r (dK K) σ j : ℝ))
    (μ : Fin r → ℕ) (j : ℕ) (hj : j + 2 ≤ r)
    (hvan : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 ^ j * SJ K r b v J)) 1 (pxi r ^ j * TJ K σ J)) :
    VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 ^ (j + 1) * SJ K r b v J)) 1 (pxi r ^ (j + 1) * TJ K σ J) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd1 : 1 ≤ dK K := by
    have hpos : 0 < dK K := by
      haveI : Nontrivial K := inferInstance
      exact Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hT := num_T hr hd1 hh19 σ hσ
  have hS608 : (608 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := hT.2.2.2
  have hdhT : (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) ≤
      0.735 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := hT.2.2.1
  have hTlow : 6.297 * pD r (dK K) σ ≤ (1 - pxi r) * (pT r (dK K) σ : ℝ) := hT.1
  have hTup : (1 - pxi r) * (pT r (dK K) σ : ℝ) ≤ 6.3 * pD r (dK K) σ := hT.2.1
  have hDlow : 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) * Real.log (2 * r * (dK K : ℝ)) ≤
      pD r (dK K) σ := (num_D_lower hr hd1 σ hσ).1
  have hxi := num_xi hr
  have hlog2rd : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    apply Real.log_pos
    have h5 : (1 : ℝ) ≤ r := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hr)
    have h6 : (1 : ℝ) ≤ dK K := by exact_mod_cast hd1
    nlinarith
  have hξpos : 0 < pxi r := by
    have h1 : (0.536 : ℝ) / r ≤ 0.268 := by
      rw [div_le_iff₀ (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr))]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have h2 : pxi r = 1 - 0.536 / r := rfl
    rw [h2]; linarith
  have hξle1 : pxi r ≤ 1 := by
    have h2 : pxi r = 1 - 0.536 / r := rfl
    rw [h2]
    have : (0 : ℝ) ≤ 0.536 / r := by positivity
    linarith
  have hSD : 0 < (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := by
    have h1 : 0 < (pS r (dK K) (acH K b v) : ℝ) := by linarith
    have h2 : 0 < pD r (dK K) σ := by
      have h3 : 0 < 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) * Real.log (2 * r * (dK K : ℝ)) := by
        have : (0 : ℝ) < (r : ℝ) ^ r := by positivity
        positivity
      linarith
    positivity
  have hDpos : 0 < pD r (dK K) σ := by
    have h1 : 0 < (pS r (dK K) (acH K b v) : ℝ) := by linarith
    nlinarith [hSD, h1]
  obtain ⟨j0, hj0⟩ := hnd
  have hDge2J : (2 : ℝ) ^ J ≤ pD r (dK K) σ / r := by
    have h1 : (pDj r (dK K) σ j0 : ℝ) ≤ pD r (dK K) σ / r := (num_D_lower hr hd1 σ hσ).2 j0
    linarith
  rw [VanSet] at hvan ⊢
  intro s hs t0 t ht
  rw [ballZ] at hs
  simp only [Set.mem_setOf_eq] at hs
  rw [Nat.cast_one, div_one]
  change acg φ α b k L ι v σ p J μ t0 t (s : ℂ) = 0
  by_cases hsmall : ((|s| : ℤ) : ℝ) ≤ 2 ^ j * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ))
  · have h1 : s ∈ ballZ (2 ^ j * SJ K r b v J) := by
      rw [ballZ]; simp only [Set.mem_setOf_eq]
      exact hsmall
    have h2 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r ^ j * TJ K σ J := by
      refine le_trans ht ?_
      have h4 : pxi r ^ (j + 1) * TJ K σ J =
          pxi r ^ (j + 1) * (pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) := rfl
      have h5 : pxi r ^ j * TJ K σ J =
          pxi r ^ j * (pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) := rfl
      rw [h4, h5, pow_succ]
      have h7 : (0:ℝ) ≤ pxi r ^ j * (pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) := by positivity
      nlinarith [h7, hξle1]
    have h3 := hvan s h1 t0 t h2
    simpa only [acg, Nat.cast_one, div_one] using h3
  · by_contra hg
    have hss : ((|s| : ℤ) : ℝ) ≤ 2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) := by
      have h1 : 2 ^ (j + 1) * SJ K r b v J =
          2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) := rfl
      rw [h1] at hs
      exact hs
    have hgt : 2 ^ j * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) < ((|s| : ℤ) : ℝ) :=
      not_le.mp hsmall
    have hss_l : ((|s| : ℤ) : ℝ) ≤
        2 ^ (j + 1) * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) := by
      have h4 : 2 ^ (j + 1) * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) =
          2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) := by ring
      rw [h4]; exact hss
    have hss2 : ((|s| : ℤ) : ℝ) ≤
        2 * (2 ^ j * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ))) := by
      have h4 : 2 * (2 ^ j * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ))) =
          2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) := by ring
      rw [h4]; exact hss
    let Sp : ℕ := ⌊2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)⌋₊
    let Tp : ℕ := ⌊(1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)⌋₊
    have hSp_def : (Sp : ℝ) = ⌊2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)⌋₊ := rfl
    have hTp_def : (Tp : ℝ) = ⌊(1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)⌋₊ := rfl
    have hSp_le : (Sp : ℝ) ≤ 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) := by
      rw [hSp_def]; exact Nat.floor_le (by positivity)
    have hSp_lt : 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) < (Sp : ℝ) + 1 := by
      rw [hSp_def]; exact Nat.lt_floor_add_one _
    have hpow1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hpowξ : (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_le_inv₀ (by positivity)]
      exact pow_le_one₀ hξpos.le hξle1
    have hSp608 : 608 ≤ Sp := by
      have h1 : (608 : ℝ) ≤ 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) := by
        have h4 : (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := hpowξ
        have h5 : (608 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := hS608
        have h6 : (1 : ℝ) * 1 * 608 ≤ 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) *
            (pS r (dK K) (acH K b v) : ℝ) := by
          apply mul_le_mul (mul_le_mul hpow1 hpowξ (by norm_num) (by positivity)) h5 (by norm_num) (by positivity)
        linarith
      exact Nat.le_floor h1
    have hSp608R : (608 : ℝ) ≤ (Sp : ℝ) := by exact_mod_cast hSp608
    let U : ℝ := (dK K : ℝ) * (acH K b v : ℝ) * pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) +
        1.055 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
        1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ +
        0.044 * (J : ℝ) / Real.log (2 * r * dK K) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ
    let V : ℝ := (dK K : ℝ) * (acH K b v : ℝ) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) +
        (1.133 - 9 * 2 ^ r) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
        1.01 * (((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ +
        0.044 * (J : ℝ) / Real.log (2 * r * dK K) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ
    let W : ℝ := (2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ)))
    let Y : ℝ := ((Tp : ℝ) + 1) * Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 *
        (Sp : ℝ) ^ 2 * Real.exp (2 * (Sp : ℝ)) * (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1))
    have hSunfold : (pS r (dK K) (acH K b v) : ℝ) = (pS r (dK K) (acH K b v) : ℝ) := rfl
    have hss0 : 0 ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg s
    have hSpos : 0 < (pS r (dK K) (acH K b v) : ℝ) := by linarith
    have hs16 : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * (pS r (dK K) (acH K b v) : ℝ) := by
      have h2J : (0 : ℝ) < 2 ^ J := by positivity
      have hSnn : (0:ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := hSpos.le
      have h2ξ : (1:ℝ) ≤ 2 * pxi r ^ r := by linarith [hxi.2.2.2.2]
      have hξb : pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J ≤ 1 := by
        have hinv2 : pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J = ((2 * pxi r ^ r)⁻¹) ^ J := by
          rw [zpow_neg, zpow_natCast, pow_mul, div_eq_mul_inv, ← mul_inv, ← mul_pow, inv_pow,
            show (pxi r ^ r) * 2 = 2 * pxi r ^ r from by ring]
        rw [hinv2]
        apply pow_le_one₀ (by positivity)
        rw [inv_le_one₀ (by positivity)]
        linarith [h2ξ]
      have h2j : (2 : ℝ) ^ (j + 1) ≤ 2 ^ r := by
        apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2); omega
      have h0ξ : (0:ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J := by positivity
      have hm : 2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J) ≤ 2 ^ r :=
        le_trans (mul_le_mul h2j hξb h0ξ (by positivity)) (by norm_num)
      have hsplit : (2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) *
            (pS r (dK K) (acH K b v) : ℝ))) / 2 ^ J =
          2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J) * (pS r (dK K) (acH K b v) : ℝ) := by
        rw [mul_div_assoc]; ring
      calc ((|s| : ℤ) : ℝ) / 2 ^ J
          ≤ (2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) *
              (pS r (dK K) (acH K b v) : ℝ))) / 2 ^ J :=
            div_le_div_of_nonneg_right hss h2J.le
        _ = 2 ^ (j + 1) * (pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J) *
              (pS r (dK K) (acH K b v) : ℝ) := hsplit
        _ ≤ 2 ^ r * (pS r (dK K) (acH K b v) : ℝ) := mul_le_mul_of_nonneg_right hm hSnn
    have hUval : U = (dK K : ℝ) * (acH K b v : ℝ) * pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) +
        1.055 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
        1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ +
        0.044 * (J : ℝ) / Real.log (2 * r * dK K) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := rfl
    have hVval : V = (dK K : ℝ) * (acH K b v : ℝ) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) +
        (1.133 - 9 * 2 ^ r) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
        1.01 * (((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ +
        0.044 * (J : ℝ) / Real.log (2 * r * dK K) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := rfl
    have hWval : W = (2 * (Sp : ℝ) + 1) * ((Tp : ℝ) + 1) *
        (Real.log (7.2 * (Sp : ℝ)) - Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ))) := rfl
    have hYval : Y = ((Tp : ℝ) + 1) * Real.log ((2 * Real.pi / 3)⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 *
        (Sp : ℝ) ^ 2 * Real.exp (2 * (Sp : ℝ)) *
        (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1)) := rfl
    have habsS : |(s : ℝ)| = ((|s| : ℤ) : ℝ) := by
      have h2 : (s : ℝ) = ((s : ℤ) : ℝ) := by push_cast; ring
      rw [h2, ← Int.cast_abs]
    have hsnorm : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by rw [Complex.norm_intCast, Int.cast_abs]
    -- (i) hU from est16
    have hTst16 : pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) ≤ acT K σ := by
      have h2 : pxi r ^ (j + 1) * pxi r ^ (r * J) ≤ 1 := by
        rw [← pow_add]
        exact pow_le_one₀ hξpos.le hξle1
      have h3 : (0:ℝ) ≤ (pT r (dK K) σ : ℝ) := by simp only [pT]; positivity
      have h4 : (pT r (dK K) σ : ℝ) ≤ acT K σ := le_of_eq rfl
      nlinarith [h2, h3, h4]
    have ht16 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by
      have h1 : pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) = pxi r ^ (j + 1) * TJ K σ J := by
        rw [TJ]; ring
      rw [h1]; exact ht
    have hU : ∀ z : ℂ, ‖z‖ = 7.2 * (Sp : ℝ) →
        ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤
          ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ * Real.exp U := by
      intro z hz
      have h := est16 H J hJ μ (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) hTst16 t0 t ht16 s hs16 hg z
      rw [hz] at h
      have hstep : (dK K : ℝ) * (acH K b v : ℝ) *
            (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
            1.055 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
            1.008 * ((7.2 * (Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ +
            kumJ K b v σ J = U := by
        rw [hUval, kumJ]
        ring_nf
      rw [hstep] at h
      exact h
    -- (ii) hV from est21
    have hTst21 : pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) ≤ acT K σ := by
      have h2 : pxi r ^ j * pxi r ^ (r * J) ≤ 1 := by
        rw [← pow_add]
        exact pow_le_one₀ hξpos.le hξle1
      have h3 : (0:ℝ) ≤ (pT r (dK K) σ : ℝ) := by simp only [pT]; positivity
      have h4 : (pT r (dK K) σ : ℝ) ≤ acT K σ := le_of_eq rfl
      nlinarith [h2, h3, h4]
    have hTpsum : (Tp : ℝ) + pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) ≤
        pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by
      have h1 : (Tp : ℝ) ≤ (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by
        rw [hTp_def]
        exact Nat.floor_le (by positivity)
      have h7 : (1 - pxi r) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) +
          pxi r * (pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) =
          pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by ring
      have h2 : pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) =
          pxi r * (pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) := by
        rw [pow_succ]; ring
      rw [h2]; linarith [h1, h7]
    have hV : ∀ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), ∀ m : ℕ, m ≤ Tp →
        ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m (l : ℂ)‖ ≤
          ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ * Real.exp V := by
      intro l hl m hm
      have hmem : -(Sp : ℤ) ≤ l ∧ l ≤ (Sp : ℤ) := Finset.mem_Icc.mp hl
      have hlm : (|l| : ℤ) ≤ (Sp : ℤ) := abs_le.mpr hmem
      have hlmR : ((|l| : ℤ) : ℝ) ≤ (Sp : ℝ) := by exact_mod_cast hlm
      have hlmS : ((|l| : ℤ) : ℝ) ≤
          2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) :=
        le_trans hlmR hSp_le
      have hTpnn : (0:ℝ) ≤ (Tp : ℝ) := by positivity
      have hvan21 : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ),
          ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ (Tp : ℝ) + pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) →
          acg φ α b k L ι v σ p J μ t0' t' (l : ℂ) = 0 := by
        intro t0' t' ht'
        have h1 : ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) :=
          le_trans ht' hTpsum
        have h2 : l ∈ ballZ (2 ^ j * SJ K r b v J) := by
          rw [ballZ]; simp only [Set.mem_setOf_eq]
          rw [show 2 ^ j * SJ K r b v J =
              2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ) from by
            rw [SJ]; ring]
          exact hlmS
        have h3 : ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ pxi r ^ j * TJ K σ J := by
          have h5 : pxi r ^ j * TJ K σ J = pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by
            rw [TJ]; ring
          rw [h5]; exact h1
        have h6 := hvan l h2 t0' t' h3
        simpa only [acg, Nat.cast_one, div_one] using h6
      have ht21 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤
          pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by
        have he : pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) =
            pxi r ^ (j + 1) * TJ K σ J := by rw [TJ]; ring
        rw [he]; exact ht
      have hmR : (m : ℝ) ≤ (Tp : ℝ) := by exact_mod_cast hm
      have hVE : (dK K : ℝ) * (acH K b v : ℝ) * (pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) =
          (dK K : ℝ) * (acH K b v : ℝ) * pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) := by ring
      have h := est21 H J hJ μ (pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) hTst21 (Tp : ℝ)
          (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) hTpnn hTpsum (l : ℂ) hvan21 t0 t ht21 m hmR s hs16 hg
      have hl' : ‖(l : ℂ)‖ = ((|l| : ℤ) : ℝ) := by
        rw [Complex.norm_intCast, Int.cast_abs]
      rw [hl'] at h
      have h3 : ((|l| : ℤ) : ℝ) + ((|s| : ℤ) : ℝ) ≤ (Sp : ℝ) + ((|s| : ℤ) : ℝ) := by linarith
      have h4 : (((|l| : ℤ) : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J ≤
          ((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J :=
        div_le_div_of_nonneg_right h3 (by positivity)
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hvv : (dK K : ℝ) * (acH K b v : ℝ) *
            (pxi r ^ j * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
            (1.133 - 9 * 2 ^ r) * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ +
            1.01 * (((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ + kumJ K b v σ J
          = V := by
        rw [hVval, kumJ]
        ring_nf
      rw [← hvv]
      have h5 : 1.01 * ((((|l| : ℤ) : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ ≤
          1.01 * (((Sp : ℝ) + ((|s| : ℤ) : ℝ)) / 2 ^ J) * pD r (dK K) σ := by
        apply mul_le_mul_of_nonneg_right _ hDpos.le
        exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      linarith [h5]
    -- (iii) hW from bprod_real_le
    have hsx : |(s : ℝ)| ≤ 7.2 * (Sp : ℝ) := by
      rw [habsS]
      have h3 : ((|s| : ℤ) : ℝ) ≤ 2 * (Sp : ℝ) + 2 := by linarith [hss2, hSp_lt]
      linarith [h3, hSp608R]
    have hW : ‖∏ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l (s : ℂ) ^ (Tp + 1)‖ ≤
        Real.exp (-W) := by
      have hb := (bprod_real_le (7.2 * (Sp : ℝ)) Sp (by linarith) (s : ℝ) hsx).1
      rw [habsS] at hb
      have h1 : (∏ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l (s : ℂ) ^ (Tp + 1)) =
          (bprod (7.2 * (Sp : ℝ)) Sp (s : ℂ)) ^ (Tp + 1) := by
        rw [bprod, Finset.prod_pow]
      rw [h1, norm_pow]
      have h3 : ((s : ℂ)) = ((s : ℝ) : ℂ) := Complex.ofReal_intCast s
      rw [h3]
      have hb' : ‖bprod (7.2 * (Sp : ℝ)) Sp ((s : ℝ) : ℂ)‖ ≤
          (max ((|s| : ℤ) : ℝ) (Sp : ℝ) / (7.2 * (Sp : ℝ))) ^ (2 * Sp + 1) := hb
      have hApos : 0 < max ((|s| : ℤ) : ℝ) (Sp : ℝ) / (7.2 * (Sp : ℝ)) := by
        have h5 : (0:ℝ) < max ((|s| : ℤ) : ℝ) (Sp : ℝ) :=
          lt_of_lt_of_le (by linarith : (0:ℝ) < (Sp:ℝ)) (le_max_right _ _)
        positivity
      have hAeq : max ((|s| : ℤ) : ℝ) (Sp : ℝ) / (7.2 * (Sp : ℝ)) =
          Real.exp (Real.log (max ((|s| : ℤ) : ℝ) (Sp : ℝ)) - Real.log (7.2 * (Sp : ℝ))) := by
        rw [← Real.exp_log hApos]
        congr 1
        rw [Real.log_div (by positivity) (by positivity)]
      calc ‖bprod (7.2 * (Sp : ℝ)) Sp ((s : ℝ) : ℂ)‖ ^ (Tp + 1)
          ≤ ((max ((|s| : ℤ) : ℝ) (Sp : ℝ) / (7.2 * (Sp : ℝ))) ^ (2 * Sp + 1)) ^ (Tp + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hb' _
        _ = (max ((|s| : ℤ) : ℝ) (Sp : ℝ) / (7.2 * (Sp : ℝ))) ^ ((2 * Sp + 1) * (Tp + 1)) := by
            rw [pow_mul]
        _ = Real.exp (-W) := by
            rw [hWval, hAeq, ← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
    -- (iv) hY from bprod_ratio24
    have hY : ∀ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), ∀ z : ℂ, ‖z - (l : ℂ)‖ = 1 / 3 →
        ‖∏ l' ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l' (s : ℂ) ^ (Tp + 1)‖ ≤
          ‖∏ l' ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l' z ^ (Tp + 1)‖ * Real.exp Y := by
      intro l hl z hz
      have hmem : -(Sp : ℤ) ≤ l ∧ l ≤ (Sp : ℤ) := Finset.mem_Icc.mp hl
      have hlm : (|l| : ℤ) ≤ (Sp : ℤ) := abs_le.mpr hmem
      have hXR : (Sp : ℝ) + 1 / 3 ≤ 7.2 * (Sp : ℝ) := by linarith [hSp608R]
      have hb := bprod_ratio24 (7.2 * (Sp : ℝ)) (1 / 3) (by norm_num) (by norm_num) Sp (by omega)
        hXR l hlm z hz (s : ℝ) hsx
      rw [habsS] at hb
      have h1 : (∏ l' ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l' (s : ℂ) ^ (Tp + 1)) =
          (bprod (7.2 * (Sp : ℝ)) Sp (s : ℂ)) ^ (Tp + 1) := by rw [bprod, Finset.prod_pow]
      have h2 : (∏ l' ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), bfac (7.2 * (Sp : ℝ)) l' z ^ (Tp + 1)) =
          (bprod (7.2 * (Sp : ℝ)) Sp z) ^ (Tp + 1) := by rw [bprod, Finset.prod_pow]
      have h3 : ((s : ℂ)) = ((s : ℝ) : ℂ) := Complex.ofReal_intCast s
      rw [h1, h2, norm_pow, norm_pow, h3]
      have hY24eq : (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1) =
          (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * Sp + 1) := by
        rw [show (2 * (Sp : ℝ) + 1) = ((2 * Sp + 1 : ℕ) : ℝ) from by push_cast; ring,
          Real.rpow_natCast]
      have hb' : ‖bprod (7.2 * (Sp : ℝ)) Sp ((s : ℝ) : ℂ)‖ ≤ ‖bprod (7.2 * (Sp : ℝ)) Sp z‖ *
          ((2 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 * Real.exp (2 * (Sp : ℝ)) *
            (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1)) := by
        rw [hY24eq]
        exact hb
      have hY24pos : 0 < ((2 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 *
          Real.exp (2 * (Sp : ℝ)) * (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1)) := by
        positivity
      calc ‖bprod (7.2 * (Sp : ℝ)) Sp ((s : ℝ) : ℂ)‖ ^ (Tp + 1)
          ≤ (‖bprod (7.2 * (Sp : ℝ)) Sp z‖ * ((2 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 *
              (Sp : ℝ) ^ 2 * Real.exp (2 * (Sp : ℝ)) *
              (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1))) ^ (Tp + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hb' _
        _ = ‖bprod (7.2 * (Sp : ℝ)) Sp z‖ ^ (Tp + 1) *
              (((2 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 *
                Real.exp (2 * (Sp : ℝ)) *
                (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1))) ^ (Tp + 1) := mul_pow _ _ _
        _ = ‖bprod (7.2 * (Sp : ℝ)) Sp z‖ ^ (Tp + 1) * Real.exp Y := by
            have key : ((2 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3 : ℝ))⁻¹ ^ 2 * (Sp : ℝ) ^ 2 *
                Real.exp (2 * (Sp : ℝ)) *
                (max 1 (((|s| : ℤ) : ℝ) / (Sp : ℝ))) ^ (2 * (Sp : ℝ) + 1)) ^ (Tp + 1) = Real.exp Y := by
              rw [hYval, ← Real.exp_log hY24pos, ← Real.exp_nat_mul]
              congr 1
              push_cast
              ring
            rw [key]
    -- ============ the numerical input ============
    have hJ' : (J : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      have h1 : (pI r (dK K) : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
        rw [pI]
        exact Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast hJ) h1
    let q : ℝ := pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r (dK K) σ
    have hq0 : 0 ≤ q := by
      have h1 : (0:ℝ) < pxi r ^ (-((r * J : ℕ) : ℤ)) := by positivity
      have h2 : (0:ℝ) < pD r (dK K) σ := hDpos
      positivity
    have hq1 : q ≤ ((2 * pxi r ^ r)⁻¹) ^ J / r := by
      have hrpos : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
      have h3 : (r : ℝ) * 2 ^ J ≤ pD r (dK K) σ := by
        have h5 := (le_div_iff₀ hrpos).mp hDge2J
        linarith
      have h4 : q ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) / ((r : ℝ) * 2 ^ J) := by
        show pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r (dK K) σ ≤
          pxi r ^ (-((r * J : ℕ) : ℤ)) / ((r:ℝ) * 2^J)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      have h6 : pxi r ^ (-((r * J : ℕ) : ℤ)) / ((r : ℝ) * 2 ^ J) =
          (pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J) / r := by
        field_simp
      have hinv2 : pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ J = ((2 * pxi r ^ r)⁻¹) ^ J := by
        rw [zpow_neg, zpow_natCast, pow_mul, div_eq_mul_inv, ← mul_inv, ← mul_pow, inv_pow,
          show (pxi r ^ r) * 2 = 2 * pxi r ^ r from by ring]
      rw [h6, hinv2] at h4
      exact h4
    have hq3 : pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r (dK K) σ ≤ q := le_of_eq rfl
    have hq2 : q ≤ ((pxi r ^ r)⁻¹) ^ J / (2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) *
        Real.log (2 * r * (dK K : ℝ))) := by
      have hDmin : 0 < 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) * Real.log (2 * r * (dK K : ℝ)) := by
        have h1 : (0:ℝ) < (r:ℝ)^r := by positivity
        have h2 : (0:ℝ) < (dK K:ℝ) := by exact_mod_cast hd1
        have h3 : (0:ℝ) < Real.log (2 * r * (dK K:ℝ)) := hlog2rd
        positivity
      have h4 : q ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) / (2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) *
          Real.log (2 * r * (dK K : ℝ))) := by
        show pxi r ^ (-((r * J : ℕ) : ℤ)) / pD r (dK K) σ ≤ _
        exact div_le_div_of_nonneg_left (by positivity) hDmin hDlow
      have h5 : pxi r ^ (-((r * J : ℕ) : ℤ)) = ((pxi r ^ r)⁻¹) ^ J := by
        rw [zpow_neg, zpow_natCast, pow_mul, inv_pow]
      rw [h5] at h4
      exact h4
    have hI : 3.422 * 2 ^ j * (6.3 * pxi r ^ j + q) + 0.735 * pxi r ^ (j + r * J) + 1.133 +
        3.03 * 2 ^ j * ((2 * pxi r ^ r)⁻¹) ^ J + 0.044 * (J : ℝ) / Real.log (2 * r * dK K) - 9 * 2 ^ r ≤
        -2.2 * 2 ^ r := (num19_int hr hd1 J hJ' j hj q hq0 hq1 hq2).2
    have hJP : 0.735 * pxi r ^ (j + 1 + r * J) + 1.055 + 0.044 * (J : ℝ) / Real.log (2 * r * dK K) +
        9.30 * (2 : ℝ) ^ j * ((2 * pxi r ^ r)⁻¹) ^ J - 16.05 * (2 * pxi r) ^ j ≤ -1 :=
      num19_int_JP_lo hr hd1 J hJ' j hj
    have h1 : Real.log (7.2 * (Sp : ℝ) / (7.2 * (Sp : ℝ) - ‖(s : ℂ)‖)) + U - W < -Real.log 2 := by
      have h := extrap_int_h1 hr hd1 (acH K b v) hh19 σ hσ J hJ' j hj Sp hSp_def Tp hTp_def s hss_l hJP
      have hsnorm : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by rw [Complex.norm_intCast, Int.cast_abs]
      rw [hsnorm, hUval, hWval]
      exact h
    have h2 : Real.log (((Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)).card : ℝ) * ((Tp : ℝ) + 1)) +
        Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)) + V + Y < -Real.log 2 := by
      have h := extrap_int_h2 hr hd1 (acH K b v) hh19 σ hσ J hJ' j hj Sp hSp_def Tp hTp_def s hss_l
        q hq0 hq1 hq3 hI
      have hZcard : (((Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)).card : ℝ)) = 2 * (Sp : ℝ) + 1 := by
        have h1 : (((Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)).card : ℤ)) = 2 * (Sp : ℤ) + 1 := by
          rw [Int.card_Icc_of_le (a := -(Sp : ℤ)) (b := (Sp : ℤ)) (by omega)]
          ring
        have h2 : (((Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)).card : ℝ)) =
            ((((Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)).card : ℤ)) : ℝ) := by push_cast; rfl
        rw [h2, h1]
        push_cast
        ring
      rw [hZcard, hVval, hYval]
      have hlog : Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)) = -Real.log 2 := by
        rw [show (1/3 : ℝ) / (1 - 1/3) = 1/2 from by norm_num,
          Real.log_div one_ne_zero (by norm_num), Real.log_one]
        ring
      rw [hlog]
      linarith
    -- ============ the extrapolation core ============
    have hdiff : Differentiable ℂ (fun z : ℂ => acf φ α b k L ι v σ p J μ t0 t z) :=
      fAt_differentiable (ellM φ α b k v L) (QJ φ b k L ι v σ p J μ t0 t)
    have hδ : 0 < 7.2 * (Sp : ℝ) - ‖(s : ℂ)‖ := by
      have h3 : ((|s| : ℤ) : ℝ) ≤ 2 * (Sp : ℝ) + 2 := by linarith [hss2, hSp_lt]
      rw [hsnorm]; linarith [h3, hSp608R]
    have hsR' : ‖(s : ℂ)‖ + (7.2 * (Sp : ℝ) - ‖(s : ℂ)‖) ≤ 7.2 * (Sp : ℝ) := by linarith
    have hsZ : ∀ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), (1 : ℝ) ≤ ‖(s : ℂ) - (l : ℂ)‖ := by
      intro l hl
      have hmem : -(Sp : ℤ) ≤ l ∧ l ≤ (Sp : ℤ) := Finset.mem_Icc.mp hl
      have hlm : (|l| : ℤ) ≤ (Sp : ℤ) := abs_le.mpr hmem
      have hlmR : ((|l| : ℤ) : ℝ) ≤ (Sp : ℝ) := by exact_mod_cast hlm
      have hlt : ((|l| : ℤ) : ℝ) < ((|s| : ℤ) : ℝ) := by
        have h2 : (Sp : ℝ) ≤ 2 ^ j * pxi r ^ (-((r * J : ℕ) : ℤ)) *
            (pS r (dK K) (acH K b v) : ℝ) := hSp_le
        linarith [hgt]
      have hsl : s ≠ l := by
        intro h
        rw [h] at hlt
        exact lt_irrefl _ hlt
      have h3 : ‖(s : ℂ) - (l : ℂ)‖ = ((|s - l| : ℤ) : ℝ) := by
        have h4 : (s : ℂ) - (l : ℂ) = ((s - l : ℤ) : ℂ) := by push_cast; ring
        rw [h4, Complex.norm_intCast, Int.cast_abs]
      have h5 : (1 : ℤ) ≤ |s - l| := Int.one_le_abs (sub_ne_zero.mpr hsl)
      have h6 : (1 : ℝ) ≤ ((|s - l| : ℤ) : ℝ) := by exact_mod_cast h5
      rw [h3]; exact h6
    have hZ : ∀ l ∈ Finset.Icc (-(Sp : ℤ)) (Sp : ℤ), ((|l| : ℤ) : ℝ) + 1 / 3 < 7.2 * (Sp : ℝ) := by
      intro l hl
      have hmem : -(Sp : ℤ) ≤ l ∧ l ≤ (Sp : ℤ) := Finset.mem_Icc.mp hl
      have hlm : (|l| : ℤ) ≤ (Sp : ℤ) := abs_le.mpr hmem
      have hlmR : ((|l| : ℤ) : ℝ) ≤ (Sp : ℝ) := by exact_mod_cast hlm
      linarith [hSp608R]
    -- the auxiliary estimates (14) and (15) at `s`, giving `‖f s‖ > 0`
    have hkum22 : kumJ K b v σ J ≤ 2.2 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := by
      rw [kumJ]
      have hJle : (J : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := hJ'
      have hSDnn : 0 ≤ (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := (mul_pos hSpos hDpos).le
      calc 0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ)) *
            (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ
          = (0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ))) *
            ((pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) := by ring
        _ ≤ 2.2 * ((pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) := by
            apply mul_le_mul_of_nonneg_right _ hSDnn
            rw [div_le_iff₀ hlog2rd]
            nlinarith
        _ = 2.2 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := by ring
    have hSD001 : Real.log 2 ≤ 0.001 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ :=
      (num_kum hr hd1 hh19 σ hσ J).2.2
    have hTs16 : (dK K : ℝ) * (acH K b v : ℝ) *
        (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) ≤
        0.735 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ := by
      have h1 : (pxi r ^ (j + 1) * pxi r ^ (r * J)) ≤ 1 := by
        rw [← pow_add]; exact pow_le_one₀ hξpos.le hξle1
      have h2 : (pxi r ^ (j + 1) * pxi r ^ (r * J)) * (pT r (dK K) σ : ℝ) ≤
          1 * (pT r (dK K) σ : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by simp only [pT]; positivity)
      have h3 : (dK K : ℝ) * (acH K b v : ℝ) * (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) ≤
          (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
        have h4 : (0:ℝ) ≤ (dK K : ℝ) * (acH K b v : ℝ) := by positivity
        calc (dK K : ℝ) * (acH K b v : ℝ) * (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ))
            = ((dK K : ℝ) * (acH K b v : ℝ)) * ((pxi r ^ (j + 1) * pxi r ^ (r * J)) * (pT r (dK K) σ : ℝ)) := by
              ring
          _ ≤ ((dK K : ℝ) * (acH K b v : ℝ)) * (1 * (pT r (dK K) σ : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 h4
          _ = (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by ring
      linarith [hdhT, h3]
    have hgf : ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤
        2 * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
      have h14 := est14 H J hJ μ (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) hTst16 t0 t ht16 (s : ℂ)
      have h15 := est15 H J μ (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) hTst16 t0 t ht16 s hg
      rw [hsnorm] at h14
      have hdR : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
      have h0 := est16_half_arith (A := lnp φ p) (h := (acH K b v : ℝ)) (d := (dK K : ℝ))
        (ss := ((|s| : ℤ) : ℝ)) (S := (pS r (dK K) (acH K b v) : ℝ)) (D := pD r (dK K) σ)
        (Tst := pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ))
        (Hp := Height.logHeight p) (kumJ := kumJ K b v σ J) (J := J) (r := r)
        hr hdR hSpos hDpos.le hss0 hTs16 H.hp12 hs16 hkum22 hSD001
      have hmargin : Real.exp (lnp φ p + (acH K b v : ℝ) *
            (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
            (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) /
                (pS r (dK K) (acH K b v) : ℝ) - 9 * 2 ^ r) *
              (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) * 2 ≤
          Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
              ((dK K : ℝ) * (acH K b v : ℝ) *
                (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
                0.204 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) +
              1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * pD r (dK K) σ + kumJ K b v σ J)) := by
        exact h0
      have hsub : 2 * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ) - acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤
          ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
        have e1 : 2 * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ) - acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤
            2 * Real.exp (lnp φ p + (acH K b v : ℝ) *
              (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
              (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) /
                  (pS r (dK K) (acH K b v) : ℝ) - 9 * 2 ^ r) *
                (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) := by
          linarith [h14]
        have e2 : Real.exp (lnp φ p + (acH K b v : ℝ) *
              (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
              (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) /
                  (pS r (dK K) (acH K b v) : ℝ) - 9 * 2 ^ r) *
                (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) * 2 ≤
            Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
                ((dK K : ℝ) * (acH K b v : ℝ) *
                  (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
                  0.204 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) +
                1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * pD r (dK K) σ + kumJ K b v σ J)) := hmargin
        have e3 : Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
                ((dK K : ℝ) * (acH K b v : ℝ) *
                  (pxi r ^ (j + 1) * pxi r ^ (r * J) * (pT r (dK K) σ : ℝ)) +
                  0.204 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ) +
                1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * pD r (dK K) σ + kumJ K b v σ J)) ≤
            ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := h15
        linarith [e1, e2, e3]
      have h3 : ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤
          ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ) - acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ +
            ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
        calc ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
            = ‖(acg φ α b k L ι v σ p J μ t0 t (s : ℂ) - acf φ α b k L ι v σ p J μ t0 t (s : ℂ)) +
                acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by ring_nf
          _ ≤ ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ) - acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ +
                ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := norm_add_le _ _
          _ = ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ) - acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ +
                ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by rw [norm_sub_rev]
      linarith [hsub, h3]
    have hcore := extrap_core (fun z : ℂ => acf φ α b k L ι v σ p J μ t0 t z) hdiff
        (7.2 * (Sp : ℝ)) (1 / 3) 1 (7.2 * (Sp : ℝ) - ‖(s : ℂ)‖) (by norm_num) (by norm_num)
        (Finset.Icc (-(Sp : ℤ)) (Sp : ℤ)) hZ Tp (s : ℂ) hδ hsR' (by norm_num) hsZ U V W Y
        hU hV hW hY h1 h2
    have hfspos : 0 < ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
      have hgpos : 0 < ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := norm_pos_iff.mpr hg
      linarith [hgf, hgpos]
    rw [hcore] at hfspos
    simp at hfspos
end Work.BW

end

/- SOURCE: Submission.Work.BW.descent_base -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `descent_base`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-- Start of the descent (BW p. 58: "the hypothesis for J = 0 corresponds to j = 1 in the proposition of §19 with Q^{(0)} = Q"): (9) for all integers `|s| ≤ S` (`Qval_eq_fAt`, `Qdesc_zero`, `ACHyp.hp9`), then `extrap_int_step` with `J = 0`, `j = 0`; and `P = Q^{(0)}(·;0) ≠ 0` (`Qpoly_ne_zero`). Reuses H3's `Qpoly_vanishing_of_hp9` pattern. -/
theorem descent_base {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) :
    QJ φ b k L ι v σ p 0 0 0 0 ≠ 0 ∧
      VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p 0 0) (ballZ (2 * SJ K r b v 0)) 1 (pxi r * TJ K σ 0) := by
  have hr : 2 ≤ r := H.hr
  -- `BH` supplies the determinations `exp (lamP …) = φ (α' ·)`
  have hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j) := fun j => (H.hBH.2.2.1 j).2
  constructor
  · -- `Q^{(0)}(·;0) = Qpoly(·;0) ≠ 0` for `p ≠ 0` (BW §12; `Qpoly_ne_zero`)
    have h1 : QJ φ b k L ι v σ p 0 0 0 0
        = Qpoly φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p 0 0 :=
      Qdesc_zero φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p 0 0
    rw [h1]
    exact Qpoly_ne_zero φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p H.hp0
  · -- (9) at level `J = 0`: range `S^{(0)} = S`, orders `T^{(0)} = T`
    have hbase : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p 0 0)
        (ballZ (2 ^ (0:ℕ) * SJ K r b v 0)) 1 (pxi r ^ (0:ℕ) * TJ K σ 0) := by
      intro s hs t0 t ht
      simp only [ballZ, Set.mem_setOf_eq] at hs
      rw [show (((s : ℤ) : ℂ) / (((1 : ℕ)) : ℂ)) = ((s : ℤ) : ℂ) by simp]
      have hQJ : QJ φ b k L ι v σ p 0 0 t0 t
          = Qpoly φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p t0 t :=
        Qdesc_zero φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p t0 t
      rw [hQJ, ← Qval_eq_fAt φ α b k v L α' ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p hexp t0 t s]
      refine H.hp9 s ?_ t0 t ?_
      · have hSJ : 2 ^ (0:ℕ) * SJ K r b v 0 = (pS r (dK K) (acH K b v) : ℝ) := by
          simp [SJ, acS]
        have hs' : ((|s| : ℤ) : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := by
          rwa [hSJ] at hs
        exact_mod_cast hs'
      · have hTJ : pxi r ^ (0:ℕ) * TJ K σ 0 = (pT r (dK K) σ : ℝ) := by
          simp [TJ, acT]
        have h2 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
          rwa [hTJ] at ht
        exact_mod_cast h2
    -- `hnd` at level `0`: `D_j ≥ 1` for every `j` (so in particular for one `j`)
    have hj0 : (0 : ℕ) < r := by omega
    have hnd : ∃ j : Fin r, (2 : ℝ) ^ (0:ℕ) ≤ (pDj r (dK K) σ j : ℝ) := by
      refine ⟨⟨0, hj0⟩, ?_⟩
      have h1 : 1 ≤ pDj r (dK K) σ ⟨0, hj0⟩ := one_le_pDj H ⟨0, hj0⟩
      rw [show (2 : ℝ) ^ (0:ℕ) = 1 by norm_num]
      exact_mod_cast h1
    -- BW §19, `j = 0`: the range doubles and the orders shrink by `ξ`
    have hstep := extrap_int_step H 0 (Nat.zero_le _) hnd 0 0 (by omega) hbase
    simpa using hstep

end Work.BW

end

/- SOURCE: Submission.Work.BW.parity_decomposition -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-! Machinery for the parity (Kummer descent) decomposition of `ℂ[Y₀,…,Y_r]` with respect
to the substitution `σ : Y_{j+1} ↦ Y_{j+1}²` (fixing `Y₀`). -/
namespace ParityDecomp

variable {r : ℕ}

/-- Weight of coordinate `i` under the substitution: `1` for `Y₀`, `2` for `Y_{j+1}`. -/
def pw (i : Fin (r + 1)) : ℕ := if i = 0 then 1 else 2

/-- Exponent vector of `σ(X^v)`: coordinates are scaled by `pw`. -/
noncomputable def dbl (v : Fin (r + 1) →₀ ℕ) : Fin (r + 1) →₀ ℕ :=
  v.sum (fun i k => Finsupp.single i (k * pw i))

lemma dbl_apply (v : Fin (r + 1) →₀ ℕ) (i : Fin (r + 1)) : dbl v i = pw i * v i := by
  unfold dbl
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single i]
  · rw [Finsupp.single_eq_same]; ring
  · intro b _ hne; rw [Finsupp.single_apply, if_neg hne]
  · intro h0; simp

lemma pw_succ (j : Fin r) : pw (j.succ : Fin (r + 1)) = 2 := by simp [pw]

/-- Halved exponent vector (coordinates `≠ 0` divided by `2`). -/
noncomputable def hw (u : Fin (r + 1) →₀ ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.cons (u 0) (Finsupp.equivFunOnFinite.symm (fun j : Fin r => u j.succ / 2))

lemma hw_zero (u : Fin (r + 1) →₀ ℕ) : hw u 0 = u 0 := by simp [hw, Finsupp.cons_zero]

lemma hw_succ (u : Fin (r + 1) →₀ ℕ) (j : Fin r) : hw u j.succ = u j.succ / 2 := by
  simp [hw, Finsupp.cons_succ]

/-- Parity-residue exponent vector: coordinate `j.succ` is `u j.succ % 2`, coordinate `0` is `0`. -/
noncomputable def epsv (u : Fin (r + 1) →₀ ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.cons 0 (Finsupp.equivFunOnFinite.symm (fun j : Fin r => u j.succ % 2))

lemma epsv_zero (u : Fin (r + 1) →₀ ℕ) : epsv u 0 = 0 := by simp [epsv, Finsupp.cons_zero]

lemma epsv_succ (u : Fin (r + 1) →₀ ℕ) (j : Fin r) : epsv u j.succ = u j.succ % 2 := by
  simp [epsv, Finsupp.cons_succ]

/-- The parity type of an exponent vector. -/
def epsOf (u : Fin (r + 1) →₀ ℕ) : Fin r → Fin 2 :=
  fun j => ⟨u j.succ % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Exponent vector of the monomial `∏_j Y_{j+1}^{ε_j}`. -/
noncomputable def epsExp (ε : Fin r → Fin 2) : Fin (r + 1) →₀ ℕ :=
  Finsupp.cons 0 (Finsupp.equivFunOnFinite.symm (fun j : Fin r => (ε j : ℕ)))

/-- `eps + 2·(half)` recovers the exponent vector. -/
lemma sum_id (u : Fin (r + 1) →₀ ℕ) : epsv u + dbl (hw u) = u := by
  ext i
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · rw [Finsupp.add_apply, dbl_apply, hw_zero, epsv_zero, pw]; simp
  · rw [Finsupp.add_apply, dbl_apply, hw_succ, epsv_succ, pw_succ]
    exact Nat.mod_add_div (u j.succ) 2

lemma epsExp_epsOf (u : Fin (r + 1) →₀ ℕ) : epsExp (epsOf u) = epsv u := by
  simp [epsExp, epsv, epsOf]

/-- The substitution `σ : Y₀ ↦ Y₀`, `Y_{j+1} ↦ Y_{j+1}²` as a `ℂ`-algebra endomorphism. -/
noncomputable def psigma : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (r + 1)) ℂ :=
  MvPolynomial.aeval (fun i : Fin (r + 1) =>
    if i = 0 then MvPolynomial.X 0 else (MvPolynomial.X i) ^ 2)

lemma X_pw (i : Fin (r + 1)) :
    (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ)
      else (MvPolynomial.X i) ^ 2) = (MvPolynomial.X i) ^ pw i := by
  unfold pw; split_ifs with h
  · subst h; simp
  · simp

/-- `σ` acts on monomials by scaling the exponent vector. -/
lemma psigma_monomial (v : Fin (r + 1) →₀ ℕ) (a : ℂ) :
    psigma (MvPolynomial.monomial v a) = MvPolynomial.monomial (dbl v) a := by
  conv_lhs => rw [psigma, MvPolynomial.aeval_monomial]
  conv_rhs => rw [dbl, MvPolynomial.monomial_finsupp_sum_index]
  rw [MvPolynomial.algebraMap_eq]
  congr 1
  apply Finsupp.prod_congr
  intro i _
  rw [X_pw i, ← pow_mul, mul_comm (v i)]
  rw [MvPolynomial.X_pow_eq_monomial]

/-- The monomial `∏_j Y_{j+1}^{ε_j}` attached to a parity vector `ε`. -/
noncomputable def Me (ε : Fin r → Fin 2) : MvPolynomial (Fin (r + 1)) ℂ :=
  ∏ j : Fin r, (MvPolynomial.X j.succ) ^ ((ε j : ℕ))

lemma cons_zero_eq_sum (y : Fin r →₀ ℕ) :
    Finsupp.cons (0 : ℕ) y = ∑ j : Fin r, Finsupp.single j.succ (y j) := by
  ext i
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · simp [Finsupp.cons_zero]
  · rw [Finsupp.cons_succ, Finset.sum_apply', Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same]
    · intro b _ hb; rw [Finsupp.single_apply, if_neg]
      intro h; exact hb (Fin.succ_injective _ h)
    · intro h; simp at h

lemma Me_eq (ε : Fin r → Fin 2) : Me ε = MvPolynomial.monomial (epsExp ε) 1 := by
  have h : epsExp ε = ∑ j : Fin r, Finsupp.single j.succ ((ε j : ℕ)) := cons_zero_eq_sum _
  rw [h, MvPolynomial.monomial_sum_one, Me]
  apply Finset.prod_congr rfl
  intro j _; rw [MvPolynomial.X_pow_eq_monomial]

/-- The candidate parity components of `P`: for each `ε`, the `ε`-component of `P` with
the `Y_{j+1}`-exponents halved. -/
noncomputable def Rfun (P : MvPolynomial (Fin (r + 1)) ℂ) :
    (Fin r → Fin 2) → MvPolynomial (Fin (r + 1)) ℂ :=
  fun ε => ∑ s ∈ P.support,
    if epsOf s = ε then MvPolynomial.monomial (hw s) (P.coeff s) else 0

lemma term (P : MvPolynomial (Fin (r + 1)) ℂ) (ε : Fin r → Fin 2) (s : Fin (r + 1) →₀ ℕ) :
    Me ε * psigma (if epsOf s = ε then MvPolynomial.monomial (hw s) (P.coeff s) else 0)
      = if epsOf s = ε then MvPolynomial.monomial s (P.coeff s) else 0 := by
  by_cases h : epsOf s = ε
  · rw [if_pos h, if_pos h, ← h, psigma_monomial, Me_eq, epsExp_epsOf, monomial_mul,
        sum_id, one_mul]
  · rw [if_neg h, if_neg h, map_zero, mul_zero]

/-- The parity decomposition identity. -/
lemma key (P : MvPolynomial (Fin (r + 1)) ℂ) :
    (∑ ε : Fin r → Fin 2, Me ε * psigma (Rfun P ε)) = P := by
  have h1 : ∀ ε : Fin r → Fin 2,
      Me ε * psigma (Rfun P ε)
        = ∑ s ∈ P.support, (if epsOf s = ε then MvPolynomial.monomial s (P.coeff s) else 0) := by
    intro ε
    rw [show Rfun P ε = ∑ s ∈ P.support,
        (if epsOf s = ε then MvPolynomial.monomial (hw s) (P.coeff s) else 0) from rfl]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => term P ε s)
  calc (∑ ε : Fin r → Fin 2, Me ε * psigma (Rfun P ε))
      = ∑ ε : Fin r → Fin 2, ∑ s ∈ P.support,
          (if epsOf s = ε then MvPolynomial.monomial s (P.coeff s) else 0) :=
        Finset.sum_congr rfl (fun ε _ => h1 ε)
    _ = ∑ s ∈ P.support, ∑ ε : Fin r → Fin 2,
          (if epsOf s = ε then MvPolynomial.monomial s (P.coeff s) else 0) := Finset.sum_comm
    _ = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_ite_eq]; simp
    _ = P := (MvPolynomial.as_sum P).symm

/-- The halved `Y_{j+1}`-degree bound. -/
lemma deg_le (P : MvPolynomial (Fin (r + 1)) ℂ) (ε : Fin r → Fin 2) (j : Fin r) :
    2 * (Rfun P ε).degreeOf j.succ ≤ P.degreeOf j.succ := by
  have hM : (Rfun P ε).degreeOf j.succ ≤ P.degreeOf j.succ / 2 := by
    rw [show Rfun P ε = ∑ s ∈ P.support,
        (if epsOf s = ε then MvPolynomial.monomial (hw s) (P.coeff s) else 0) from rfl]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro s hs
    by_cases h : epsOf s = ε
    · rw [if_pos h]
      by_cases hc : P.coeff s = 0
      · rw [MvPolynomial.monomial_eq_zero.mpr hc, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
      · rw [MvPolynomial.degreeOf_monomial_eq _ _ hc, hw_succ]
        exact Nat.div_le_div_right (MvPolynomial.le_degreeOf_of_mem_support _ hs)
    · rw [if_neg h]; exact Nat.zero_le _
  calc 2 * (Rfun P ε).degreeOf j.succ ≤ 2 * (P.degreeOf j.succ / 2) := Nat.mul_le_mul_left 2 hM
    _ ≤ P.degreeOf j.succ := by rw [mul_comm]; exact Nat.div_mul_le_self _ 2

end ParityDecomp

open ParityDecomp in
/-- **Parity decomposition (BW §20, first step of the Kummer descent).** Every
`P ∈ ℂ[Y₀,…,Y_r]` decomposes as
`P = ∑_{ε : Fin r → Fin 2} (∏_j Y_{j+1}^{ε_j}) · σ(R_ε)`, where `σ` is the substitution
`Y_{j+1} ↦ Y_{j+1}²` (fixing `Y₀`), such that the substituted `Y_{j+1}`-degree is at least
halved: `2 · deg_{Y_{j+1}} R_ε ≤ deg_{Y_{j+1}} P`; and the components are independent:
`P = 0 ↔ ∀ ε, R_ε = 0`. (This is what the substitution `Y_{j+1}² ↦ Y_{j+1}` of the descent
consumes: the descended polynomial `R_ε` has halved `Y_{j+1}`-degrees.) -/
theorem parity_decomposition {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℂ) :
    ∃ R : (Fin r → Fin 2) → MvPolynomial (Fin (r + 1)) ℂ,
      P = ∑ ε : Fin r → Fin 2, (∏ j : Fin r, (MvPolynomial.X j.succ) ^ ((ε j : ℕ))) *
            (MvPolynomial.aeval (fun i : Fin (r + 1) =>
              if i = 0 then MvPolynomial.X 0 else (MvPolynomial.X i) ^ 2) (R ε)) ∧
      (∀ (ε : Fin r → Fin 2) (j : Fin r), 2 * (R ε).degreeOf j.succ ≤ P.degreeOf j.succ) ∧
      (P = 0 ↔ ∀ ε, R ε = 0) := by
  refine ⟨Rfun P, ?_, ?_, ?_⟩
  · simpa only [Me, psigma] using (key P).symm
  · intro ε j; exact deg_le P ε j
  · constructor
    · intro h ε
      rw [Rfun, h]; simp
    · intro h
      rw [← key P]; simp [h]

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qdesc_parity_ne_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qdesc_parity_ne_zero`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/


namespace Work.BW

open MvPolynomial

/-! ## The parity step of the Kummer descent (BW §20)

We prove the structural identity behind the descent: at level `J`, `Q^{(J)}_μ(·;0)` is the sum,
over the `2^r` parities `ε`, of the level-`(J+1)` components `Q^{(J+1)}_{μ + 2^J ε}(·;0)`
precomposed with the substitution `ρ : Y₀ ↦ 2Y₀`, `Y_{j+1} ↦ Y_{j+1}²` coming from the affinities
`X₀ = ½Y₀`, `X_j = Y_j²` of (28); and `Y^ε` multiplies back the extracted parity. Consequently, if
all the level-`(J+1)` components of a fixed residue were zero, `Q^{(J)}_μ` would be zero, so a
nonzero `Q^{(J)}_μ` has a nonzero level-`(J+1)` component. -/

variable {r : ℕ}

/-- The substitution `ρ` of the Kummer descent: `Y₀ ↦ 2Y₀`, `Y_{j+1} ↦ Y_{j+1}²`
(the inverse direction of the substitution `X₀ = ½Y₀`, `X_j = Y_j²` of BW (28)). -/
noncomputable def rho : MvPolynomial (Fin (r+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (r+1)) ℂ :=
  MvPolynomial.aeval (fun i : Fin (r+1) =>
    if i = 0 then MvPolynomial.C (2 : ℂ) * MvPolynomial.X 0 else (MvPolynomial.X i)^2)

lemma rho_C (c : ℂ) : rho (r := r) (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [rho]

lemma rho_X0 : rho (r := r) (MvPolynomial.X (0 : Fin (r+1))) =
    MvPolynomial.C (2 : ℂ) * MvPolynomial.X 0 := by
  simp [rho]

lemma rho_Xsucc (j : Fin r) :
    rho (r := r) (MvPolynomial.X (j.succ : Fin (r+1))) =
      (MvPolynomial.X (j.succ : Fin (r+1)))^2 := by
  simp [rho]

/-- `ρ` commutes with `ℚ`-polynomials in `Y₀`. -/
lemma rho_aeval (x : MvPolynomial (Fin (r+1)) ℂ) (q : Polynomial ℚ) :
    rho (r := r) (Polynomial.aeval x q) = Polynomial.aeval (rho (r := r) x) q := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow]
  congr 1
  rw [IsScalarTower.algebraMap_eq ℚ ℂ (MvPolynomial (Fin (r+1)) ℂ), MvPolynomial.algebraMap_eq,
      RingHom.comp_apply]
  exact rho_C _

/-- The level-`(J+1)` argument `2^{-(J+1)}Y₀` is carried to the level-`J` one `2^{-J}Y₀`. -/
lemma rho_lin1 (J : ℕ) :
    rho (r := r) (MvPolynomial.C ((2 : ℂ)^(J+1))⁻¹ * MvPolynomial.X 0)
      = MvPolynomial.C ((2 : ℂ)^J)⁻¹ * MvPolynomial.X 0 := by
  have h2 : ((2 : ℂ)^(J+1))⁻¹ * 2 = ((2 : ℂ)^J)⁻¹ := by
    rw [← inv_pow, pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), mul_one, inv_pow]
  rw [map_mul, rho_C, rho_X0, ← mul_assoc, ← MvPolynomial.C_mul, h2]

lemma rho_lin (J a : ℕ) :
    rho (r := r) (MvPolynomial.C ((2 : ℂ)^(J+1))⁻¹ * MvPolynomial.X 0 + MvPolynomial.C ((a:ℕ):ℂ))
      = MvPolynomial.C ((2 : ℂ)^J)⁻¹ * MvPolynomial.X 0 + MvPolynomial.C ((a:ℕ):ℂ) := by
  rw [map_add, rho_lin1, rho_C]

/-- The `Y_{j+1}`-exponents of a level-`(J+1)` monomial are doubled by `ρ`. -/
lemma rho_prod (J : ℕ) (lam : Fin r → ℕ) :
    rho (r := r) (∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^(J+1)))
      = ∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (2 * (lam j / 2^(J+1))) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, rho_Xsucc, pow_mul]

/-- Splitting a residue modulo `2^(J+1)` into its value modulo `2^J` and its `J`-th binary digit. -/
lemma pow2_step_mod {J mu e a : ℕ} (hmu : mu < 2 ^ J) (he : e < 2) :
    (a % 2 ^ (J + 1) = mu + 2 ^ J * e) ↔ (a % 2 ^ J = mu ∧ e = (a / 2 ^ J) % 2) := by
  have h2J : 0 < 2 ^ J := pow_pos (by norm_num) J
  constructor
  · intro h
    have h' : a % 2 ^ J + 2 ^ J * (a / 2 ^ J % 2) = mu + 2 ^ J * e := by
      rw [← Nat.mod_pow_succ]; exact h
    have h1 : a % 2 ^ J = mu := by
      have := congrArg (fun x => x % 2 ^ J) h'
      rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ h2J), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hmu] at this
    have h3 : e = (mu + 2 ^ J * e) / 2 ^ J := by
      rw [Nat.add_mul_div_left _ _ h2J, Nat.div_eq_of_lt hmu, Nat.zero_add]
    have h4 : a / 2 ^ J % 2 = (mu + 2 ^ J * e) / 2 ^ J := by
      have := congrArg (fun x => x / 2 ^ J) h'
      rwa [Nat.add_mul_div_left _ _ h2J, Nat.div_eq_of_lt (Nat.mod_lt _ h2J), Nat.zero_add] at this
    exact ⟨h1, by rw [h3, ← h4]⟩
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_pow_succ, h1, h2]

/-- The halving of an exponent: `ε + 2·⌊λ/2^{J+1}⌋ = ⌊λ/2^J⌋` for `ε` the low digit. -/
lemma mod_two_add_two_mul_div (J a : ℕ) :
    (a / 2 ^ J) % 2 + 2 * (a / 2 ^ (J + 1)) = a / 2 ^ J := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mod_add_div _ _

/-- The parity step, term by term: for a fixed exponent vector `lam`, the level-`J` term with
residue `μ < 2^J` is the sum over the parities `ε` of the level-`(J+1)` term with residue
`μ + 2^J ε`, substituted by `ρ` and multiplied by `Y^ε`. -/
lemma parity_step_aux (J : ℕ) (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2^J) (lam : Fin r → ℕ)
    (Cs Cs' : MvPolynomial (Fin (r+1)) ℂ) (hCs : rho (r := r) Cs' = Cs) :
    (if (∀ j, lam j % 2^J = μ j) then
        Cs * ∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^J) else 0)
      = ∑ ε : Fin r → Fin 2,
          (∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ ((ε j : ℕ))) *
            rho (r := r) (if (∀ j, lam j % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) then
                   Cs' * ∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^(J+1))
                 else 0) := by
  classical
  set e0 : Fin r → Fin 2 := fun j => ⟨lam j / 2^J % 2, Nat.mod_lt _ (by norm_num)⟩ with he0
  by_cases hlam : ∀ j, lam j % 2^J = μ j
  · rw [if_pos hlam]
    have heq : ∀ ε : Fin r → Fin 2,
        ((∀ j, lam j % 2^(J+1) = μ j + 2^J * (ε j : ℕ)) ↔ ε = e0) := by
      intro ε
      constructor
      · intro h
        funext j
        have := (pow2_step_mod (hμ j) (ε j).isLt).mp (h j)
        exact Fin.ext this.2
      · intro h j
        rw [h]
        exact ((pow2_step_mod (hμ j) (e0 j).isLt).mpr ⟨hlam j, rfl⟩)
    have hexp : ∀ (ε : Fin r → Fin 2), ε = e0 → ∀ j,
        (ε j : ℕ) + 2 * (lam j / 2^(J+1)) = lam j / 2^J := by
      intro ε hε j
      have h1 : (ε j : ℕ) = lam j / 2^J % 2 := by rw [hε]
      rw [h1]
      exact mod_two_add_two_mul_div J (lam j)
    have hpt : ∀ ε : Fin r → Fin 2,
        (∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ ((ε j : ℕ))) *
          rho (r := r) (if (∀ j, lam j % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) then
                 Cs' * ∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^(J+1))
               else 0)
        = if ε = e0 then
            Cs * ∏ j : Fin r, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^J) else 0 := by
      intro ε
      by_cases hc : (∀ j, lam j % 2^(J+1) = μ j + 2^J * ((ε j : ℕ)))
      · have hε : ε = e0 := (heq ε).mp hc
        rw [if_pos hc, if_pos hε, map_mul, hCs, rho_prod]
        calc (∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (ε j : ℕ)) *
              (Cs * ∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (2 * (lam j / 2^(J+1))))
            = Cs * ((∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (ε j : ℕ)) *
                ∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (2 * (lam j / 2^(J+1)))) := by ring
          _ = Cs * ∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (ε j : ℕ) *
                MvPolynomial.X (j.succ : Fin (r+1)) ^ (2 * (lam j / 2^(J+1))) := by
                rw [Finset.prod_mul_distrib]
          _ = Cs * ∏ j, MvPolynomial.X (j.succ : Fin (r+1)) ^ (lam j / 2^J) := by
                congr 1
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [← pow_add, hexp ε hε j]
      · rw [if_neg hc, map_zero, mul_zero]
        have : ε ≠ e0 := fun h => hc ((heq ε).mpr h)
        rw [if_neg this]
    rw [Finset.sum_congr rfl (fun ε _ => hpt ε), Finset.sum_ite_eq']
    simp
  · rw [if_neg hlam]
    refine Eq.symm (Finset.sum_eq_zero (fun ε _ => ?_))
    have hc : ¬ (∀ j, lam j % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) :=
      fun h => hlam (fun j => ((pow2_step_mod (hμ j) (ε j).isLt).mp (h j)).1)
    rw [if_neg hc, map_zero, mul_zero]

/-- **The parity step of the descent at the level of `Qdesc`.** The level-`J` polynomial with
residue `μ` is the sum over the `2^r` parities `ε` of the level-`(J+1)` components with residue
`μ + 2^J ε`, substituted by `ρ` and re-multiplied by the extracted monomial `Y^ε`. -/
theorem Qdesc_step_identity {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2 ^ J) :
    Qdesc φ b k L ι h D0 Dj p J μ 0 0 =
      ∑ ε : Fin r → Fin 2,
        (∏ j : Fin r, (MvPolynomial.X j.succ) ^ ((ε j : ℕ))) *
          rho (r := r) (Qdesc φ b k L ι h D0 Dj p (J + 1)
            (fun j => μ j + 2 ^ J * ((ε j : ℕ))) 0 0) := by
  classical
  set Csf : AuxIdx r h D0 Dj → MvPolynomial (Fin (r+1)) ℂ := fun lm =>
    MvPolynomial.C (φ (p lm) *
        (∏ m : Fin (r - 1), Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (0:ℕ)) *
        (ulcm h : ℂ) ^ (0:ℕ))
      * Polynomial.aeval (MvPolynomial.C (((2:ℂ)^J)⁻¹) * MvPolynomial.X 0 +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv 0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hCsf
  set Csf' : AuxIdx r h D0 Dj → MvPolynomial (Fin (r+1)) ℂ := fun lm =>
    MvPolynomial.C (φ (p lm) *
        (∏ m : Fin (r - 1), Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (0:ℕ)) *
        (ulcm h : ℂ) ^ (0:ℕ))
      * Polynomial.aeval (MvPolynomial.C (((2:ℂ)^(J+1))⁻¹) * MvPolynomial.X 0 +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv 0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hCsf'
  have hCs : ∀ lm : AuxIdx r h D0 Dj, rho (r := r) (Csf' lm) = Csf lm := by
    intro lm
    rw [hCsf, hCsf', map_mul, rho_C, rho_aeval, rho_lin]
  have step : ∀ lm : AuxIdx r h D0 Dj,
      (if (∀ j, (lm.2.2 j : ℕ) % 2^J = μ j) then
          Csf lm * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2^J) else 0)
      = ∑ ε : Fin r → Fin 2,
          (∏ j : Fin r, MvPolynomial.X j.succ ^ ((ε j : ℕ))) *
            rho (r := r) (if (∀ j, (lm.2.2 j : ℕ) % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) then
                   Csf' lm * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2^(J+1))
                 else 0) :=
    fun lm => parity_step_aux J μ hμ (fun j => (lm.2.2 j : ℕ)) (Csf lm) (Csf' lm) (hCs lm)
  have hL : Qdesc φ b k L ι h D0 Dj p J μ 0 0
      = ∑ lm : AuxIdx r h D0 Dj,
          (if (∀ j, (lm.2.2 j : ℕ) % 2^J = μ j) then
            Csf lm * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2^J) else 0) := rfl
  have hR : ∀ ε : Fin r → Fin 2,
      (∏ j : Fin r, MvPolynomial.X j.succ ^ ((ε j : ℕ))) *
        rho (r := r) (Qdesc φ b k L ι h D0 Dj p (J + 1)
          (fun j => μ j + 2 ^ J * ((ε j : ℕ))) 0 0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (∏ j : Fin r, MvPolynomial.X j.succ ^ ((ε j : ℕ))) *
            rho (r := r) (if (∀ j, (lm.2.2 j : ℕ) % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) then
                   Csf' lm * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2^(J+1))
                 else 0) := by
    intro ε
    rw [show Qdesc φ b k L ι h D0 Dj p (J + 1) (fun j => μ j + 2 ^ J * ((ε j : ℕ))) 0 0
        = ∑ lm : AuxIdx r h D0 Dj,
            (if (∀ j, (lm.2.2 j : ℕ) % 2^(J+1) = μ j + 2^J * ((ε j : ℕ))) then
              Csf' lm * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2^(J+1))
            else 0) from rfl]
    rw [map_sum, Finset.mul_sum]
  refine Eq.trans hL ?_
  refine Eq.trans (Finset.sum_congr rfl (fun lm _ => step lm)) ?_
  refine Eq.trans Finset.sum_comm ?_
  exact Finset.sum_congr rfl (fun ε _ => (hR ε).symm)

/-- BW §20 p. 56: since `P = Q^{(J)}(·;0) ≠ 0`, some parity component `Q_ε` is nonzero (uniqueness of (28)). Reuses: `parity_decomposition`. -/
theorem Qdesc_parity_ne_zero {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2 ^ J)
    (hne : Qdesc φ b k L ι h D0 Dj p J μ 0 0 ≠ 0) :
    ∃ ε : Fin r → Fin 2,
      Qdesc φ b k L ι h D0 Dj p (J + 1) (fun j => μ j + 2 ^ J * (ε j : ℕ)) 0 0 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact hne (by
    rw [Qdesc_step_identity φ b k L ι h D0 Dj p J μ hμ]
    exact Finset.sum_eq_zero (fun ε _ => by rw [hcon ε, map_zero, mul_zero]))

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qdesc_half_split -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qdesc_half_split`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

open Complex MvPolynomial

set_option maxHeartbeats 1600000

/-! ### Helper lemmas for the half-step split

The `Y₀`-substitution `Q ↦ Q(2^{-J}Y₀ + d)` and the `Y_{j+1}`-monomials are evaluated on the
curve `ptC ℓ w = (w, e^{wℓ₁}, …)`; the resulting terms are collected by the residue of `λ_j`
modulo `2^J`. -/

/-- Evaluation of the `Y₀`-substitution on the curve. -/
lemma qhs_eval_aeval_ptC {r : ℕ} (ℓ : Fin r → ℂ) (w a d : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ w)
      (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C d) q)
      = Polynomial.aeval (a * w + d) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n b =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow,
        IsScalarTower.algebraMap_eq ℚ ℂ (MvPolynomial (Fin (r + 1)) ℂ), RingHom.comp_apply,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_add, MvPolynomial.eval_C,
        MvPolynomial.eval_X, ptC, Fin.cons_zero]

/-- Evaluation of the `Y_{j+1}`-monomial `∏_j Y_{j+1}^{e_j}` on the curve. -/
lemma qhs_eval_prod_X_succ_ptC {r : ℕ} (ℓ : Fin r → ℂ) (w : ℂ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ w) (∏ j : Fin r, MvPolynomial.X j.succ ^ (lam j))
      = ∏ j : Fin r, (Complex.exp (w * ℓ j)) ^ (lam j) := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

/-- One summand of `Qdesc`, evaluated on the curve. -/
lemma qhs_eval_term {r : ℕ} (ℓ : Fin r → ℂ) (w : ℂ) (c d : ℂ) (e : Fin r → ℕ) (J : ℕ)
    (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ w)
      (MvPolynomial.C c *
        Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C d) q *
        ∏ j : Fin r, MvPolynomial.X j.succ ^ (e j / 2 ^ J))
      = c * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * w + d) q *
        ∏ j : Fin r, (Complex.exp (w * ℓ j)) ^ (e j / 2 ^ J) := by
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    qhs_eval_aeval_ptC, qhs_eval_prod_X_succ_ptC]

/-- **Evaluation of the descended polynomial on the curve, term by term.** Keeping only the
monomials with `λ_j ≡ ν_j (mod 2^J)`. -/
lemma qhs_eval_Qdesc {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ℓ : Fin r → ℂ) (w : ℂ) (J : ℕ)
    (ν : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ w) (Qdesc φ b k L ι h D0 Dj p J ν t0 t)
      = ∑ lm : AuxIdx r h D0 Dj,
          (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = ν j) then
            φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
              (ulcm h : ℂ) ^ t0 *
              Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * w + ((lm.1 : ℕ) : ℂ))
                (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) *
              ∏ j : Fin r, (Complex.exp (w * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
            else 0) := by
  rw [Qdesc, map_sum]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = ν j)
  · rw [if_pos hc, if_pos hc, qhs_eval_term]
  · rw [if_neg hc, if_neg hc, map_zero]

/-! ### Arithmetic of the residue `λ_j ↦ (λ_j mod 2^{J+1}, λ_j / 2^J mod 2)` -/

/-- Splitting `a mod (m·2)` by the parity of `a / m`. -/
lemma qhs_nt_split (m μ a : ℕ) (hμ : μ < m) (h : a % m = μ) :
    a % (m * 2) = μ + m * ((a / m) % 2) := by
  have hlam : m * (a / m) + μ = a := by
    have := Nat.div_add_mod a m
    rwa [h] at this
  set q := a / m with hq
  set s := q % 2 with hs
  have hqeq : q = 2 * (q / 2) + s := by rw [hs]; exact (Nat.div_add_mod q 2).symm
  have hlt : m * s + μ < m * 2 := by
    have hs2 : s < 2 := by rw [hs]; exact Nat.mod_lt _ (by norm_num)
    have : m * s ≤ m * 1 := Nat.mul_le_mul_left m (by omega)
    omega
  have h2' : m * (2 * (q / 2) + s) + μ = (m * 2) * (q / 2) + (m * s + μ) := by ring
  have h1 : (m * 2) * (q / 2) + (m * s + μ) = m * q + μ := by
    rw [← h2', ← hqeq]
  rw [← hlam, ← h1, Nat.add_comm (m * 2 * (q / 2)), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt, Nat.add_comm]

/-- The `2^{J+1}`-residue determines the next parity bit. -/
lemma qhs_mod_split_pow (J μ a : ℕ) (hμ : μ < 2 ^ J) (h : a % 2 ^ J = μ) :
    a % 2 ^ (J + 1) = μ + 2 ^ J * ((a / 2 ^ J) % 2) := by
  have := qhs_nt_split (2 ^ J) μ a hμ h
  rwa [← pow_succ] at this

/-- A `2^{J+1}`-residue `μ + 2^J·e` reduces to the `2^J`-residue `μ`. -/
lemma qhs_mod_reduce_pow (J μ a e : ℕ) (hμ : μ < 2 ^ J) (h : a % 2 ^ (J + 1) = μ + 2 ^ J * e) :
    a % 2 ^ J = μ := by
  have h1 : a % (2 ^ J * 2) % 2 ^ J = a % 2 ^ J := Nat.mod_mod_of_dvd a (dvd_mul_right (2 ^ J) 2)
  rw [pow_succ] at h
  rw [← h1, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hμ]

/-! ### The exponential factor -/

/-- Splitting the exponent `a / 2^J = 2·(a / 2^{J+1}) + (a / 2^J mod 2)`. -/
lemma qhs_exp_pow_div_split (J : ℕ) (z l : ℂ) (a : ℕ) :
    (Complex.exp (z / 2 * l)) ^ (a / 2 ^ J)
      = Complex.exp (z / 2 * ((((a / 2 ^ J) % 2 : ℕ) : ℂ) * l)) *
        (Complex.exp (z * l)) ^ (a / 2 ^ (J + 1)) := by
  set q := a / 2 ^ J with hq
  set s := q % 2 with hs
  set r := a / 2 ^ (J + 1) with hr
  have hqr : r = q / 2 := by
    rw [hr, hq, Nat.div_div_eq_div_mul, pow_succ]
  have hqe : q = 2 * r + s := by
    rw [hqr, hs]
    exact (Nat.div_add_mod q 2).symm
  calc (Complex.exp (z / 2 * l)) ^ (a / 2 ^ J)
      = Complex.exp (q * (z / 2 * l)) := by
        rw [hq]; exact (Complex.exp_nat_mul (z / 2 * l) (a / 2 ^ J)).symm
    _ = Complex.exp (r * (z * l) + s * (z / 2 * l)) := by
        rw [hqe]; congr 1; push_cast; ring
    _ = Complex.exp (r * (z * l)) * Complex.exp (s * (z / 2 * l)) := Complex.exp_add _ _
    _ = (Complex.exp (z * l)) ^ r * Complex.exp (s * (z / 2 * l)) := by
        rw [Complex.exp_nat_mul]
    _ = (Complex.exp (z * l)) ^ r * Complex.exp (z / 2 * ((s : ℕ) : ℂ) * l) := by
        congr 2; ring
    _ = Complex.exp (z / 2 * (((s : ℕ) : ℂ) * l)) * (Complex.exp (z * l)) ^ r := by
        rw [mul_comm]; congr 2; ring
    _ = Complex.exp (z / 2 * ((((a / 2 ^ J) % 2 : ℕ) : ℂ) * l)) * (Complex.exp (z * l)) ^ (a / 2 ^ (J + 1)) := by
        rw [hr]


/-- BW (28) evaluated on the curve: for `μ_j < 2^J`, `Q^{(J)}_μ(z/2, e^{(z/2)ℓ}) = Σ_ε e^{(z/2)Σ ε_j ℓ_j} · Q^{(J+1)}_{μ+2^Jε}(z, e^{zℓ})`. Pure algebra (split `⌊λ_j/2^J⌋ = ε_j + 2⌊λ_j/2^{J+1}⌋`); reuse the index bookkeeping of H3's `parity_decomposition`. -/
theorem Qdesc_half_split {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2 ^ J) (t0 : ℕ)
    (t : Fin (r - 1) → ℕ) (ℓ : Fin r → ℂ) (z : ℂ) :
    fAt ℓ (Qdesc φ b k L ι h D0 Dj p J μ t0 t) (z / 2)
      = ∑ ε : Fin r → Fin 2, Complex.exp (z / 2 * ∑ j, ((ε j : ℕ) : ℂ) * ℓ j) *
          fAt ℓ (Qdesc φ b k L ι h D0 Dj p (J + 1) (fun j => μ j + 2 ^ J * (ε j : ℕ)) t0 t) z := by
  simp only [fAt, qhs_eval_Qdesc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : (∀ j : Fin r, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc]
    let e0 : Fin r → Fin 2 := fun j => ⟨(lm.2.2 j : ℕ) / 2 ^ J % 2, Nat.mod_lt _ (by norm_num)⟩
    have hcond1 : ∀ j : Fin r, (lm.2.2 j : ℕ) % 2 ^ (J + 1) = μ j + 2 ^ J * (e0 j : ℕ) := fun j =>
      qhs_mod_split_pow J (μ j) ((lm.2.2 j : ℕ)) (hμ j) (hc j)
    have huniq : ∀ ε : Fin r → Fin 2,
        (∀ j : Fin r, (lm.2.2 j : ℕ) % 2 ^ (J + 1) = μ j + 2 ^ J * (ε j : ℕ)) → ε = e0 := by
      intro ε hε
      funext j
      have h' : μ j + 2 ^ J * (ε j : ℕ) = μ j + 2 ^ J * (e0 j : ℕ) := (hε j).symm.trans (hcond1 j)
      exact Fin.ext (Nat.mul_left_cancel (pow_pos (by norm_num) J) (Nat.add_left_cancel h'))
    rw [Finset.sum_eq_single e0]
    · rw [if_pos hcond1]
      have harg : (((2 : ℂ) ^ J)⁻¹) * (z / 2) + ((lm.1 : ℕ) : ℂ) =
          (((2 : ℂ) ^ (J + 1))⁻¹) * z + ((lm.1 : ℕ) : ℂ) := by
        rw [pow_succ, mul_inv]; norm_num; ring
      have hprod : (∏ j : Fin r, (Complex.exp ((z / 2) * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J))
          = Complex.exp (∑ j : Fin r, z / 2 * (((e0 j : ℕ) : ℂ) * ℓ j)) *
            ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ (J + 1)) := by
        have hp1 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
            (Complex.exp ((z / 2) * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
              = Complex.exp (z / 2 * (((e0 j : ℕ) : ℂ) * ℓ j)) *
                (Complex.exp (z * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ (J + 1)) := by
          intro j _
          exact qhs_exp_pow_div_split J z (ℓ j) ((lm.2.2 j : ℕ))
        rw [Finset.prod_congr rfl hp1, Finset.prod_mul_distrib, ← Complex.exp_sum]
      rw [harg, hprod]
      ring
    · intro ε _ hne
      rw [if_neg (fun hh => hne (huniq ε hh)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ e0) hmem
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero (fun ε _ => ?_)).symm
    rw [if_neg (fun hh => hc (fun j => qhs_mod_reduce_pow J (μ j) ((lm.2.2 j : ℕ)) ((ε j : ℕ)) (hμ j) (hh j))),
      mul_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_odd_step -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `kummer_odd_step`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

open Complex

/-- BW (29) (p. 56): the Kummer separation. If `Q^{(J)}_μ(s/2, α'^{s/2}; t) = 0` for `s ∈ ball`, then for every parity vector `ε` and every ODD `s` in the ball, `Q^{(J+1)}_{μ+2^Jε}(s, α'^s; t) = 0`. Proof: `Qdesc_half_split` at `z = s` writes the value as `Σ_ε ∏ρ_j^{ε_j}·φ(a_ε)` with `ρ_j = e^{ℓ_j/2}` (`ρ_j² = φ(α'_j)`) and `a_ε ∈ K` (`Qdesc_val_mem`, `s` odd so `e^{(s/2)ℓ·ε} = ∏ρ^ε · φ(α'^{ε(s−1)/2})`); `kummer_indep` (KummerCond from `BH`) gives `a_ε = 0`. -/
theorem kummer_odd_step {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2 ^ J) (X Tt : ℝ)
    (hvan : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ X) 2 Tt) (ε : Fin r → Fin 2) :
    VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) (fun j => μ j + 2 ^ J * (ε j : ℕ))) (oddBallZ X) 1 Tt := by
  have hBH1 : ∀ j, α' j ≠ 0 ∧ Complex.exp (lamP φ α v L j) = φ (α' j) := H.hBH.2.2.1
  have hα'ne : ∀ j, α' j ≠ 0 := fun j => (hBH1 j).1
  have hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j) := fun j => (hBH1 j).2
  have hK : KummerCond α' := H.hBH.2.2.2.1
  rw [VanSet] at hvan ⊢
  intro s hs t0 t ht
  obtain ⟨hsodd, hsX⟩ := hs
  by_cases hTt : Tt < 0
  · exfalso
    have hnn : (0 : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hTt0 : 0 ≤ Tt := not_lt.mp hTt
  -- (1) vanishing at the half point `s/2`
  have h0 : fAt (lamP φ α v L) (QJ φ b k L ι v σ p J μ t0 t) ((s : ℂ) / 2) = 0 := by
    have hh := hvan s hsX t0 t (by linarith)
    simpa using hh
  -- (2) the parity split (BW (28) on the curve)
  have hsplit := Qdesc_half_split φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p
      J μ hμ t0 t (lamP φ α v L) (s : ℂ)
  set C : (Fin r → Fin 2) → ℂ :=
    fun ε' => Complex.exp ((s : ℂ) / 2 * ∑ j, ((ε' j : ℕ) : ℂ) * lamP φ α v L j) with hCdef
  set V : (Fin r → Fin 2) → ℂ :=
    fun ε' => fAt (lamP φ α v L) (QJ φ b k L ι v σ p (J + 1)
      (fun j => μ j + 2 ^ J * (ε' j : ℕ)) t0 t) (s : ℂ) with hVdef
  have hsum0 : ∑ ε' : Fin r → Fin 2, C ε' * V ε' = 0 := by
    have hs : (∑ ε' : Fin r → Fin 2, C ε' * V ε')
        = fAt (lamP φ α v L) (QJ φ b k L ι v σ p J μ t0 t) ((s : ℂ) / 2) := by
      simp only [hCdef, hVdef, QJ]
      exact hsplit.symm
    rw [hs, h0]
  -- (3) each level-`(J+1)` value lies in `φ(K)`
  have hval : ∀ ε' : Fin r → Fin 2, ∃ x : K, V ε' = φ x := by
    intro ε'
    have h := Qdesc_val_mem φ α b k v L α' ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p
      hexp (J + 1) (fun j => μ j + 2 ^ J * (ε' j : ℕ)) t0 t s
    simpa only [hVdef, QJ] using h
  choose x hx using hval
  -- (4) square roots `ρ_j = e^{ℓ_j/2}` of `φ(α'_j)`
  set ρ : Fin r → ℂ := fun j => Complex.exp (lamP φ α v L j / 2) with hρdef
  have hρ : ∀ j, ρ j ^ 2 = φ (α' j) := by
    intro j
    have h2 : (((2 : ℕ) : ℂ)) * (lamP φ α v L j / 2) = lamP φ α v L j := by ring
    have he := Complex.exp_nat_mul (lamP φ α v L j / 2) 2
    rw [h2] at he
    rw [hρdef, ← he, hexp j]
  -- (5) `s` odd: `s = 2m+1`
  obtain ⟨m, hm⟩ := hsodd
  set a : (Fin r → Fin 2) → K :=
    fun ε' => x ε' * ∏ j, (α' j) ^ (m * ((ε' j : ℕ) : ℤ)) with hadef
  have hstep : ∀ j, Complex.exp ((s : ℂ) / 2 * lamP φ α v L j) = (φ (α' j)) ^ m * ρ j := by
    intro j
    have h1 : (s : ℂ) / 2 * lamP φ α v L j
        = (m : ℂ) * lamP φ α v L j + lamP φ α v L j / 2 := by
      rw [hm]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, hρdef, hexp j]
  have hC1 : ∀ ε' : Fin r → Fin 2, C ε' =
      ∏ j, (Complex.exp ((s : ℂ) / 2 * lamP φ α v L j)) ^ (ε' j : ℕ) := by
    intro ε'
    simp only [hCdef]
    rw [Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    rw [show (s : ℂ) / 2 * (((ε' j : ℕ) : ℂ) * lamP φ α v L j)
        = (((ε' j : ℕ) : ℂ)) * ((s : ℂ) / 2 * lamP φ α v L j) by ring]
    rw [← Complex.exp_nat_mul]
  have hC2 : ∀ ε' : Fin r → Fin 2, C ε' =
      (∏ j, ((φ (α' j)) ^ m) ^ (ε' j : ℕ)) * (∏ j, ρ j ^ (ε' j : ℕ)) := by
    intro ε'
    rw [hC1 ε', ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [hstep j, mul_pow]
  have hφprod : ∀ ε' : Fin r → Fin 2, (∏ j, ((φ (α' j)) ^ m) ^ (ε' j : ℕ))
      = φ (∏ j, (α' j) ^ (m * ((ε' j : ℕ) : ℤ))) := by
    intro ε'
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast, ← zpow_mul, ← map_zpow₀]
  -- (6) the summands are Kummer multiples of `φ(a_ε) ∏ρ^ε`
  have key : ∀ ε' : Fin r → Fin 2, C ε' * V ε' = φ (a ε') * ∏ j, ρ j ^ (ε' j : ℕ) := by
    intro ε'
    rw [hx ε', hC2 ε', hφprod ε']
    simp only [hadef]
    rw [map_mul]
    ring
  have hsum : ∑ ε' : Fin r → Fin 2, φ (a ε') * ∏ j, ρ j ^ (ε' j : ℕ) = 0 := by
    rw [show (∑ ε' : Fin r → Fin 2, φ (a ε') * ∏ j, ρ j ^ (ε' j : ℕ))
        = ∑ ε' : Fin r → Fin 2, C ε' * V ε' from
      Finset.sum_congr rfl (fun ε' _ => (key ε').symm)]
    exact hsum0
  -- (7) Kummer independence
  have ha0 := kummer_indep φ α' hα'ne hK ρ hρ a hsum
  have hx0 : ∀ ε' : Fin r → Fin 2, x ε' = 0 := by
    intro ε'
    have h := congrFun ha0 ε'
    simp only [hadef, Pi.zero_apply] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · exact absurd h1 (Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hα'ne j)))
  have hV0 : V ε = 0 := by
    rw [hx ε, hx0 ε, map_zero]
  have hgoal : fAt (lamP φ α v L) (QJ φ b k L ι v σ p (J + 1)
      (fun j => μ j + 2 ^ J * (ε j : ℕ)) t0 t) (s : ℂ) = 0 := hV0
  simpa only [Nat.cast_one, div_one] using hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.num19_half -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num19_half`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 1–1.5 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

set_option maxHeartbeats 1000000

namespace Work.BW

/-! ### Elementary bounds on `ξ = pxi r = 1 - 0.536/r` and on `exp (-0.536)`.

All of these are pure real arithmetic, valid for `r ≥ 2`. -/

private lemma bwLocal485_exp_neg_536_ge : (0.5847 : ℝ) ≤ Real.exp (-0.536) := by
  have h := Real.exp_bound (x := (-0.536:ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

private lemma bwLocal485_exp_neg_536_le : Real.exp (-0.536) ≤ 0.5851 := by
  have h := Real.exp_bound (x := (-0.536:ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.1]

private lemma bwLocal485_log_four_ge_one : (1:ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [Real.exp_one_lt_three]

private lemma bwLocal485_pxi_pos (r : ℕ) (hr : 2 ≤ r) : 0 < pxi r := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  simp only [pxi]
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private lemma bwLocal485_pxi_le_one (r : ℕ) (hr : 2 ≤ r) : pxi r ≤ 1 := by
  simp only [pxi]
  have h : (0:ℝ) ≤ 0.536/(r:ℝ) := by positivity
  linarith

private lemma bwLocal485_pxi_pow_r_le (r : ℕ) (hr : 2 ≤ r) : pxi r ^ r ≤ Real.exp (-0.536) := by
  have h2 : (0.536:ℝ) ≤ (r:ℝ) := by
    have : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  simpa only [pxi] using Real.one_sub_div_pow_le_exp_neg (n := r) (t := 0.536) h2

private lemma bwLocal485_pxi_pow_pred_lower (r : ℕ) (hr : 2 ≤ r) : Real.exp (-0.536) ≤ pxi r ^ (r-1) := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hxi_pos : 0 < pxi r := bwLocal485_pxi_pos r hr
  have hlog : -(0.536/((r:ℝ)-0.536)) ≤ Real.log (pxi r) := by
    have h1 : (0:ℝ) < 1 - 0.536/(r:ℝ) := by
      rw [sub_pos, div_lt_one hrpos]; linarith
    have h2 : Real.log ((1 - 0.536/(r:ℝ))⁻¹) ≤ (1 - 0.536/(r:ℝ))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_inv] at h2
    have h3 : (1 - 0.536/(r:ℝ))⁻¹ - 1 = 0.536/((r:ℝ)-0.536) := by
      have hne1 : (1 - 0.536/(r:ℝ)) ≠ 0 := ne_of_gt h1
      have hne2 : ((r:ℝ)-0.536) ≠ 0 := by apply ne_of_gt; linarith
      field_simp
      ring
    rw [h3] at h2
    have h4 : (1 - 0.536/(r:ℝ)) = pxi r := by simp only [pxi]
    rw [h4] at h2
    linarith
  rw [← Real.le_log_iff_exp_le (pow_pos hxi_pos _)]
  rw [Real.log_pow]
  have hfac : (0:ℝ) ≤ ((r-1 : ℕ) : ℝ) := by positivity
  have hrk : (0:ℝ) < (r:ℝ) - 0.536 := by linarith
  have hle : ((r-1:ℕ):ℝ) * (0.536/((r:ℝ)-0.536)) ≤ 0.536 := by
    rw [← mul_div_assoc]
    rw [div_le_iff₀ hrk]
    have hc : ((r-1:ℕ):ℝ) = (r:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have : ((r-1:ℕ):ℝ) ≤ (r:ℝ) - 0.536 := by rw [hc]; linarith
    nlinarith [this]
  nlinarith [hlog, hfac, hle]

private lemma bwLocal485_pxi_pow_pred_le (r : ℕ) (hr : 2 ≤ r) : pxi r ^ (r-1) ≤ 0.732 := by
  rcases lt_or_eq_of_le hr with h3 | h2
  · have hxr : pxi r ^ r ≤ 0.5851 := le_trans (bwLocal485_pxi_pow_r_le r hr) bwLocal485_exp_neg_536_le
    have hxi_ge : (1 - 0.536/3 : ℝ) ≤ pxi r := by
      simp only [pxi]
      have hrR : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3
      have h : 0.536/(r:ℝ) ≤ 0.536/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrR
      linarith
    have hpos : 0 < pxi r := bwLocal485_pxi_pos r hr
    have hmul : pxi r ^ (r-1) * pxi r = pxi r ^ r := by
      have hr1 : 1 ≤ r := by omega
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    have h1 : pxi r ^ (r-1) * (1 - 0.536/3) ≤ 0.5851 := by
      have h0 : (0:ℝ) ≤ pxi r ^ (r-1) := by positivity
      calc pxi r ^ (r-1) * (1-0.536/3) ≤ pxi r ^ (r-1) * pxi r :=
              mul_le_mul_of_nonneg_left hxi_ge h0
        _ = pxi r ^ r := hmul
        _ ≤ 0.5851 := hxr
    have h0 : (0:ℝ) ≤ pxi r ^ (r-1) := by positivity
    have hge : (0.8:ℝ) ≤ 1 - 0.536/3 := by norm_num
    have hA : 0.8 * pxi r ^ (r-1) ≤ 0.5851 := by
      calc 0.8 * pxi r ^ (r-1) ≤ (1 - 0.536/3) * pxi r ^ (r-1) :=
              mul_le_mul_of_nonneg_right hge h0
        _ = pxi r ^ (r-1) * (1 - 0.536/3) := by ring
        _ ≤ 0.5851 := h1
    nlinarith [hA]
  · subst h2; norm_num [pxi]

private lemma bwLocal485_pxi_pow_r_ge (r : ℕ) (hr : 2 ≤ r) : (0.53 : ℝ) ≤ pxi r ^ r := by
  by_cases h5 : r ≤ 5
  · interval_cases r <;> norm_num [pxi]
  · simp only [not_le] at h5
    have hK1 : Real.exp (-0.536) ≤ pxi r ^ (r-1) := bwLocal485_pxi_pow_pred_lower r hr
    have hxi6 : (1 - 0.536/6 : ℝ) ≤ pxi r := by
      simp only [pxi]
      have hrR : (6:ℝ) ≤ (r:ℝ) := by exact_mod_cast h5
      have h : 0.536/(r:ℝ) ≤ 0.536/6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrR
      linarith
    have hmul : pxi r ^ r = pxi r ^ (r-1) * pxi r := by
      have hr1 : 1 ≤ r := by omega
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    have hstep : (0.53:ℝ) ≤ Real.exp (-0.536) * (1 - 0.536/6) := by
      nlinarith [bwLocal485_exp_neg_536_ge]
    calc (0.53:ℝ) ≤ Real.exp (-0.536) * (1 - 0.536/6) := hstep
      _ ≤ pxi r ^ (r-1) * pxi r := by
            apply mul_le_mul hK1 hxi6 (by norm_num) (by positivity)
      _ = pxi r ^ r := hmul.symm

/-- `0.044 * J / L ≤ 0.044 * k / 1.386` when `L ≥ 1.386` and `J ≤ k`. -/
private lemma bwLocal485_JL_le (L : ℝ) (hLpos : 0 < L) (hL1386 : (1.386:ℝ) ≤ L) (J k : ℕ) (hk : J ≤ k) :
    0.044 * (J:ℝ) / L ≤ 0.044 * (k:ℝ) / 1.386 := by
  have h1 : 0.044 * (J:ℝ) / L ≤ 0.044 * (k:ℝ) / L := by
    apply div_le_div_of_nonneg_right
    · have : (J:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      linarith
    · exact le_of_lt hLpos
  have h2 : 0.044 * (k:ℝ) / L ≤ 0.044 * (k:ℝ) / 1.386 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hL1386
  linarith

/-- `0.044 * J / L ≤ 2.2` when `J ≤ 50 L`. -/
private lemma bwLocal485_JL_le50 (L : ℝ) (hLpos : 0 < L) (J : ℕ) (hJ : (J:ℝ) ≤ 50 * L) :
    0.044 * (J:ℝ) / L ≤ 2.2 := by
  have h1 : (J:ℝ) / L ≤ 50 := by rw [div_le_iff₀ hLpos]; linarith
  have h2 : (0.044:ℝ) * ((J:ℝ)/L) ≤ 0.044 * 50 := mul_le_mul_of_nonneg_left h1 (by norm_num)
  rw [← mul_div_assoc] at h2
  linarith [h2]

/-- BW §19 numerics, half-integer step at level `J` (p. 55–56), in units `2^rSD` with `S' = 2^{r-1}S^{(J)}`, `T' = [(1−ξ)ξ^{r-1}T^{(J)}]`. 𝒥-part: `0·735ξ^{r-1+rJ} + 1·087 + 5·646(2ξ^r)^{-J} + 0·044J/log(2rd) − 12·43ξ^{r-1} ≤ −0·105` (BW: `2{0·735ξ^{r-1} + 6·733 − 12·43ξ^{r-1}}S'D ≤ −0·21S'D`). ℐ-part: `1·021(6·3ξ^{r-1} + q) + 0·735ξ^{r-1+rJ} − 7·893 + 2·525(2ξ^r)^{-J} + 0·044J/log(2rd) ≤ −0·12` (BW: `2{1·02S'(T'+1) + 0·735ξ^{r-1}S'D − 5·368S'D} ≤ −0·25S'D`). The `q` term needs the non-degeneracy bound `q ≤ (2ξ^r)^{-J}/r`; without it the ℐ-part FAILS for large `J` (e.g. `r = 2, d = 1, σ = 1, J ≥ 23`). Checked numerically (worst −0·112, −0·1215 at `J = 0`; the coefficient 1·021 replaces BW's 1·02 because BW's 2·03 fails at `T' = 0`, see `num_blaschke_eta`). -/
theorem num19_half {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J : ℝ) ≤ 50 * Real.log (2 * r * d)) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ (2 * pxi r ^ r)⁻¹ ^ J / r)
    (hq2 : q ≤ (pxi r ^ r)⁻¹ ^ J / (2 * (r : ℝ) ^ r * 32 ^ (r + 1) * d * Real.log (2 * r * d))) :
    0.735 * pxi r ^ (r - 1 + r * J) + 1.087 + 5.646 * (2 * pxi r ^ r)⁻¹ ^ J +
        0.044 * J / Real.log (2 * r * d) - 12.43 * pxi r ^ (r - 1) ≤ -0.105 ∧
      1.021 * (6.3 * pxi r ^ (r - 1) + q) + 0.735 * pxi r ^ (r - 1 + r * J) - 7.893 +
        2.525 * (2 * pxi r ^ r)⁻¹ ^ J + 0.044 * J / Real.log (2 * r * d) ≤ -0.12 := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hxi_pos : 0 < pxi r := bwLocal485_pxi_pos r hr
  have hxi_nonneg : 0 ≤ pxi r := le_of_lt hxi_pos
  have hxi_le1 : pxi r ≤ 1 := bwLocal485_pxi_le_one r hr
  have hK1 : Real.exp (-0.536) ≤ pxi r ^ (r-1) := bwLocal485_pxi_pow_pred_lower r hr
  have hK2 : pxi r ^ (r-1) ≤ 0.732 := bwLocal485_pxi_pow_pred_le r hr
  have hK3 : pxi r ^ r ≤ 0.5851 := le_trans (bwLocal485_pxi_pow_r_le r hr) bwLocal485_exp_neg_536_le
  have hK4 : (0.53:ℝ) ≤ pxi r ^ r := bwLocal485_pxi_pow_r_ge r hr
  have hx_lo : (0.5847:ℝ) ≤ pxi r ^ (r-1) := le_trans bwLocal485_exp_neg_536_ge hK1
  have hb6 : (1.06:ℝ) ≤ 2 * pxi r ^ r := by linarith
  have hbinv : (2 * pxi r ^ r)⁻¹ ≤ (1.06:ℝ)⁻¹ := inv_anti₀ (by norm_num) hb6
  set L : ℝ := Real.log (2 * r * d) with hL
  have hLpos : 0 < L := by
    rw [hL]; apply Real.log_pos; nlinarith [hrR, hdR]
  have hL4 : Real.log 4 ≤ L := by
    rw [hL]; apply Real.log_le_log (by norm_num); nlinarith [hrR, hdR]
  have hL1386 : (1.386:ℝ) ≤ L := by
    have h4 : (1.386:ℝ) ≤ Real.log 4 := by
      have h := Real.log_two_gt_d9
      rw [Real.log_four_eq]; linarith
    linarith
  have hL1 : (1:ℝ) ≤ L := le_trans (by norm_num) hL1386
  set D : ℝ := 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * d * Real.log (2 * r * d) with hDdef
  have hD18 : (2:ℝ)^18 ≤ D := by
    have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
      have hrw : (r:ℝ)^r = (r:ℝ)^(r-2) * (r:ℝ)^2 := by
        rw [← pow_add]; congr 1; omega
      have h1 : (4:ℝ) ≤ (r:ℝ)^2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hrR 2
        norm_num at h ⊢; linarith
      have h2 : (1:ℝ) ≤ (r:ℝ)^(r-2) := one_le_pow₀ (by linarith : (1:ℝ) ≤ (r:ℝ))
      rw [hrw]
      nlinarith [h1, h2, pow_nonneg (by linarith : (0:ℝ) ≤ (r:ℝ)) 2]
    have h32 : (32768:ℝ) ≤ 32^(r+1) := by
      have hrw : (32:ℝ)^(r+1) = 32^3 * 32^(r-2) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (32768:ℝ) ≤ 32^3 := by norm_num
      have h2 : (1:ℝ) ≤ 32^(r-2) := one_le_pow₀ (by norm_num)
      rw [hrw]
      nlinarith [h1, h2]
    have hA : (8:ℝ) ≤ 2 * (r:ℝ)^r := by linarith
    have hkey : (262144:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) := by
      have h := mul_le_mul hA h32 (by positivity) (by positivity)
      norm_num at h
      exact h
    have hkey2 : (262144:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) := by
      have h := mul_le_mul hkey hdR (by positivity) (by positivity)
      simpa using h
    have hkey3 : (262144:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * L := by
      have h := mul_le_mul hkey2 hL1 (by positivity) (by positivity)
      simpa using h
    have h218 : (2:ℝ)^18 = 262144 := by norm_num
    rw [hDdef, h218]
    exact hkey3
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)^18) hD18
  have hJc : ∀ J : ℕ, 1 ≤ J → 0.735 * pxi r ^ (r - 1 + r * J) ≤ 0.3148 := by
    intro J hJ1
    have hle : r ≤ r * J := Nat.le_mul_of_pos_right (m := J) r (by omega : 0 < J)
    have hpow : pxi r ^ (r * J) ≤ pxi r ^ r := pow_le_pow_of_le_one hxi_nonneg hxi_le1 hle
    rw [pow_add]
    have h1 : pxi r ^ (r - 1) * pxi r ^ (r * J) ≤ 0.732 * 0.5851 :=
      mul_le_mul hK2 (le_trans hpow hK3) (by positivity) (by norm_num)
    nlinarith [h1]
  have hbpg : ∀ J : ℕ, (2 * pxi r ^ r)⁻¹ ^ J ≤ (1.06:ℝ)⁻¹ ^ J :=
    fun J => pow_le_pow_left₀ (by positivity) hbinv J
  have hterm3 : 1.021 * (6.3 * pxi r ^ (r-1)) ≤ 4.7085 := by nlinarith [hK2]
  have hq03 : 1.021 * q ≤ 0.3 := by
    have hA : q ≤ (2 * pxi r ^ r)⁻¹ ^ J / r := hq1
    have hB : q ≤ (pxi r ^ r)⁻¹ ^ J / D := hq2
    have hD37 : (2:ℝ)^37 ≤ (r:ℝ)^19 * D := by
      have hr19 : (2:ℝ)^19 ≤ (r:ℝ)^19 := pow_le_pow_left₀ (by norm_num) hrR 19
      have h2 : (2:ℝ)^37 = (2:ℝ)^19 * (2:ℝ)^18 := by norm_num
      rw [h2]
      exact mul_le_mul hr19 hD18 (by norm_num) (by positivity)
    have hbase : (1:ℝ) ≤ (2:ℝ)^19 * (pxi r ^ r)^20 := by
      have h2 : (0.53:ℝ)^20 ≤ (pxi r ^ r)^20 := pow_le_pow_left₀ (by norm_num) hK4 20
      have h3 : (1:ℝ) ≤ (2:ℝ)^19 * (0.53:ℝ)^20 := by norm_num
      nlinarith [h2, h3]
    have huv : (((2 * pxi r ^ r)⁻¹)^J)^19 * ((pxi r ^ r)⁻¹)^J ≤ 1 := by
      have hid : (((2 * pxi r ^ r)⁻¹)^J)^19 * ((pxi r ^ r)⁻¹)^J
            = (((2:ℝ)^19 * (pxi r ^ r)^20)⁻¹)^J := by
        have e1 : (((2 * pxi r ^ r)⁻¹)^J)^19 = (((2 * pxi r ^ r)⁻¹)^19)^J := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
        rw [e1, ← mul_pow, inv_pow, ← mul_inv]
        congr 1
        rw [mul_pow]
        ring
      rw [hid]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hbase)
    have hq20 : q^20 ≤ 1/(2:ℝ)^37 := by
      have hq19 : q^19 ≤ ((2 * pxi r ^ r)⁻¹ ^ J / r)^19 := pow_le_pow_left₀ hq0 hA 19
      have hstep : q^20 ≤ (((2 * pxi r ^ r)⁻¹ ^ J / r)^19) * ((pxi r ^ r)⁻¹ ^ J / D) := by
        calc q^20 = q^19 * q := by ring
          _ ≤ (((2 * pxi r ^ r)⁻¹ ^ J / r)^19) * ((pxi r ^ r)⁻¹ ^ J / D) :=
                mul_le_mul hq19 hB hq0 (by positivity)
      have hid2 : (((2 * pxi r ^ r)⁻¹ ^ J / r)^19) * ((pxi r ^ r)⁻¹ ^ J / D)
            = (((2 * pxi r ^ r)⁻¹) ^ J) ^ 19 * ((pxi r ^ r)⁻¹ ^ J) / ((r:ℝ)^19 * D) := by
        rw [div_pow, div_mul_div_comm]
      calc q^20 ≤ (((2 * pxi r ^ r)⁻¹ ^ J / r)^19) * ((pxi r ^ r)⁻¹ ^ J / D) := hstep
        _ ≤ 1 / ((r:ℝ)^19 * D) := by
              rw [hid2]
              apply div_le_div_of_nonneg_right huv (by positivity)
        _ ≤ 1/(2:ℝ)^37 := by
              apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD37
    have h1 : (1.021 * q)^20 ≤ (0.3)^20 := by
      rw [mul_pow]
      calc (1.021:ℝ)^20 * q^20 ≤ 1.021^20 * (1/(2:ℝ)^37) :=
              mul_le_mul_of_nonneg_left hq20 (by norm_num)
        _ ≤ (0.3:ℝ)^20 := by norm_num
    exact (pow_le_pow_iff_left₀ (by linarith : (0:ℝ) ≤ 1.021*q) (by norm_num) (by norm_num)).mp h1
  constructor
  · -- ================= conjunct 1 (𝒥) =================
    by_cases hJ0 : J = 0
    · subst hJ0
      have hp0 : pxi r ^ (r - 1 + r * 0) = pxi r ^ (r - 1) := rfl
      rw [hp0, pow_zero]
      simp only [Nat.cast_zero, mul_zero, zero_div, mul_one, add_zero]
      linarith [hx_lo]
    · have hJpos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
      have hth := hJc J hJpos
      have hneg : -12.43 * pxi r ^ (r-1) ≤ -12.43 * 0.5847 := by nlinarith [hx_lo]
      by_cases h12 : J ≤ 12
      · have hp : 5.646 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 5.327 := by
          have hp1 : (2 * pxi r ^ r)⁻¹ ^ J ≤ (1.06:ℝ)⁻¹ := by
            calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpg J
              _ ≤ (1.06:ℝ)⁻¹^1 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) hJpos
              _ = (1.06:ℝ)⁻¹ := pow_one _
          calc 5.646 * (2*pxi r^r)⁻¹^J ≤ 5.646 * (1.06:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hp1 (by norm_num)
            _ ≤ 5.327 := by norm_num
        have hJL : 0.044 * (J:ℝ) / L ≤ 0.381 := by
          have ha := bwLocal485_JL_le L hLpos hL1386 J 12 h12
          have hb : 0.044 * (12:ℝ) / 1.386 ≤ 0.381 := by norm_num
          linarith
        linarith [hth, hneg, hp, hJL]
      · have h13 : 13 ≤ J := by omega
        have hp : 5.646 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 2.648 := by
          have hp1 : (2 * pxi r ^ r)⁻¹ ^ J ≤ (1.06:ℝ)⁻¹^13 := by
            calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpg J
              _ ≤ (1.06:ℝ)⁻¹^13 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) h13
          calc 5.646 * (2*pxi r^r)⁻¹^J ≤ 5.646 * (1.06:ℝ)⁻¹^13 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
            _ ≤ 2.648 := by norm_num
        have hJL : 0.044 * (J:ℝ) / L ≤ 2.2 := bwLocal485_JL_le50 L hLpos J hJ
        linarith [hth, hneg, hp, hJL]
  · -- ================= conjunct 2 (ℐ) =================
    by_cases hJ0 : J = 0
    · subst hJ0
      have hp0 : pxi r ^ (r - 1 + r * 0) = pxi r ^ (r - 1) := rfl
      rw [hp0, pow_zero]
      simp only [Nat.cast_zero, mul_zero, zero_div, mul_one, add_zero]
      have hq2' : q ≤ 1 / D := by simpa using hq2
      have hq : q ≤ 0.000005 := by
        have h1 : 1 / D ≤ 1/(2:ℝ)^18 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD18
        have h2 : (1:ℝ)/(2:ℝ)^18 ≤ 0.000005 := by norm_num
        linarith
      linarith [hK2, hq]
    · have hJpos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
      have hth := hJc J hJpos
      have hbpgJ := hbpg J
      by_cases h1 : J = 1
      · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 2.383 := by
          have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 1 := by
            calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
              _ = (1.06:ℝ)⁻¹^1 := by rw [h1]
          calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^1 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
            _ ≤ 2.383 := by norm_num
        have hJL : 0.044 * (J:ℝ) / L ≤ 0.0318 := by
          have ha := bwLocal485_JL_le L hLpos hL1386 J 1 (by omega)
          have hb : 0.044 * (1:ℝ) / 1.386 ≤ 0.0318 := by norm_num
          linarith
        linarith [hth, hterm3, hq03, hp, hJL]
      · have hJ2 : 2 ≤ J := by omega
        by_cases h2 : J = 2
        · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 2.248 := by
            have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 2 := by
              calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                _ = (1.06:ℝ)⁻¹^2 := by rw [h2]
            calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^2 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
              _ ≤ 2.248 := by norm_num
          have hJL : 0.044 * (J:ℝ) / L ≤ 0.0635 := by
            have ha := bwLocal485_JL_le L hLpos hL1386 J 2 (by omega)
            have hb : 0.044 * (2:ℝ) / 1.386 ≤ 0.0635 := by norm_num
            linarith
          linarith [hth, hterm3, hq03, hp, hJL]
        · have hJ3 : 3 ≤ J := by omega
          by_cases h3 : J = 3
          · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 2.121 := by
              have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 3 := by
                calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                  _ = (1.06:ℝ)⁻¹^3 := by rw [h3]
              calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^3 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
                _ ≤ 2.121 := by norm_num
            have hJL : 0.044 * (J:ℝ) / L ≤ 0.0953 := by
              have ha := bwLocal485_JL_le L hLpos hL1386 J 3 (by omega)
              have hb : 0.044 * (3:ℝ) / 1.386 ≤ 0.0953 := by norm_num
              linarith
            linarith [hth, hterm3, hq03, hp, hJL]
          · have hJ4 : 4 ≤ J := by omega
            by_cases h10 : J ≤ 10
            · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 2.001 := by
                have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 4 := by
                  calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                    _ ≤ (1.06:ℝ)⁻¹^4 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) hJ4
                calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^4 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
                  _ ≤ 2.001 := by norm_num
              have hJL : 0.044 * (J:ℝ) / L ≤ 0.3175 := by
                have ha := bwLocal485_JL_le L hLpos hL1386 J 10 h10
                have hb : 0.044 * (10:ℝ) / 1.386 ≤ 0.3175 := by norm_num
                linarith
              linarith [hth, hterm3, hq03, hp, hJL]
            · have hJ11 : 11 ≤ J := by omega
              by_cases h30 : J ≤ 30
              · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 1.331 := by
                  have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 11 := by
                    calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                      _ ≤ (1.06:ℝ)⁻¹^11 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) hJ11
                  calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^11 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
                    _ ≤ 1.331 := by norm_num
                have hJL : 0.044 * (J:ℝ) / L ≤ 0.9524 := by
                  have ha := bwLocal485_JL_le L hLpos hL1386 J 30 h30
                  have hb : 0.044 * (30:ℝ) / 1.386 ≤ 0.9524 := by norm_num
                  linarith
                linarith [hth, hterm3, hq03, hp, hJL]
              · have hJ31 : 31 ≤ J := by omega
                by_cases h60 : J ≤ 60
                · have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 0.415 := by
                    have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 31 := by
                      calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                        _ ≤ (1.06:ℝ)⁻¹^31 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) hJ31
                    calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^31 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
                      _ ≤ 0.415 := by norm_num
                  have hJL : 0.044 * (J:ℝ) / L ≤ 1.9048 := by
                    have ha := bwLocal485_JL_le L hLpos hL1386 J 60 h60
                    have hb : 0.044 * (60:ℝ) / 1.386 ≤ 1.9048 := by norm_num
                    linarith
                  linarith [hth, hterm3, hq03, hp, hJL]
                · have hJ61 : 61 ≤ J := by omega
                  have hp : 2.525 * (2 * pxi r ^ r)⁻¹ ^ J ≤ 0.073 := by
                    have hp1 : (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹ ^ 61 := by
                      calc (2*pxi r^r)⁻¹^J ≤ (1.06:ℝ)⁻¹^J := hbpgJ
                        _ ≤ (1.06:ℝ)⁻¹^61 := pow_le_pow_of_le_one (a := (1.06:ℝ)⁻¹) (by norm_num) (by norm_num) hJ61
                    calc 2.525 * (2*pxi r^r)⁻¹^J ≤ 2.525 * (1.06:ℝ)⁻¹^61 := mul_le_mul_of_nonneg_left hp1 (by norm_num)
                      _ ≤ 0.073 := by norm_num
                  have hJL : 0.044 * (J:ℝ) / L ≤ 2.2 := bwLocal485_JL_le50 L hLpos J hJ
                  linarith [hth, hterm3, hq03, hp, hJL]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est18 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `est18`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/


namespace Work.BW

open Complex

private lemma bwLocal486_main_arith {P d S D hp kk a0 lg lp X hh Ts : ℝ}
    (hP0 : 0 < P) (hd0 : 0 < d) (hS0 : 0 ≤ S) (hD0 : 0 ≤ D)
    (hp85 : hp ≤ 0.85 * S * D) (hlg : lg ≤ 0.001 * P * (S * D))
    (ha00 : 0 ≤ a0) :
    lp + hh * Ts + 0.204 * (1 / d) * S * D + 1.008 * X * D + lg
      + P * hp + P * ((1 - 1 / (P * d)) * (d * hh * Ts + 0.204 * S * D))
      + P * (1.007 * a0 * D) + P * (0.032 * S * D) + P * kk
      ≤ lp + P * (d * hh * Ts) + P * (1.087 * S * D)
        + 1.008 * X * D + P * (1.008 * a0 * D) + P * kk := by
  have hid : P * ((1 - 1 / (P * d)) * (d * hh * Ts + 0.204 * S * D))
      = P * (d * hh * Ts) + P * (0.204 * S * D) - hh * Ts - 0.204 * (1 / d) * S * D := by
    field_simp
    ring
  rw [hid]
  have hSD : 0 ≤ S * D := mul_nonneg hS0 hD0
  have ha0D : 0 ≤ a0 * D := mul_nonneg ha00 hD0
  have f4 : P * hp ≤ P * (0.85 * S * D) := mul_le_mul_of_nonneg_left hp85 hP0.le
  have f5 : P * (1.007 * a0 * D) ≤ P * (1.008 * a0 * D) := by
    have h : 1.007 * a0 * D ≤ 1.008 * a0 * D := by nlinarith [ha0D]
    exact mul_le_mul_of_nonneg_left h hP0.le
  linarith [hlg, f4, f5, hSD]

private lemma bwLocal486_side_arith {P d S D hh Ts hp kk a0 lg : ℝ}
    (hP0 : 0 < P) (hP4 : 4 ≤ P) (hd0 : 0 < d) (hd1 : 1 ≤ d) (hS0 : 0 ≤ S) (hD0 : 0 ≤ D)
    (hp85 : hp ≤ 0.85 * S * D) (hlg : lg ≤ 0.001 * P * (S * D))
    (hk22 : kk ≤ 2.2 * (S * D)) (ha02 : a0 ≤ 2 * S) (ha00 : 0 ≤ a0)
    (hdT : P * d * hh * Ts ≤ 0.735 * P * (S * D)) :
    hh * Ts + 0.205 * (1 / d) * S * D + 1.01 * a0 * D + P * hp
      + P * ((1 - 1 / (P * d)) * (d * hh * Ts + 0.204 * S * D))
      + P * (1.007 * a0 * D) + P * (0.032 * S * D) + P * kk + lg ≤ 9 * P * S * D := by
  have hid : P * ((1 - 1 / (P * d)) * (d * hh * Ts + 0.204 * S * D))
      = P * (d * hh * Ts) + P * (0.204 * S * D) - hh * Ts - 0.204 * (1 / d) * S * D := by
    field_simp
    ring
  rw [hid]
  have hSD : 0 ≤ S * D := mul_nonneg hS0 hD0
  have ha0D : 0 ≤ a0 * D := mul_nonneg ha00 hD0
  have hinv : 1 / d ≤ 1 := by
    rw [div_le_iff₀ hd0]
    linarith
  have f2 : 0.001 * (1 / d) * S * D ≤ 0.001 * S * D := by
    have h : (1 / d) * (S * D) ≤ 1 * (S * D) := mul_le_mul_of_nonneg_right hinv hSD
    linarith [h]
  have f4 : P * hp ≤ P * (0.85 * S * D) := mul_le_mul_of_nonneg_left hp85 hP0.le
  have f6 : 1.01 * a0 * D ≤ 1.01 * (2 * S) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha02 (by norm_num)) hD0
  have f7 : P * (1.007 * a0 * D) ≤ P * (1.007 * (2 * S) * D) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha02 (by norm_num)) hD0) hP0.le
  have f8 : P * kk ≤ P * (2.2 * (S * D)) := mul_le_mul_of_nonneg_left hk22 hP0.le
  have hP4SD : 4 * (S * D) ≤ P * (S * D) := mul_le_mul_of_nonneg_right hP4 hSD
  nlinarith [hlg, f2, f4, f6, f7, f8, hSD, hP4SD, hdT]


/-- BW (18) at level `J` (p. 46, p. 58): for integer `s`, `2^{-J}|s| ≤ 4S`, `g(s/2) ≠ 0`: `log|f(z)/f(s/2)| ≤ 2^r{dhT* + 1·087SD + 1·008·2^{-J}(|z/2^r| + |s/2|)D + kum_J}`. From `est13`, `est14`, `est17`, (12). -/
theorem est18 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 4 * acS K r b v) (hg : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) ≠ 0) (z : ℂ) :
    ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ *
      Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) := by
  have hr : 2 ≤ r := H.hr
  have hdNat : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Module.finrank_pos)
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hdNat
  have hd0 : (0 : ℝ) < (dK K : ℝ) := by linarith
  have hP0 : (0 : ℝ) < 2 ^ r := by positivity
  have hP4 : (4 : ℝ) ≤ 2 ^ r := by
    have h : (2:ℝ) ^ 2 ≤ (2:ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    norm_num at h
    linarith
  have hP1 : (1 : ℝ) ≤ 2 ^ r := by linarith [hP4]
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  have hhpos : (0 : ℝ) < (acH K b v : ℝ) := by
    have : (0:ℕ) < acH K b v := by omega
    exact_mod_cast this
  have hSpos : (0 : ℝ) < acS K r b v := by
    have : (0:ℕ) < pS r (dK K) (acH K b v) := by
      rw [pS]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hdNat) (by omega)
    simpa [acS] using (show (0:ℝ) < (pS r (dK K) (acH K b v) : ℝ) by exact_mod_cast this)
  have hS0 : (0 : ℝ) ≤ acS K r b v := le_of_lt hSpos
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hlogpos : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    apply Real.log_pos
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [h2, hd1]
  have hDlow := (num_D_lower hr hdNat σ hσ).1
  have hDpos : (0 : ℝ) < acD K σ := by
    have hpos : (0:ℝ) < 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) * Real.log (2 * r * (dK K)) := by
      have : (0:ℝ) < (r:ℝ) ^ r := by positivity
      positivity
    show (0:ℝ) < pD r (dK K) σ
    linarith [hDlow, hpos]
  have hD0 : (0 : ℝ) ≤ acD K σ := le_of_lt hDpos
  have hSD0 : (0 : ℝ) ≤ acS K r b v * acD K σ := mul_nonneg hS0 hD0
  have hlg : Real.log 2 ≤ 0.001 * 2 ^ r * (acS K r b v * acD K σ) := by
    have h := (num_kum hr hdNat h19 σ hσ J).2.2
    have h1 : 0.001 * acS K r b v * acD K σ ≤ 0.001 * 2 ^ r * (acS K r b v * acD K σ) := by
      nlinarith [hP1, hSD0]
    linarith [h, h1]
  have hk22 : kumJ K b v σ J ≤ 2.2 * (acS K r b v * acD K σ) := by
    have hJle : (J : ℝ) ≤ 50 * Real.log (2 * (r:ℝ) * (dK K:ℝ)) := by
      have h := Nat.floor_le (show (0:ℝ) ≤ 50 * Real.log (2 * (r:ℝ) * (dK K:ℝ)) by positivity)
      have hpi : pI r (dK K) = ⌊50 * Real.log (2 * (r:ℝ) * (dK K:ℝ))⌋₊ := rfl
      rw [hpi] at hJ
      exact le_trans (by exact_mod_cast hJ) h
    have hJD : (J : ℝ) / Real.log (2 * (r:ℝ) * (dK K:ℝ)) ≤ 50 := by
      rw [div_le_iff₀ hlogpos]
      linarith [hJle]
    calc kumJ K b v σ J
        = 0.044 * ((J : ℝ) / Real.log (2 * (r:ℝ) * (dK K:ℝ))) * (acS K r b v * acD K σ) := by
          simp only [kumJ]; ring
      _ ≤ 0.044 * 50 * (acS K r b v * acD K σ) := by
          have h1 := mul_le_mul_of_nonneg_right hJD (by norm_num : (0:ℝ) ≤ 0.044)
          have h2 := mul_le_mul_of_nonneg_right h1 hSD0
          linarith [h2]
      _ = 2.2 * (acS K r b v * acD K σ) := by norm_num
  have hdhT : (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤ 0.735 * (acS K r b v * acD K σ) := by
    have hTtight := (num_T hr hdNat h19 σ hσ).2.2.1
    have h1 : (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤
        (dK K : ℝ) * (acH K b v : ℝ) * acT K σ :=
      mul_le_mul_of_nonneg_left hTst (mul_nonneg hd0.le (le_of_lt hhpos))
    have h2 : acT K σ = (pT r (dK K) σ : ℝ) := rfl
    rw [h2] at h1
    linarith [h1, hTtight]
  have hdT : 2 ^ r * (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤ 0.735 * 2 ^ r * (acS K r b v * acD K σ) := by
    have h := mul_le_mul_of_nonneg_left hdhT hP0.le
    linarith [h]
  have ha02 : ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) ≤ 2 * acS K r b v := by
    have h : ((|s| : ℤ) : ℝ) / 2 ^ J * (1 / 2) ≤ 4 * acS K r b v * (1 / 2) :=
      mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1/2)
    have e1 : ((|s| : ℤ) : ℝ) / 2 ^ J * (1 / 2) = (((|s| : ℤ) : ℝ) / 2) / 2 ^ J := by ring
    have e2 : 4 * acS K r b v * (1 / 2) = 2 * acS K r b v := by ring
    linarith [h, e1, e2]
  have ha00 : (0 : ℝ) ≤ (((|s| : ℤ) : ℝ) / 2) / 2 ^ J := by positivity
  have hnorm : ‖(s : ℂ) / 2‖ = ((|s| : ℤ) : ℝ) / 2 := by
    rw [norm_div, Complex.norm_intCast, Int.cast_abs]
    norm_num
  have hnorm' : ‖(s : ℂ) / 2‖ / 2 ^ J = (((|s| : ℤ) : ℝ) / 2) / 2 ^ J := by rw [hnorm]
  have hUp := est13p H J μ Tst hTst t0 t ht z
  have hB17 := est17 H J μ Tst hTst t0 t ht s hg
  have hC14 := est14 H J hJ μ Tst hTst t0 t ht ((s : ℂ) / 2)
  rw [hnorm'] at hC14
  have hside := bwLocal486_side_arith (P := (2:ℝ)^r) (d := (dK K : ℝ)) (S := acS K r b v)
      (D := acD K σ) (hh := (acH K b v : ℝ)) (Ts := Tst) (hp := Height.logHeight p)
      (kk := kumJ K b v σ J) (a0 := (((|s| : ℤ) : ℝ) / 2) / 2 ^ J) (lg := Real.log 2)
      hP0 hP4 hd0 hd1 hS0 hD0 H.hp12 hlg hk22 ha02 ha00 hdT
  have hBsplit : lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J)
      = lnp φ p - (2 ^ r * Height.logHeight p
        + 2 ^ r * ((1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ))
        + 2 ^ r * (1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ) + 2 ^ r * (0.032 * acS K r b v * acD K σ)
        + 2 ^ r * kumJ K b v σ J) := by ring
  have hCsplit : lnp φ p + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
          (acS K r b v * acD K σ) + Real.log 2
      = lnp φ p + (acH K b v : ℝ) * Tst + 0.205 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ
        + 1.01 * ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ - 9 * 2 ^ r * (acS K r b v * acD K σ)
        + Real.log 2 := by
    field_simp
    ring
  have hside' : lnp φ p + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
          (acS K r b v * acD K σ) + Real.log 2
      ≤ lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) := by
    linarith [hside, hCsplit, hBsplit]
  have hmain : (lnp φ p + (acH K b v : ℝ) * Tst + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.008 * (‖z‖ / 2 ^ J) * acD K σ) + Real.log 2
      ≤ (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J))
      + 2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by
    have h2 : 2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)
        = 2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst) + 2 ^ r * (1.087 * acS K r b v * acD K σ)
          + 1.008 * (‖z‖ / 2 ^ J) * acD K σ + 2 ^ r * (1.008 * ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ)
          + 2 ^ r * kumJ K b v σ J := by
      field_simp
      ring
    have hma := bwLocal486_main_arith (P := (2:ℝ)^r) (d := (dK K : ℝ)) (S := acS K r b v)
        (D := acD K σ) (hh := (acH K b v : ℝ)) (Ts := Tst) (hp := Height.logHeight p)
        (kk := kumJ K b v σ J) (a0 := (((|s| : ℤ) : ℝ) / 2) / 2 ^ J) (lg := Real.log 2)
        (lp := lnp φ p) (X := ‖z‖ / 2 ^ J) hP0 hd0 hS0 hD0 H.hp12 hlg ha00
    linarith [hma, h2, hBsplit]
  have hLow : Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) -
        Real.log 2) ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
    have htri : ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ ≤
        ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ +
        ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) - acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
      have h := norm_sub_le (acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2))
        (acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) - acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2))
      simpa [sub_sub_cancel] using h
    have hexp_le : Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * ((((|s| : ℤ) : ℝ) / 2) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
          acS K r b v * acD K σ)
        ≤ Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) -
        Real.log 2) := by
      rw [Real.exp_le_exp]
      linarith [hside']
    have hexp2 : Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) -
        Real.log 2)
        = Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J)) / 2 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith [hB17, hC14, hexp_le, htri, hexp2]
  have hUp' : ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤
      Real.exp (lnp φ p + (acH K b v : ℝ) * Tst + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.008 * (‖z‖ / 2 ^ J) * acD K σ) := hUp
  calc ‖acf φ α b k L ι v σ p J μ t0 t z‖
      ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * Tst + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
          1.008 * (‖z‖ / 2 ^ J) * acD K σ) := hUp'
    _ ≤ Real.exp ((lnp φ p - 2 ^ r * (Height.logHeight p +
          (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
          1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) -
          Real.log 2) +
        2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
          1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) := by
        rw [Real.exp_le_exp]
        linarith [hmain]
    _ = Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
          (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
          1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) -
          Real.log 2) *
        Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
          1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) :=
        Real.exp_add _ _
    _ ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ *
        Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.087 * acS K r b v * acD K σ +
          1.008 * ((‖z‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) :=
        mul_le_mul_of_nonneg_right hLow (Real.exp_nonneg _)


end Work.BW

end

/- SOURCE: Submission.Work.BW.est22 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `est22`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

-- The proof needs a larger heartbeat budget than the default: the local abbreviations (`SS`, `DD`,
-- …) make some `whnf`/`linarith` steps expensive.
set_option maxHeartbeats 4000000

/-- BW (22) at level `J` (p. 50; p. 58): same hypotheses at `l`, and `g(s/2;t) ≠ 0`, `2^{-J}|s| ≤ 4S`: `log|f_m(l)/f(s/2)| ≤ 2^r{dhT* − 7·893SD + 1·01·2^{-J}(|l/2^r| + |s/2|)D + kum_J}` (the `1/d` terms cancel up to 0·02). From the §17 bound for `f_m(l)` and `est17`. -/
theorem est22 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (Tp Tpp : ℝ) (hTp : 0 ≤ Tp) (hsum : Tp + Tpp ≤ Tst) (l : ℂ)
    (hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ), ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ Tp + Tpp →
      acg φ α b k L ι v σ p J μ t0' t' l = 0)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tpp) (m : ℕ)
    (hm : (m : ℝ) ≤ Tp) (s : ℤ) (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 4 * acS K r b v)
    (hg : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) ≠ 0) :
    ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ *
      Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst - 7.893 * acS K r b v * acD K σ +
        1.01 * ((‖l‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) := by
  -- ## abbreviations
  set SS : ℝ := acS K r b v with hSS
  set DD : ℝ := acD K σ with hDD
  set RR : ℝ := 2 ^ r with hRR
  set HH : ℝ := (acH K b v : ℝ) with hHH
  set hP : ℝ := Height.logHeight p with hhP
  set kJJ : ℝ := kumJ K b v σ J with hkJJ
  set Zl : ℝ := ‖l‖ with hZl
  set sd : ℝ := ((|s| : ℤ) : ℝ) with hsd
  set VV : ℝ := (sd / 2) / 2 ^ J with hVV
  set uL : ℝ := (Zl / 2 ^ J) / SS with huL
  set qq : ℝ := 1 / (dK K : ℝ) with hqq
  set q2 : ℝ := 1 / (RR * (dK K : ℝ)) with hq2
  set HTT : ℝ := HH * Tst with hHTT
  set DHH : ℝ := (dK K : ℝ) * HH * Tst with hDHH
  set CC : ℝ := HTT + (0.282 * qq + 1.01 * uL - 9 * RR) * SS * DD with hCC
  set ZZ : ℝ := RR * (hP + (1 - q2) * (DHH + 0.204 * SS * DD) + 1.007 * VV * DD + 0.032 * SS * DD + kJJ) with hZZ
  set EE : ℝ := RR * ((dK K : ℝ) * HH * Tst - 7.893 * SS * DD + 1.01 * ((Zl / RR + sd / 2) / 2 ^ J) * DD + kJJ) with hEE
  set AA : ℝ := lnp φ p with hAA
  -- ## raw parameter facts
  have hr2 : 2 ≤ r := H.hr
  have hr2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hd1 : 1 ≤ dK K := Module.finrank_pos
  have hd1r : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
  have hdpos : (0 : ℝ) < (dK K : ℝ) := by linarith
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  have hSraw : acS K r b v = ((16 * r * dK K * acH K b v : ℕ) : ℝ) := by
    rw [acS, pS]
  have hS608raw : 608 ≤ acS K r b v := by
    rw [hSraw]
    have h1 : 16 * 2 * 1 * 19 ≤ 16 * r * dK K * acH K b v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 16) hr2) hd1) h19
    have h2 : 608 ≤ 16 * r * dK K * acH K b v := by norm_num at h1 ⊢; exact h1
    exact_mod_cast h2
  have hSpos0 : 0 < acS K r b v := by
    rw [hSraw]
    exact_mod_cast (by positivity : (0 : ℕ) < 16 * r * dK K * acH K b v)
  have hRr : (2 : ℝ) ≤ (r : ℝ) ^ r := by
    have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have h3 : (r : ℝ) ≤ (r : ℝ) ^ r := by
      calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (r : ℝ) ^ r :=
            pow_le_pow_right₀ (by linarith only [hr2r] : (1 : ℝ) ≤ (r : ℝ)) (by omega : 1 ≤ r)
    linarith only [h2, h3]
  have h32 : (32 : ℝ) ≤ 32 ^ (r + 1) := by
    have h3 : (32 : ℝ) ^ 1 ≤ 32 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h3
  have hlogrd : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    have hexp : Real.exp 1 ≤ 2 * (r : ℝ) * (dK K : ℝ) := by
      have := Real.exp_one_lt_three
      nlinarith [hr2r, hd1r]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (r : ℝ) * (dK K : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp
  have hD1raw : 1 ≤ acD K σ := by
    have hDge : 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) *
        Real.log (2 * (r : ℝ) * (dK K : ℝ)) ≤ acD K σ :=
      (num_D_lower hr2 hd1 σ (fun j => sigma_ge H j)).1
    have hAB : (2 : ℝ) * 2 * (32 * 1) ≤ (2 * (r : ℝ) ^ r) * (32 ^ (r + 1) * (dK K : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRr (by norm_num))
        (mul_le_mul h32 hd1r (by norm_num) (by positivity)) (by norm_num) (by positivity)
    have hprod : (2 : ℝ) * 2 * (32 * 1) * 1 ≤ 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) *
        Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      simpa only [mul_assoc] using mul_le_mul hAB hlogrd (by norm_num) (by positivity)
    have h128 : (1 : ℝ) ≤ 2 * 2 * (32 * 1) * 1 := by norm_num
    linarith only [hDge, hprod, h128]
  -- ## converted facts
  have hSpos : 0 < SS := by rw [hSS]; exact hSpos0
  have hS608 : 608 ≤ SS := by rw [hSS]; exact hS608raw
  have hD1 : 1 ≤ DD := by rw [hDD]; exact hD1raw
  have hSne : SS ≠ 0 := ne_of_gt hSpos
  have hDn0 : (0 : ℝ) ≤ DD := by linarith only [hD1]
  have hDne : DD ≠ 0 := by linarith only [hD1]
  have hSn0 : (0 : ℝ) ≤ SS := le_of_lt hSpos
  have hTpp0 : 0 ≤ Tpp :=
    le_trans (by positivity : (0 : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ)) ht
  have hTst0 : 0 ≤ Tst := by
    have htp : Tp ≤ Tst := by linarith only [hsum, hTpp0]
    exact le_trans hTp htp
  have hHH0 : 0 ≤ HH := by rw [hHH]; positivity
  have hRRn : RR ≠ 0 := by rw [hRR]; positivity
  have h2Jn : (2 : ℝ) ^ J ≠ 0 := by positivity
  have hRRdn : RR * (dK K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < RR * (dK K : ℝ) := by rw [hRR]; positivity
    exact ne_of_gt this
  have hRR4 : 4 ≤ RR := by
    rw [hRR]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr2
  have hRR0 : 0 ≤ RR := by linarith only [hRR4]
  have hlog2 : Real.log 2 ≤ 0.7 := by
    have h := Real.log_two_lt_d9
    linarith only [h]
  -- ## Tst, height and Kummer bounds
  have hTst_le : Tst ≤ 11.75 * (r : ℝ) * DD := by
    have hfl : (pT r (dK K) σ : ℝ) ≤ 11.75 * (r : ℝ) * (pD r (dK K) σ) := by
      rw [pT]; exact Nat.floor_le (by positivity)
    have h1 : Tst ≤ 11.75 * (r : ℝ) * (pD r (dK K) σ) := le_trans hTst hfl
    rwa [show pD r (dK K) σ = DD from hDD.symm] at h1
  have hSSp : SS = ((16 * r * dK K * acH K b v : ℕ) : ℝ) := by rw [hSS]; exact hSraw
  have hfact : (dK K : ℝ) * HH * (11.75 * (r : ℝ) * DD) = 0.734375 * SS * DD := by
    rw [hHH, hSSp]
    push_cast
    ring
  have hDHH_le : DHH ≤ 0.735 * SS * DD := by
    have h1 : DHH ≤ (dK K : ℝ) * HH * (11.75 * (r : ℝ) * DD) := by
      rw [hDHH]
      exact mul_le_mul_of_nonneg_left hTst_le (by rw [hHH]; positivity)
    calc DHH ≤ (dK K : ℝ) * HH * (11.75 * (r : ℝ) * DD) := h1
      _ = 0.734375 * SS * DD := hfact
      _ ≤ 0.735 * SS * DD := by
        have h0 : (0:ℝ) ≤ SS * DD := mul_nonneg hSn0 hDn0
        calc (0.734375:ℝ) * SS * DD = 0.734375 * (SS * DD) := by ring
          _ ≤ 0.735 * (SS * DD) := mul_le_mul_of_nonneg_right (by norm_num) h0
          _ = 0.735 * SS * DD := by ring
  have hHTT_le : HTT ≤ 0.735 * SS * DD := by
    have h1 : HTT ≤ DHH := by
      have hdH : HH * Tst ≤ (dK K : ℝ) * (HH * Tst) := by
        calc HH * Tst = 1 * (HH * Tst) := by ring
          _ ≤ (dK K : ℝ) * (HH * Tst) :=
              mul_le_mul_of_nonneg_right hd1r (mul_nonneg hHH0 hTst0)
      calc HTT = HH * Tst := hHTT
        _ ≤ (dK K : ℝ) * (HH * Tst) := hdH
        _ = DHH := by rw [hDHH]; ring
    linarith [hDHH_le]
  have hhp_le : hP ≤ 0.85 * SS * DD := by rw [hhP, hSS, hDD]; exact H.hp12
  have hkum_le : kJJ ≤ 2.2 * SS * DD := by
    have hlogpos : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) :=
      Real.log_pos (by nlinarith [hr2r, hd1r])
    have hJle : (J : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      have h1 : (pI r (dK K) : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
        rw [pI]; exact Nat.floor_le (by positivity)
      calc (J : ℝ) ≤ (pI r (dK K) : ℝ) := by exact_mod_cast hJ
        _ ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := h1
    have hcoef : 0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ)) ≤ 2.2 := by
      rw [div_le_iff₀ hlogpos]; nlinarith only [hlogpos, hJle]
    have hsig : 0 ≤ ∏ j, σ j := by
      refine Finset.prod_nonneg (fun j _ => ?_)
      exact le_of_lt (H.hBH.2.2.2.2.1 j)
    have hDnn : 0 ≤ pD r (dK K) σ := by
      rw [pD]
      have h1 : (0:ℝ) ≤ 2 * (r:ℝ)^r := by positivity
      have h2 : (0:ℝ) ≤ (32 * (dK K:ℝ))^(r+1) := by positivity
      have h3 : (0:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K:ℝ)) := le_of_lt hlogpos
      have h4 : (0:ℝ) ≤ ((2 * (r:ℝ)^r) * (32 * (dK K:ℝ))^(r+1)) *
          Real.log (2 * (r:ℝ) * (dK K:ℝ)) := mul_nonneg (mul_nonneg h1 h2) h3
      exact mul_nonneg h4 hsig
    calc kJJ = kumJ K b v σ J := hkJJ.symm
      _ = 0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ)) * acS K r b v * acD K σ := by
          rw [kumJ]
      _ = (0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ))) * (acS K r b v * acD K σ) := by ring
      _ ≤ 2.2 * (acS K r b v * acD K σ) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (le_of_lt hSpos0) hDnn)
      _ = 2.2 * SS * DD := by rw [hSS, hDD]; ring
  -- ## V, u, q facts
  have hV0 : 0 ≤ VV := by rw [hVV]; positivity
  have hV2 : VV ≤ 2 * SS := by
    have hhs : sd / 2 ^ J ≤ 4 * SS := by rw [hsd, hSS]; exact hs
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    rw [hVV, div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ J)]
    have hmul : (sd / 2 ^ J) * 2 ^ J ≤ (4 * SS) * 2 ^ J :=
      mul_le_mul_of_nonneg_right hhs (le_of_lt h2J)
    have heq : (sd / 2 ^ J) * 2 ^ J = sd := div_mul_cancel₀ sd (ne_of_gt h2J)
    linarith only [hmul, heq]
  have huL_eq : uL * SS = Zl / 2 ^ J := by rw [huL]; field_simp
  have hqq_eq : qq * (dK K : ℝ) = 1 := by rw [hqq]; field_simp
  have hq2_eq : q2 * (RR * (dK K : ℝ)) = 1 := by rw [hq2]; field_simp
  have hqq1 : qq ≤ 1 := by rw [hqq, div_le_one hdpos]; exact hd1r
  have hq20 : 0 ≤ q2 := by rw [hq2]; positivity
  -- ## β : CC + ZZ + log 2 ≤ EE
  have hβ : CC + ZZ + Real.log 2 ≤ EE := by
    have hid : EE - (CC + ZZ) = (0.021 * RR - 0.078 * qq) * (SS * DD) +
        RR * (0.85 * SS * DD - hP) + 0.003 * RR * VV * DD := by
      rw [hEE, hCC, hZZ, hHTT, hDHH, hq2, hqq, huL, hVV, hRR]
      field_simp [hSne, hRRn, h2Jn, hdpos.ne', hRRdn]
      ring
    have h2 : 0 ≤ RR * (0.85 * SS * DD - hP) := by nlinarith only [hhp_le, hRR0]
    have h3 : 0 ≤ 0.003 * RR * VV * DD :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.003) hRR0) hV0) hDn0
    have h4 : Real.log 2 ≤ (0.021 * RR - 0.078 * qq) * (SS * DD) := by
      have hc : 0.006 ≤ 0.021 * RR - 0.078 * qq := by nlinarith only [hRR4, hqq1]
      have hSD : (608 : ℝ) ≤ SS * DD := by nlinarith only [hS608, hD1]
      have hprod : 0.006 * 608 ≤ (0.021 * RR - 0.078 * qq) * (SS * DD) := by
        nlinarith only [hc, hSD]
      linarith only [hprod, hlog2]
    linarith only [hid, h2, h3, h4]
  -- ## exponent identities
  have hAC : AA + CC = lnp φ p + (acH K b v : ℝ) * Tst + 0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
      1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ := by
    rw [hAA, hCC, hHTT, hqq, huL, hRR, hHH, hSS, hDD]
    field_simp [hSne, hRRn, h2Jn, hdpos.ne']
    ring
  have hAZ : AA - ZZ = lnp φ p - 2 ^ r * (Height.logHeight p +
      (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
      1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) := by
    rw [hAA, hZZ, hhP, hq2, hDHH, hVV, hkJJ, hRR, hHH, hSS, hDD, hsd]
  have hEEeq : Real.exp EE = Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst - 7.893 * acS K r b v * acD K σ +
      1.01 * ((‖l‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) := by
    rw [hEE, hRR, hHH, hSS, hDD, hkJJ, hZl, hsd]
  -- ## the three estimates
  have h13 : ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ ≤ Real.exp (AA + CC) := by
    rw [hAC]
    exact est21_l H J hJ μ Tst hTst Tp Tpp hTp hsum l hvan t0 t ht m hm
  have htTst : ((t0 + ∑ mm, t mm : ℕ) : ℝ) ≤ Tst := by linarith only [ht, hsum, hTp]
  have h15 : Real.exp (AA - ZZ) ≤ ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
    rw [hAZ]
    exact est17 H J μ Tst hTst t0 t htTst s hg
  have hB2 : ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ ≤
      2 * ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ :=
    (est_f_ge_half_g H J hJ μ Tst hTst t0 t htTst s).2 hs
  have hf2 : Real.exp (AA - ZZ) / 2 ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
    linarith only [h15, hB2]
  have hexp : Real.exp (AA - ZZ - Real.log 2) ≤ ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
    have h2exp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have he : Real.exp (AA - ZZ - Real.log 2) = Real.exp (AA - ZZ) / 2 := by
      rw [Real.exp_sub, h2exp]
    rw [he]; exact hf2
  calc ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
      ≤ Real.exp (AA + CC) := h13
    _ = Real.exp EE * Real.exp (AA + CC - EE) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp EE * Real.exp (AA - ZZ - Real.log 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hβ])) (Real.exp_nonneg EE)
    _ ≤ Real.exp EE * ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg EE)
    _ = ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ * Real.exp EE := by ring
    _ = ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ *
        Real.exp (2 ^ r * ((dK K : ℝ) * (acH K b v : ℝ) * Tst - 7.893 * acS K r b v * acD K σ +
          1.01 * ((‖l‖ / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * acD K σ + kumJ K b v σ J)) := by
        rw [hEEeq]

end Work.BW

end

/- SOURCE: Submission.Work.BW.differentiable_fAt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Each coordinate of the curve point `ptC ℓ z` is an entire function of `z`. -/
private lemma bwLocal488_differentiable_ptC_apply {r : ℕ} (ℓ : Fin r → ℂ) (n : Fin (r + 1)) :
    Differentiable ℂ (fun z => ptC ℓ z n) := by
  refine Fin.cases ?_ ?_ n
  · show Differentiable ℂ (fun z : ℂ => z)
    exact differentiable_id
  · intro i
    show Differentiable ℂ (fun z : ℂ => Complex.exp (z * ℓ i))
    exact Complex.differentiable_exp.comp (differentiable_id.mul_const (ℓ i))

/-- The curve evaluation `z ↦ P(z, e^{zℓ₁}, …)` is entire (a finite sum of `z^k e^{zλ}`). -/
theorem differentiable_fAt {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    Differentiable ℂ (fAt ℓ P) := by
  change Differentiable ℂ (fun z => MvPolynomial.eval (ptC ℓ z) P)
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    have h : (fun z => MvPolynomial.eval (ptC ℓ z) (p + q))
        = (fun z => MvPolynomial.eval (ptC ℓ z) p)
          + (fun z => MvPolynomial.eval (ptC ℓ z) q) := by
      funext z; simp [MvPolynomial.eval_add]
    rw [h]; exact hp.add hq
  | mul_X p n hp =>
    have h : (fun z => MvPolynomial.eval (ptC ℓ z) (p * MvPolynomial.X n))
        = (fun z => MvPolynomial.eval (ptC ℓ z) p)
          * (fun z => ptC ℓ z n) := by
      funext z; simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [h]; exact hp.mul (bwLocal488_differentiable_ptC_apply ℓ n)

end Work.BW

end

/- SOURCE: Submission.Work.BW.halfJ_pos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

private lemma bwLocal489_pxi_pos' (r : ℕ) (hr : 2 ≤ r) : 0 < pxi r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [pxi]
  rw [sub_pos, div_lt_one hr0]
  linarith

private lemma bwLocal489_pxi_le_one' (r : ℕ) (hr : 2 ≤ r) : pxi r ≤ 1 := by
  simp only [pxi]
  have : (0 : ℝ) ≤ 0.536 / (r : ℝ) := by positivity
  linarith

/-- BW §19 outer-circle (𝒥) numerics, *positive/coefficient* half of `half_num_J`: under
`half_num_J`'s hypotheses the bracket `2^r( d·h·Ξ^{J+1}T₀ + 1.087S₀D + 1.008((7.2X/2^r + 2Ξ^{-J}S₀)/2^J)D + (0.044J/log 2rd)S₀D )`
is at most `2^r S₀ D (12.43 ξ^{r-1} − 0.105)`. Route: bound the first term by `0.735ξ^{r-1+rJ}S₀D`
(from `dhT₀ ≤ 0.735S₀D` and `ξ^{r+rJ} ≤ ξ^{r-1+rJ}`), the third by `5.646(2Ξ)^{-J}S₀D` (from
`X ≤ 2^{r-1}Ξ^{-J}S₀`), then apply the first conjunct of `num19_half` with `q = 0`. -/
theorem halfJ_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)))
    {ξ Ξ S₀ Dm T₀ hh : ℝ} {X : ℕ}
    (hξ : ξ = pxi r) (hΞ : Ξ = ξ ^ r)
    (hS608 : 608 ≤ S₀) (hDpos : 0 < Dm) (hT0nn : 0 ≤ T₀) (hh19 : 19 ≤ hh)
    (hDlow : 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) ≤ Dm)
    (hT3 : (d:ℝ) * hh * T₀ ≤ 0.735 * S₀ * Dm)
    (hXle : (X:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀) :
    2^r * ((d:ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
        1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm)
      ≤ 2^r * S₀ * Dm * (12.43 * ξ^(r-1) - 0.105) := by
  have hr1 : 1 ≤ r := by omega
  have hpxi_pos : 0 < pxi r := bwLocal489_pxi_pos' r hr
  have hxi_pos : 0 < ξ := by rw [hξ]; exact hpxi_pos
  have hxi0 : 0 ≤ ξ := le_of_lt hxi_pos
  have hxi1 : ξ ≤ 1 := by rw [hξ]; exact bwLocal489_pxi_le_one' r hr
  have hΞpos : 0 < Ξ := by rw [hΞ]; exact pow_pos hxi_pos r
  have hS0 : 0 ≤ S₀ := by linarith
  have hD0 : 0 ≤ Dm := le_of_lt hDpos
  have hLpos : 0 < Real.log (2*(r:ℝ)*(d:ℝ)) := by
    have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hrd : (2:ℝ) ≤ (r:ℝ)*(d:ℝ) := by
      calc (2:ℝ) = 2*1 := by norm_num
        _ ≤ (r:ℝ)*(d:ℝ) := mul_le_mul hrR hdR (by norm_num) (by linarith)
    exact Real.log_pos (by linarith)
  -- clearing `2^r`
  have h2p : (2:ℝ)^(r-1) * 2 = 2^r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr1]
    rw [pow_succ]
  -- ---------- term 1 ----------
  have hA1 : (d:ℝ) * hh * (Ξ^(J+1) * T₀) ≤ 0.735 * ξ^(r-1+r*J) * S₀ * Dm := by
    have hexp : Ξ^(J+1) ≤ ξ^(r-1+r*J) := by
      have hle : r - 1 + r*J ≤ r*(J+1) := by
        rw [Nat.mul_succ]; omega
      rw [hΞ, ← pow_mul]
      exact pow_le_pow_of_le_one hxi0 hxi1 hle
    have hmul := mul_le_mul hT3 hexp (pow_nonneg (le_of_lt hΞpos) (J+1))
      (mul_nonneg (mul_nonneg (by norm_num) hS0) hD0)
    have e1 : (d:ℝ) * hh * (Ξ^(J+1) * T₀) = ((d:ℝ)*hh*T₀) * Ξ^(J+1) := by ring
    have e2 : 0.735 * ξ^(r-1+r*J) * S₀ * Dm = (0.735 * S₀ * Dm) * ξ^(r-1+r*J) := by ring
    rw [e1, e2]; exact hmul
  -- ---------- term 3 ----------
  have hA3 : 1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm
      ≤ 5.646 * (2*ξ^r)⁻¹^J * S₀ * Dm := by
    have hP0 : 0 ≤ (Ξ⁻¹)^J := pow_nonneg (le_of_lt (inv_pos.mpr hΞpos)) J
    have hXb : 7.2 * (X:ℝ) / 2^r ≤ 3.6 * (Ξ⁻¹)^J * S₀ := by
      have h1 : 7.2 * (X:ℝ) / 2^r ≤ 7.2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) / 2^r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXle (by norm_num)) (by positivity)
      have h2 : 7.2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) / 2^r = 3.6 * (Ξ⁻¹)^J * S₀ := by
        rw [← h2p,
          div_eq_iff (ne_of_gt (mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) (r-1)) (by norm_num)))]
        ring
      linarith [h1, h2]
    have hnum : 7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀ ≤ 5.6 * (Ξ⁻¹)^J * S₀ := by linarith [hXb]
    have hdiv : (7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / (2:ℝ)^J
        ≤ 5.6 * (Ξ⁻¹)^J * S₀ / (2:ℝ)^J :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hP2 : (Ξ⁻¹)^J / (2:ℝ)^J = (2*ξ^r)⁻¹^J := by
      rw [← div_pow]
      congr 1
      rw [hΞ, mul_inv_rev, div_eq_mul_inv]
    have hstep1 : 1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / (2:ℝ)^J) * Dm
        ≤ 1.008 * (5.6 * (Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm := by
      apply mul_le_mul_of_nonneg_right _ hD0
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    have hstep2 : 1.008 * (5.6 * (Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm
        = 5.6448 * ((Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm := by ring_nf
    have hstep3 : 5.6448 * ((Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm
        ≤ 5.646 * (2*ξ^r)⁻¹^J * S₀ * Dm := by
      rw [← hP2]
      have e2 : 5.646 * ((Ξ⁻¹)^J / (2:ℝ)^J) * S₀ * Dm
          = 5.646 * ((Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm := by ring_nf
      rw [e2]
      have hR : 0 ≤ ((Ξ⁻¹)^J * S₀ / (2:ℝ)^J) * Dm :=
        mul_nonneg (div_nonneg (mul_nonneg hP0 hS0) (by positivity)) hD0
      nlinarith [hR]
    linarith [hstep1, hstep2, hstep3]
  -- ---------- num19_half ----------
  have hq1 : (0:ℝ) ≤ (2 * pxi r ^ r)⁻¹ ^ J / r :=
    div_nonneg
      (pow_nonneg (inv_nonneg.mpr (le_of_lt (mul_pos (by norm_num) (pow_pos hpxi_pos r)))) J)
      (by positivity)
  have hq2 : (0:ℝ) ≤ (pxi r ^ r)⁻¹ ^ J /
      (2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ))) :=
    div_nonneg
      (pow_nonneg (inv_nonneg.mpr (le_of_lt (pow_pos hpxi_pos r))) J)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by positivity) r))
          (by positivity)) (by positivity)) (le_of_lt hLpos))
  have h19 := (num19_half hr hd J hJ 0 (le_refl (0:ℝ)) hq1 hq2).1
  rw [← hξ] at h19
  have hEb : 0.735 * ξ ^ (r-1+r*J) + 1.087 + 5.646 * (2*ξ^r)⁻¹^J +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) ≤ 12.43 * ξ ^ (r-1) - 0.105 := by linarith
  have hE := mul_le_mul_of_nonneg_left hEb (mul_nonneg hS0 hD0)
  have hAe : S₀ * Dm * (0.735 * ξ ^ (r-1+r*J) + 1.087 + 5.646 * (2*ξ^r)⁻¹^J +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)))
      = 0.735 * ξ ^ (r-1+r*J) * S₀ * Dm + 1.087 * S₀ * Dm +
        5.646 * (2*ξ^r)⁻¹^J * S₀ * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm := by ring_nf
  have hA : ((d:ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
        1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm)
      ≤ S₀ * Dm * (12.43 * ξ^(r-1) - 0.105) := by
    linarith [hA1, hA3, hAe, hE]
  calc 2^r * ((d:ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
        1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm)
      ≤ 2^r * (S₀ * Dm * (12.43 * ξ^(r-1) - 0.105)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 2^r * S₀ * Dm * (12.43 * ξ^(r-1) - 0.105) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.half_num_J -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

namespace Work.BW

/-! ## Local numeric helpers for the outer-circle (𝒥) half-integer step, level `J`

`ξ = pxi r = 1 - 0.536/r ∈ (0,1)`, and the two crude bounds on `log 7.2` used below. -/

/-- BW §19 outer-circle (𝒥) numerics, negative side: the `(2S'+1)`-type factor minus the
`log`/`3(T'+1)` losses exceeds `2^r S₀ D (12.43ξ^{r-1} − 0.105)`.  `X > 2^{r-1}Ξ^{-J}S₀ - 1` and
`T'+1 > (1−ξ)ξ^{r-1}Ξ^JT₀` (the floors), and the `J`-dependence cancels because
`Ξ^{-J}Ξ^{J} = 1`; then `(1−ξ)T₀ ≥ 6.297D` with `24.86 ≤ 2·6.297·log 7.2` (`num_blaschke_eta`)
gives the leading `12.43ξ^{r-1}`, while `T'_ideal ≤ 6.3D` and `D ≥ 1` absorb the corrections
(`log(7.2X/δ) ≤ log 2` by `δ ≥ 3.6X`). -/
private lemma bwLocal490_hj_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlt : (0.536:ℝ)/(r:ℝ) < 1 := by rw [div_lt_one hr0]; linarith
  simp only [pxi]; linarith

private lemma bwLocal490_hj_pxi_lt_one {r : ℕ} (hr : 2 ≤ r) : pxi r < 1 := by
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlt : (0:ℝ) < 0.536/(r:ℝ) := div_pos (by norm_num) hr0
  simp only [pxi]; linarith

private lemma bwLocal490_hj_pxi_le_one (r : ℕ) : pxi r ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; norm_num [pxi]
  · have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast h
    have : (0:ℝ) < 0.536/(r:ℝ) := div_pos (by norm_num) hr0
    simp only [pxi]; linarith

private lemma bwLocal490_hj_log72_le_three : Real.log 7.2 ≤ 3 := by
  have h1 : Real.log 7.2 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    linarith [Real.exp_one_gt_two]
  linarith

private lemma bwLocal490_hj_log2_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
  linarith [Real.exp_one_gt_two]

private lemma bwLocal490_hj_log4_ge_one : (1:ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]
  linarith [Real.exp_one_lt_three]

private theorem bwLocal490_halfJ_neg_self {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    {ξ Ξ S₀ Dm T₀ δ : ℝ} {X Tp : ℕ}
    (hξ : ξ = pxi r) (hΞ : Ξ = ξ ^ r)
    (hS608 : 608 ≤ S₀) (hDpos : 0 < Dm) (hT0nn : 0 ≤ T₀)
    (hDlow : 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) ≤ Dm)
    (hT1 : 6.297 * Dm ≤ (1-ξ) * T₀) (hT2 : (1-ξ) * T₀ ≤ 6.3 * Dm)
    (hXle : (X:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀)
    (hXlt : 2^(r-1) * (Ξ⁻¹)^J * S₀ < (X:ℝ) + 1)
    (hTple : (Tp:ℝ) ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
    (hTplt : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) < (Tp:ℝ) + 1)
    (hδgen : 3.6 * (X:ℝ) ≤ δ) (hδpos : 0 < δ) :
    2^r * S₀ * Dm * (12.43 * ξ^(r-1) - 0.105) <
      (2 * (X:ℝ) + 1) * ((Tp:ℝ) + 1) * Real.log 7.2 - 3 * ((Tp:ℝ) + 1)
        - Real.log (7.2 * (X:ℝ) / δ) - Real.log 2 := by
  have hr1 : 1 ≤ r := by omega
  have hξpos : 0 < ξ := by rw [hξ]; exact bwLocal490_hj_pxi_pos hr
  have hξnonneg : 0 ≤ ξ := le_of_lt hξpos
  have hξle1 : ξ ≤ 1 := by rw [hξ]; exact bwLocal490_hj_pxi_le_one r
  have hξlt1 : ξ < 1 := by rw [hξ]; exact bwLocal490_hj_pxi_lt_one hr
  have h1mξ : 0 < 1 - ξ := by linarith
  have hΞpos : 0 < Ξ := by rw [hΞ]; exact pow_pos hξpos r
  have hΞnonneg : 0 ≤ Ξ := le_of_lt hΞpos
  have hΞle1 : Ξ ≤ 1 := by rw [hΞ]; exact pow_le_one₀ hξnonneg hξle1
  have hSpos : 0 < S₀ := by linarith
  have hSnonneg : 0 ≤ S₀ := le_of_lt hSpos
  have hlog72pos : 0 < Real.log 7.2 := Real.log_pos (by norm_num)
  have hlog72le3 : Real.log 7.2 ≤ 3 := bwLocal490_hj_log72_le_three
  -- Tid bookkeeping
  have hTid_nn : 0 ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) :=
    mul_nonneg (mul_nonneg (le_of_lt h1mξ) (pow_nonneg hξnonneg _))
      (mul_nonneg (pow_nonneg hΞnonneg _) hT0nn)
  have hTid_le : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) ≤ 6.3 * Dm := by
    have hξpow : ξ^(r-1) ≤ 1 := pow_le_one₀ hξnonneg hξle1
    have hΞpow : Ξ^J ≤ 1 := pow_le_one₀ hΞnonneg hΞle1
    have hstep : ξ^(r-1) * (Ξ^J * T₀) ≤ T₀ := by
      have h1 := mul_le_mul_of_nonneg_right hΞpow hT0nn
      have h2 := mul_le_mul_of_nonneg_right hξpow (mul_nonneg (pow_nonneg hΞnonneg J) hT0nn)
      linarith [h1, h2]
    have h2 : (1-ξ) * (ξ^(r-1) * (Ξ^J * T₀)) ≤ (1-ξ) * T₀ :=
      mul_le_mul_of_nonneg_left hstep (le_of_lt h1mξ)
    calc (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) = (1-ξ) * (ξ^(r-1) * (Ξ^J * T₀)) := by ring
      _ ≤ (1-ξ) * T₀ := h2
      _ ≤ 6.3 * Dm := hT2
  have hTr1_gt : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) < (Tp:ℝ) + 1 := hTplt
  have hTr1_le : (Tp:ℝ) + 1 ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) + 1 := by linarith [hTple]
  have hTr1_nn : 0 ≤ (Tp:ℝ) + 1 := by positivity
  -- positivity of X
  have hΞinv1 : 1 ≤ Ξ⁻¹ := (one_le_inv₀ hΞpos).mpr hΞle1
  have hΞinvJ : 1 ≤ (Ξ⁻¹)^J := one_le_pow₀ hΞinv1
  have h2r1 : (1:ℝ) ≤ 2^(r-1) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hXid : 608 ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀ := by
    have h1 : (1:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J := by
      have h := mul_le_mul h2r1 hΞinvJ (by norm_num) (by positivity)
      simpa using h
    have h2 : (1:ℝ) * 608 ≤ (2^(r-1) * (Ξ⁻¹)^J) * S₀ :=
      mul_le_mul h1 hS608 (by norm_num) (by positivity)
    linarith [h2]
  have hXpos : 0 < (X:ℝ) := by linarith [hXlt, hXid]
  have hXnonneg : 0 ≤ (X:ℝ) := le_of_lt hXpos
  have hXr_ge : 2^(r-1) * (Ξ⁻¹)^J * S₀ - 1 ≤ (X:ℝ) := by linarith [hXlt]
  -- floor step: 2 log 7.2 ((X_ideal - 1) T'_ideal) <= 2 X (Tp+1) log 7.2
  have hA : 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀ - 1) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)))
      ≤ 2 * (X:ℝ) * ((Tp:ℝ) + 1) * Real.log 7.2 := by
    have h1 : (2^(r-1) * (Ξ⁻¹)^J * S₀ - 1) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
        ≤ (X:ℝ) * ((Tp:ℝ) + 1) :=
      mul_le_mul hXr_ge (le_of_lt hTplt) hTid_nn hXnonneg
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * Real.log 7.2)
    linarith [h2]
  -- the ideal product identity
  have hcan : (Ξ⁻¹)^J * Ξ^J = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hΞpos), one_pow]
  have hXidTid : (2^(r-1) * (Ξ⁻¹)^J * S₀) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
      = 2^(r-1) * S₀ * ((1-ξ) * (ξ^(r-1) * T₀)) := by
    rw [show (2^(r-1) * (Ξ⁻¹)^J * S₀) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
        = (2^(r-1) * S₀ * ((1-ξ) * (ξ^(r-1) * T₀))) * ((Ξ⁻¹)^J * Ξ^J) by ring, hcan, mul_one]
  have hpow2 : (2:ℝ) * 2^(r-1) = 2^r := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr1]
  -- the main lower bound
  have hlogge : 12.43 ≤ 6.297 * Real.log 7.2 := by
    have h := (num_blaschke_eta 608 (le_refl 608) 0).2.2.2.2
    linarith
  have hB : 2^r * S₀ * Dm * (12.43 * ξ^(r-1))
      ≤ 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))) := by
    have hfac : (0:ℝ) ≤ 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) := by positivity
    have hstep : 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) * (6.297 * Dm)
        ≤ 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) * ((1-ξ) * T₀) :=
      mul_le_mul_of_nonneg_left hT1 hfac
    have hval : 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) * (6.297 * Dm)
        = 2^r * S₀ * Dm * ξ^(r-1) * (6.297 * Real.log 7.2) := by
      rw [← hpow2]; ring
    calc 2^r * S₀ * Dm * (12.43 * ξ^(r-1))
        ≤ 2^r * S₀ * Dm * ξ^(r-1) * (6.297 * Real.log 7.2) := by
          have h := mul_le_mul_of_nonneg_left hlogge (by positivity : (0:ℝ) ≤ 2^r * S₀ * Dm * ξ^(r-1))
          linarith [h]
      _ = 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) * (6.297 * Dm) := hval.symm
      _ ≤ 2 * Real.log 7.2 * 2^(r-1) * S₀ * ξ^(r-1) * ((1-ξ) * T₀) := hstep
      _ = 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))) := by
          rw [hXidTid]; ring
  have hid : 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀ - 1) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)))
      = 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)))
        - 2 * Real.log 7.2 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)) := by ring
  have hmid : 2 * Real.log 7.2 * ((2^(r-1) * (Ξ⁻¹)^J * S₀ - 1) * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)))
      ≥ 2^r * S₀ * Dm * (12.43 * ξ^(r-1)) - 2 * Real.log 7.2 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)) := by
    linarith [hid, hB]
  have s2 : 2 * Real.log 7.2 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)) ≤ 6 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)) := by
    have h := mul_le_mul_of_nonneg_right hlog72le3 hTid_nn
    linarith [h]
  have s3 : 6 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀)) ≤ 6 * (6.3 * Dm) := by linarith [hTid_le]
  have s4 : ((Tp:ℝ) + 1) * (Real.log 7.2 - 3) ≥ -3 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀) + 1) := by
    have h1 : ((Tp:ℝ) + 1) * (Real.log 7.2 - 3)
        = ((Tp:ℝ) + 1) * Real.log 7.2 - 3 * ((Tp:ℝ) + 1) := by ring
    have h2 : 0 ≤ ((Tp:ℝ) + 1) * Real.log 7.2 := mul_nonneg hTr1_nn (le_of_lt hlog72pos)
    linarith [h1, h2, hTr1_le]
  have hF : Real.log (7.2 * (X:ℝ) / δ) ≤ Real.log 2 := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδpos]
    linarith [hδgen]
  -- the Kummer-free conclusion
  have hkey : 2^r * S₀ * Dm * (12.43 * ξ^(r-1) - 0.105) <
      2 * (X:ℝ) * ((Tp:ℝ) + 1) * Real.log 7.2 + ((Tp:ℝ) + 1) * (Real.log 7.2 - 3)
        - Real.log (7.2 * (X:ℝ) / δ) - Real.log 2 := by
    have hQ : 2^r * S₀ * Dm * (12.43 * ξ^(r-1) - 0.105)
        = 2^r * S₀ * Dm * (12.43 * ξ^(r-1)) - 0.105 * (2^r * S₀ * Dm) := by ring
    have hDm1 : 1 ≤ Dm := by
      have hr4 : (4:ℝ) ≤ (r:ℝ)^r := by
        have h1 : (2:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) 2
        have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) hr
        norm_num at h1
        linarith
      have h32 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
        have h1 : (32:ℝ)^3 ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1
        linarith
      have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hlog4 : (1:ℝ) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
        have h4 : (4:ℝ) ≤ 2*(r:ℝ)*(d:ℝ) := by
          have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
          nlinarith
        exact le_trans bwLocal490_hj_log4_ge_one (Real.log_le_log (by norm_num) h4)
      have hone : (1:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) := by
        have hA : (1:ℝ) ≤ 2 * (r:ℝ)^r := by linarith
        have hB : (1:ℝ) ≤ (32:ℝ)^(r+1) := by linarith
        have hC : (1:ℝ) ≤ (d:ℝ) := hd1
        have hD : (1:ℝ) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := hlog4
        have hAB : (1:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) := by
          have h := mul_le_mul hA hB (by norm_num) (by positivity)
          linarith [h]
        have hABC : (1:ℝ) ≤ 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) := by
          have h := mul_le_mul hAB hC (by norm_num) (by positivity)
          linarith [h]
        have h := mul_le_mul hABC hD (by norm_num) (by positivity)
        linarith [h]
      linarith [hDlow, hone]
    have hG : 56.7 * Dm + 3 + 2 * Real.log 2 < 0.105 * 2^r * S₀ * Dm := by
      have h2r : (4:ℝ) ≤ 2^r := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
        norm_num at h
        exact h
      have h255 : (255.36:ℝ) * Dm ≤ 0.105 * 2^r * S₀ * Dm := by
        have hprod : (2432:ℝ) ≤ 2^r * S₀ := by
          have h := mul_le_mul h2r hS608 (by norm_num) (by positivity)
          norm_num at h
          linarith [h]
        have h := mul_le_mul_of_nonneg_right hprod (le_of_lt hDpos)
        nlinarith [h]
      have h2log2 : 2 * Real.log 2 ≤ 2 := by linarith [bwLocal490_hj_log2_le_one]
      nlinarith [h255, hDm1, h2log2]
    have s5 : -3 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀) + 1) ≥ -(18.9 * Dm + 3) := by
      linarith [hTid_le]
    have hstepA : 2^r * S₀ * Dm * (12.43 * ξ^(r-1))
          - 2 * Real.log 7.2 * ((1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
        ≤ 2 * (X:ℝ) * ((Tp:ℝ) + 1) * Real.log 7.2 := by
      linarith [hA, hmid]
    have hstepB : 2^r * S₀ * Dm * (12.43 * ξ^(r-1)) - (56.7 * Dm + 3 + 2 * Real.log 2)
        ≤ 2 * (X:ℝ) * ((Tp:ℝ) + 1) * Real.log 7.2 + ((Tp:ℝ) + 1) * (Real.log 7.2 - 3)
          - Real.log (7.2 * (X:ℝ) / δ) - Real.log 2 := by
      linarith [hstepA, s2, s3, s4, s5, hF]
    linarith [hstepB, hQ, hG]
  have hsub : (2 * (X:ℝ) + 1) * ((Tp:ℝ) + 1) * Real.log 7.2 - 3 * ((Tp:ℝ) + 1)
      = 2 * (X:ℝ) * ((Tp:ℝ) + 1) * Real.log 7.2 + ((Tp:ℝ) + 1) * (Real.log 7.2 - 3) := by ring
  linarith [hkey, hsub]
/-- BW §19, outer-circle (𝒥) numerics for the half-integer step: with `S' ≥ 2^{r-1}ξ^{-rJ}S₀-1`, `T' = [(1−ξ)ξ^{r-1}ξ^{rJ}T₀]`, `R = 7.2S'`, `δ ≥ R/2`, `D ≥ 2r^r32^{r+1}d log(2rd)` and `J ≤ 50 log(2rd)`, the numerics of p. 53–56 give the 𝒥-contradiction. Uses `num19_half`. -/
theorem half_num_J {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)))
    {ξ Ξ S₀ Dm T₀ hh δ : ℝ} {X Tp : ℕ}
    (hξ : ξ = pxi r) (hΞ : Ξ = ξ ^ r)
    (hS608 : 608 ≤ S₀) (hDpos : 0 < Dm) (hT0nn : 0 ≤ T₀) (hh19 : 19 ≤ hh)
    (hDlow : 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) ≤ Dm)
    (hT1 : 6.297 * Dm ≤ (1-ξ) * T₀) (hT2 : (1-ξ) * T₀ ≤ 6.3 * Dm)
    (hT3 : (d:ℝ) * hh * T₀ ≤ 0.735 * S₀ * Dm)
    (hξS : (1-ξ) * S₀ = 8.576 * (d:ℝ) * hh)
    (hXle : (X:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀)
    (hXlt : 2^(r-1) * (Ξ⁻¹)^J * S₀ < (X:ℝ) + 1)
    (hTple : (Tp:ℝ) ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
    (hTplt : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) < (Tp:ℝ) + 1)
    (hδgen : 3.6 * (X:ℝ) ≤ δ) (hδpos : 0 < δ) :
    Real.log (7.2 * (X:ℝ) / δ) + 2^r * ((d:ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
        1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm)
      - ((2 * (X:ℝ) + 1) * ((Tp:ℝ) + 1) * Real.log 7.2 - 3 * ((Tp:ℝ) + 1))
      < -Real.log 2 := by
  -- positive bracket ≤ `2^r S₀ D (12.43ξ^{r-1} − 0.105)` (this is `num19_half`, term by term)
  have hpos := halfJ_pos hr hd J hJ hξ hΞ hS608 hDpos hT0nn hh19 hDlow hT3 hXle
  -- the (floored) negative term beats the same quantity
  have hneg := bwLocal490_halfJ_neg_self (d := d) hr hd J hξ hΞ hS608 hDpos hT0nn hDlow hT1 hT2 hXle hXlt
    hTple hTplt hδgen hδpos
  linarith [hpos, hneg]

end Work.BW

end

/- SOURCE: Submission.Work.BW.half_num_I -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

namespace Work.BW

/-! ### Elementary numeric helpers -/

private lemma bwLocal491_exp_neg_536_ge_I : (0.5847 : ℝ) ≤ Real.exp (-0.536) := by
  have h := Real.exp_bound (x := (-0.536:ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

private lemma bwLocal491_log608_le_I : Real.log 608 ≤ 6.5 := by
  have h1 : Real.log 608 = 9 * Real.log 2 + Real.log (19/16) := by
    have h512 : (608:ℝ) = 512*(19/16) := by norm_num
    rw [h512, Real.log_mul (by norm_num) (by norm_num),
      show (512:ℝ) = 2^9 by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log (19/16) ≤ 19/16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith [Real.log_two_lt_d9, h1, h2]

private lemma bwLocal491_log_le_lin_I (x : ℝ) (hx : 608 ≤ x) : Real.log x ≤ 5.5 + x/608 := by
  have hx0 : 0 < x / 608 := by positivity
  have hprod : x = 608 * (x / 608) := by field_simp
  rw [hprod, Real.log_mul (by norm_num) (ne_of_gt hx0)]
  have hdiv : Real.log (x / 608) ≤ x / 608 - 1 := Real.log_le_sub_one_of_pos hx0
  have h608 := bwLocal491_log608_le_I
  linarith

private lemma bwLocal491_log_two_le_I : Real.log 2 ≤ 0.6932 := by linarith [Real.log_two_lt_d9]

private lemma bwLocal491_log_eight_le_I : Real.log 8 ≤ 2.0795 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9, h]

private lemma bwLocal491_c0_eq_I : (2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2 = 27/(8*Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma bwLocal491_c0_nonneg_I : (0:ℝ) ≤ Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) := by
  apply Real.log_nonneg
  rw [bwLocal491_c0_eq_I, le_div_iff₀ (by positivity)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith

private lemma bwLocal491_c0_le_I : Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) ≤ 0.1 := by
  rw [bwLocal491_c0_eq_I]
  have h1 : Real.log (27/(8*Real.pi)) ≤ 27/(8*Real.pi) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have h2 : 27/(8*Real.pi) ≤ 1.075 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma bwLocal491_pxi_pos_I {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have h1 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have h3 : (0:ℝ) < (r:ℝ) := by linarith
  simp only [pxi]
  rw [sub_pos, div_lt_one h3]; linarith

private lemma bwLocal491_pxi_le_one_I (r : ℕ) : pxi r ≤ 1 := by
  have : (0:ℝ) ≤ 0.536 / (r:ℝ) := by positivity
  simp only [pxi]; linarith

private lemma bwLocal491_r_le_two_pow (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  have h : n ≤ 2^n := le_of_lt (Nat.lt_two_pow_self (n := n))
  calc (n:ℝ) ≤ ((2^n : ℕ) : ℝ) := by exact_mod_cast h
    _ = (2:ℝ)^n := by push_cast; ring

/-- BW §19, inner-circle (ℐ) numerics for the half-integer step: same setup as `half_num_J`, plus the non-degeneracy term `q = ξ^{-rJ}/D` with `q ≤ (2ξ^r)^{-J}/r` and `q ≤ ξ^{-rJ}/(2r^r32^{r+1}d log(2rd))`, the Taylor-sum inequality of p. 55–56. Uses `num19_half`. -/
theorem half_num_I {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)))
    {ξ Ξ S₀ Dm T₀ hh q : ℝ} {X Tp : ℕ}
    (hξ : ξ = pxi r) (hΞ : Ξ = ξ ^ r)
    (hS608 : 608 ≤ S₀) (hDpos : 0 < Dm) (hT0nn : 0 ≤ T₀) (hh19 : 19 ≤ hh)
    (hDlow : 2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ)) ≤ Dm)
    (hT1 : 6.297 * Dm ≤ (1-ξ) * T₀) (hT2 : (1-ξ) * T₀ ≤ 6.3 * Dm)
    (hT3 : (d:ℝ) * hh * T₀ ≤ 0.735 * S₀ * Dm)
    (hq : q = (Ξ⁻¹)^J / Dm) (hq0 : 0 ≤ q)
    (hq1 : q ≤ (2*Ξ)⁻¹^J / (r:ℝ))
    (hq2 : q ≤ (Ξ⁻¹)^J / (2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ))))
    (hXle : (X:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀)
    (hXlt : 2^(r-1) * (Ξ⁻¹)^J * S₀ < (X:ℝ) + 1)
    (hTple : (Tp:ℝ) ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀))
    (hTplt : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) < (Tp:ℝ) + 1) :
    Real.log ((2*(X:ℝ)+1) * ((Tp:ℝ) + 1)) + Real.log 2 +
      2^r * ((d:ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) - 7.893 * S₀ * Dm +
        1.01 * (2.5 * (Ξ⁻¹)^J * S₀ / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(d:ℝ)) * S₀ * Dm)
      + ((Tp:ℝ) + 1) * (2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) + 2 * Real.log (2^(r-1) * (Ξ⁻¹)^J * S₀)
          + Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + 3)
      < -Real.log 2 := by
  subst hξ
  subst hΞ
  set ξ : ℝ := pxi r with hξdef
  set Ξ : ℝ := ξ ^ r with hΞdef
  set L : ℝ := Real.log (2*(r:ℝ)*(d:ℝ)) with hLdef
  set k : ℝ := (Ξ⁻¹) ^ J with hkdef
  set A : ℝ := 2^(r-1) * k * S₀ with hAdef
  set x : ℝ := ξ ^ (r-1) with hxdef
  set R1 : ℝ := ((r-1:ℕ):ℝ) with hR1def
  set c₀ : ℝ := Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) with hc0def
  set C : ℝ := 2*A + 2*Real.log A + c₀ + 3 with hCdef
  set β : ℝ := 6.3*Dm*(x*Ξ^J) with hβdef
  set Z : ℝ := 2^r*S₀*Dm with hZdef
  set Zx : ℝ := 2^r*S₀*Dm*x with hZxdef
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hr1 : 1 ≤ r := by omega
  have hZnn : 0 ≤ Z := by rw [hZdef]; positivity
  have hξpos : 0 < ξ := by rw [hξdef]; exact bwLocal491_pxi_pos_I hr
  have hξle1 : ξ ≤ 1 := by rw [hξdef]; exact bwLocal491_pxi_le_one_I r
  have hξnn : 0 ≤ ξ := le_of_lt hξpos
  have hΞpos : 0 < Ξ := by rw [hΞdef]; positivity
  have hΞle1 : Ξ ≤ 1 := by rw [hΞdef]; exact pow_le_one₀ (le_of_lt hξpos) hξle1
  have hΞnn : 0 ≤ Ξ := le_of_lt hΞpos
  have hxlo : 0.5847 ≤ x := by
    rw [hxdef, hξdef]
    exact le_trans bwLocal491_exp_neg_536_ge_I ((num_xi hr).2.2.2.1 (r-1) le_rfl)
  have hxhi : x ≤ 0.732 := by rw [hxdef, hξdef]; exact (num_xi hr).2.2.1
  have hxnn : 0 ≤ x := by linarith only [hxlo]
  have hxle1 : x ≤ 1 := by linarith only [hxhi]
  have hΞge : 0.535 ≤ Ξ := by rw [hΞdef, hξdef]; exact (num_xi hr).2.1
  have hΞJle1 : Ξ^J ≤ 1 := pow_le_one₀ hΞnn hΞle1
  have hΞJnn : 0 ≤ Ξ^J := by positivity
  have hΞinv1 : 1 ≤ Ξ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hΞpos]; linarith only [hΞle1]
  have hΞinv_le : Ξ⁻¹ ≤ 1.87 := by
    rw [inv_eq_one_div]
    calc (1:ℝ)/Ξ ≤ 1/0.535 := one_div_le_one_div_of_le (by norm_num) hΞge
      _ ≤ 1.87 := by norm_num
  have hk1 : 1 ≤ k := by rw [hkdef]; exact one_le_pow₀ hΞinv1
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hknn : 0 ≤ k := le_of_lt hkpos
  have hk_le : k ≤ 1.87^J := by
    rw [hkdef]; exact pow_le_pow_left₀ (by positivity) hΞinv_le J
  have hΞk : Ξ^J * k = 1 := by
    rw [hkdef, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hΞpos), one_pow]
  have hΞJinv : Ξ^J = k⁻¹ := eq_inv_of_mul_eq_one_left hΞk
  have h2r4 : (4:ℝ) ≤ 2^r := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
    norm_num at h; exact h
  have h2rpos : (0:ℝ) < 2^r := by positivity
  have h2r : (2:ℝ)^r = 2^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hr1]
  have hR1nn : 0 ≤ R1 := by rw [hR1def]; positivity
  -- L facts
  have hLpos : 0 < L := by
    rw [hLdef]; apply Real.log_pos; nlinarith only [hrR, hdR]
  have hL1386 : (1.386:ℝ) ≤ L := by
    rw [hLdef]
    have h4le : (4:ℝ) ≤ 2*(r:ℝ)*(d:ℝ) := by nlinarith only [hrR, hdR]
    have hlog4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) h4le
    linarith only [h, Real.log_two_gt_d9, hlog4]
  have hDlowL : 2*(r:ℝ)^r*32^(r+1)*(d:ℝ)*L ≤ Dm := hDlow
  -- Dm lower bound
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hrR 2
    have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith only [hrR]) hr
    linarith only [h1, h2]
  have h32 : (32768:ℝ) ≤ 32^(r+1) := by
    have h1 : (32:ℝ)^3 ≤ 32^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h1]
  have hP1 : (262144:ℝ) ≤ 2*(r:ℝ)^r*32^(r+1) := by
    have hA : (8:ℝ) ≤ 2*(r:ℝ)^r := by linarith only [hrr]
    have h := mul_le_mul hA h32 (by norm_num) (by positivity)
    linarith only [h]
  have hP2 : (262144:ℝ) ≤ 2*(r:ℝ)^r*32^(r+1)*(d:ℝ) := by
    have h := mul_le_mul hP1 hdR (by norm_num) (by positivity)
    linarith only [h]
  have hP3 : (363000:ℝ) ≤ 2*(r:ℝ)^r*32^(r+1)*(d:ℝ)*L := by
    have h := mul_le_mul hP2 hL1386 (by norm_num) (by positivity)
    norm_num at h ⊢
    linarith only [h]
  have hDm608 : (608:ℝ) ≤ Dm := by linarith only [hP3, hDlow]
  have hDm1 : (1:ℝ) ≤ Dm := by linarith only [hDm608]
  have hDm363 : (363000:ℝ) ≤ Dm := by linarith only [hP3, hDlow]
  have hKL : 262144*L ≤ Dm := by
    calc 262144*L ≤ (2*(r:ℝ)^r*32^(r+1)*(d:ℝ))*L := mul_le_mul_of_nonneg_right hP2 hLpos.le
      _ ≤ Dm := hDlowL
  have hSDnn : 0 ≤ S₀*Dm := by positivity
  -- log k bound
  have hlogk : Real.log k ≤ 43.5*L := by
    have h187 : Real.log 1.87 ≤ 0.87 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.87 by norm_num)
      linarith only [h]
    have h1 : Real.log k ≤ (J:ℝ)*Real.log 1.87 := by
      calc Real.log k ≤ Real.log ((1.87:ℝ)^J) := Real.log_le_log hkpos hk_le
        _ = (J:ℝ)*Real.log 1.87 := Real.log_pow (1.87:ℝ) J
    have hJ' : (J:ℝ) ≤ 50*L := by rw [hLdef]; exact hJ
    have h2 : (J:ℝ)*Real.log 1.87 ≤ (J:ℝ)*0.87 := mul_le_mul_of_nonneg_left h187 (by positivity)
    have h3 : (J:ℝ)*0.87 ≤ (50*L)*0.87 := mul_le_mul_of_nonneg_right hJ' (by norm_num)
    linarith only [h1, h2, h3]
  have hlogS : Real.log S₀ ≤ 5.5 + S₀/608 := bwLocal491_log_le_lin_I S₀ hS608
  have hlogSnn : 0 ≤ Real.log S₀ := Real.log_nonneg (by linarith only [hS608])
  -- num19_half
  have hq1' : q ≤ (2 * pxi r ^ r)⁻¹ ^ J / (r:ℝ) := by
    rw [← hξdef, ← hΞdef]; exact hq1
  have hq2' : q ≤ (pxi r ^ r)⁻¹ ^ J /
      (2 * (r:ℝ)^r * 32^(r+1) * (d:ℝ) * Real.log (2*(r:ℝ)*(d:ℝ))) := by
    rw [← hξdef, ← hΞdef, ← hkdef, ← hLdef]; exact hq2
  have hJnum : (J:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)) := hJ
  have hnum := (num19_half hr hd J hJnum q hq0 hq1' hq2').2
  have hbracket : 0.735 * ξ^(r-1+r*J) - 7.893 + 2.525*(2*Ξ)⁻¹^J + 0.044*J/L
      ≤ -0.12 - 1.021*(6.3*x + q) := by
    have h := hnum
    rw [← hξdef] at h
    rw [← hΞdef] at h
    rw [← hLdef] at h
    rw [← hxdef] at h
    linarith only [h]
  -- I bound
  have hxe : ξ^(r-1)*Ξ^J = ξ^(r-1+r*J) := by
    rw [hΞdef, ← pow_mul, ← pow_add]
  have hT3' : (d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) ≤ 0.735*ξ^(r-1+r*J)*S₀*Dm := by
    have h1 : ((d:ℝ)*hh*T₀)*(ξ^(r-1)*Ξ^J) ≤ (0.735*S₀*Dm)*(ξ^(r-1)*Ξ^J) :=
      mul_le_mul_of_nonneg_right hT3 (by positivity)
    have h2 : ((d:ℝ)*hh*T₀)*(ξ^(r-1)*Ξ^J) = (d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) := by ring
    have h3 : (0.735*S₀*Dm)*(ξ^(r-1)*Ξ^J) = 0.735*ξ^(r-1+r*J)*S₀*Dm := by rw [hxe]; ring
    linarith only [h1, h2, h3]
  have hthird_eq : 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm = 2.525*(2*Ξ)⁻¹^J*S₀*Dm := by
    have hbase : Ξ⁻¹ / 2 = (2*Ξ)⁻¹ := by rw [mul_inv]; ring
    have hb : (Ξ⁻¹)^J/2^J = ((2*Ξ)⁻¹)^J := by rw [← div_pow, hbase]
    calc 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm = 2.525*((Ξ⁻¹)^J/2^J)*S₀*Dm := by ring
      _ = 2.525*(2*Ξ)⁻¹^J*S₀*Dm := by rw [hb]
  have hI : (d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
      + 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm + 0.044*J/L*S₀*Dm
      ≤ S₀*Dm*(-0.12 - 6.4323*x - 1.021*q) := by
    calc (d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
          + 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm + 0.044*J/L*S₀*Dm
        = (d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
          + 2.525*(2*Ξ)⁻¹^J*S₀*Dm + 0.044*J/L*S₀*Dm := by rw [hthird_eq]
      _ ≤ S₀*Dm*(0.735*ξ^(r-1+r*J) - 7.893 + 2.525*(2*Ξ)⁻¹^J + 0.044*J/L) := by
          nlinarith only [hT3']
      _ ≤ S₀*Dm*(-0.12 - 6.4323*x - 1.021*q) := by
          apply mul_le_mul_of_nonneg_left _ hSDnn
          linarith only [hbracket]
  have hqk : Dm * q = k := by
    rw [hq]
    field_simp
  have hI2 : 2^r * ((d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
      + 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm + 0.044*J/L*S₀*Dm)
      ≤ 2^r*S₀*Dm*(-0.12 - 6.4323*x) - 2.042*A := by
    have h1 : 2^r * ((d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
        + 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm + 0.044*J/L*S₀*Dm)
        ≤ 2^r*(S₀*Dm*(-0.12 - 6.4323*x - 1.021*q)) :=
      mul_le_mul_of_nonneg_left hI h2rpos.le
    have e1 : 2^r*(S₀*Dm*(-0.12 - 6.4323*x - 1.021*q))
        = 2^r*S₀*Dm*(-0.12 - 6.4323*x) - 2^r*1.021*(S₀*(Dm*q)) := by ring
    rw [hqk] at e1
    have e2 : 2^r*1.021*(S₀*k) = 2.042*A := by rw [hAdef, h2r]; ring
    linarith only [h1, e1, e2]
  -- Tp / X bounds
  have hB : (1-ξ)*x*(Ξ^J*T₀) ≤ β := by
    rw [hβdef]
    have h2 : (1-ξ)*x*(Ξ^J*T₀) = ((1-ξ)*T₀)*(x*Ξ^J) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hT2 (by positivity)
  have hTp1 : (Tp:ℝ) + 1 ≤ β + 1 := by linarith only [hTple, hB]
  have hXleA : (X:ℝ) ≤ A := by rw [hAdef]; exact hXle
  have hlogle : Real.log ((2*(X:ℝ)+1)*((Tp:ℝ)+1)) ≤ Real.log ((2*A+1)*(β+1)) := by
    apply Real.log_le_log (by positivity)
    have h1 : 2*(X:ℝ)+1 ≤ 2*A+1 := by linarith only [hXleA]
    exact mul_le_mul h1 hTp1 (by positivity) (by positivity)
  -- A and C facts
  have hA1 : (1:ℝ) ≤ A := by
    rw [hAdef]
    have h2p : (1:ℝ) ≤ 2^(r-1) := one_le_pow₀ (by norm_num)
    have hS1 : (1:ℝ) ≤ S₀ := by linarith only [hS608]
    have h := mul_le_mul (mul_le_mul h2p hk1 (by norm_num) (by positivity)) hS1
      (by norm_num) (by positivity)
    linarith only [h]
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hAnn : 0 ≤ A := le_of_lt hApos
  have hβnn : 0 ≤ β := by rw [hβdef]; positivity
  have hc0nn : 0 ≤ c₀ := by rw [hc0def]; exact bwLocal491_c0_nonneg_I
  have hlogAnn : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hCpos : 0 < C := by
    rw [hCdef]; linarith only [hApos, hlogAnn, hc0nn]
  have hTC : ((Tp:ℝ)+1)*C ≤ (β+1)*C := mul_le_mul_of_nonneg_right hTp1 hCpos.le
  have hCexp : (β+1)*C =
      β*(2*A) + β*(2*Real.log A + c₀ + 3) + 2*A + (2*Real.log A + c₀ + 3) := by
    rw [hCdef]; ring
  -- log A facts
  have hlogA : Real.log A = R1*Real.log 2 + Real.log k + Real.log S₀ := by
    rw [hAdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, hR1def]
  have hla : Real.log (2*A+1) ≤ 8 + 0.7*R1 + 43.5*L + S₀/608 := by
    have hfac : 2*A+1 = 2*A*(1 + 1/(2*A)) := by field_simp
    rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), hlogA]
    have h1 : Real.log (1 + 1/(2*A)) ≤ 1/(2*A) := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/(2*A) by positivity)
      linarith only [h]
    have h2 : 1/(2*A) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hA1]
    have h5 : R1*Real.log 2 ≤ R1*0.6932 := mul_le_mul_of_nonneg_left bwLocal491_log_two_le_I hR1nn
    linarith only [h1, h2, h5, hlogS, hlogk, bwLocal491_log_two_le_I, hR1nn]
  have hlb : Real.log (β+1) ≤ 7.6 + Dm/608 := by
    have ha : x*Ξ^J ≤ 1 := by
      have h := mul_le_mul hxle1 hΞJle1 hΞJnn (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    have hβle : β ≤ 6.3*Dm := by
      rw [hβdef]
      have h := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 6.3*Dm)
      linarith only [h]
    have h1 : β + 1 ≤ 8*Dm := by nlinarith only [hβle, hDm1]
    have h2 : Real.log (β+1) ≤ Real.log (8*Dm) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (ne_of_gt hDpos)] at h2
    have h3 : Real.log Dm ≤ 5.5 + Dm/608 := bwLocal491_log_le_lin_I Dm hDm608
    linarith only [h2, h3, bwLocal491_log_eight_le_I]
  have hbet : β*(2*Real.log A + c₀ + 3) ≤ 0.071*Z := by
    rw [hlogA, hβdef]
    have e : 6.3*Dm*(x*Ξ^J)*(2*(R1*Real.log 2 + Real.log k + Real.log S₀) + c₀ + 3)
        = 12.6*Dm*(x*Ξ^J)*R1*Real.log 2 + 12.6*Dm*(x*Ξ^J)*Real.log k
          + 12.6*Dm*(x*Ξ^J)*Real.log S₀ + 6.3*Dm*(x*Ξ^J)*(c₀+3) := by ring
    rw [e]
    have hxe1 : x*Ξ^J ≤ 1 := by
      have h := mul_le_mul hxle1 hΞJle1 hΞJnn (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    have hΞJlogk : Ξ^J * Real.log k ≤ 1 := by
      rw [hΞJinv, inv_mul_eq_div, div_le_one hkpos]
      linarith only [Real.log_le_sub_one_of_pos hkpos]
    have hxlogk : (x*Ξ^J)*Real.log k ≤ 1 := by
      have h1 : x*Ξ^J ≤ 1*Ξ^J := mul_le_mul_of_nonneg_right hxle1 hΞJnn
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hk1)
      linarith only [h2, hΞJlogk]
    have t1 : 12.6*Dm*(x*Ξ^J)*R1*Real.log 2 ≤ 12.6*Dm*R1 := by
      have h : (x*Ξ^J)*Real.log 2 ≤ 1 := by
        have h1' : Real.log 2 ≤ 1 := by linarith only [bwLocal491_log_two_le_I]
        have h := mul_le_mul hxe1 h1' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
          (by norm_num : (0:ℝ) ≤ 1)
        linarith only [h]
      calc 12.6*Dm*(x*Ξ^J)*R1*Real.log 2 = 12.6*Dm*R1*((x*Ξ^J)*Real.log 2) := by ring
        _ ≤ 12.6*Dm*R1*1 := mul_le_mul_of_nonneg_left h
              (mul_nonneg (mul_nonneg (by norm_num) hDpos.le) hR1nn)
        _ = 12.6*Dm*R1 := by ring
    have t2 : 12.6*Dm*(x*Ξ^J)*Real.log k ≤ 12.6*Dm := by
      calc 12.6*Dm*(x*Ξ^J)*Real.log k = 12.6*Dm*((x*Ξ^J)*Real.log k) := by ring
        _ ≤ 12.6*Dm*1 := mul_le_mul_of_nonneg_left hxlogk (by positivity)
        _ = 12.6*Dm := by ring
    have hDmZdiv : Dm ≤ Z/2432 := by
      rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 2432)]
      have h1 : 4*608*Dm ≤ 4*(S₀*Dm) := by
        have h := mul_le_mul_of_nonneg_left hS608 (by linarith only [hDpos] : (0:ℝ) ≤ 4*Dm)
        linarith only [h]
      have h2 : 4*(S₀*Dm) ≤ 2^r*(S₀*Dm) := mul_le_mul_of_nonneg_right h2r4 (by positivity)
      linarith only [h1, h2]
    have hDmS0 : Dm*S₀ ≤ Z/4 := by
      rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      have h0 : (0:ℝ) ≤ S₀*Dm := by positivity
      have h := mul_le_mul_of_nonneg_right h2r4 h0
      linarith only [h]
    have t3 : 12.6*Dm*(x*Ξ^J)*Real.log S₀ ≤ 0.034*Z := by
      have h : (x*Ξ^J)*Real.log S₀ ≤ 5.5 + S₀/608 := by
        calc (x*Ξ^J)*Real.log S₀ ≤ 1*(5.5 + S₀/608) :=
              mul_le_mul hxe1 hlogS hlogSnn (by norm_num)
          _ = 5.5 + S₀/608 := by ring
      have h1 : 12.6*Dm*(x*Ξ^J)*Real.log S₀ ≤ 12.6*Dm*(5.5 + S₀/608) := by
        rw [show 12.6*Dm*(x*Ξ^J)*Real.log S₀ = 12.6*Dm*((x*Ξ^J)*Real.log S₀) by ring]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : 12.6*Dm*(5.5 + S₀/608) = 69.3*Dm + (12.6/608)*(Dm*S₀) := by ring
      have h3 : 69.3*Dm ≤ 0.0285*Z := by
        have hc1 : (69.3:ℝ)/2432 ≤ 0.0285 := by norm_num
        calc 69.3*Dm ≤ 69.3*(Z/2432) := mul_le_mul_of_nonneg_left hDmZdiv (by norm_num)
          _ = ((69.3:ℝ)/2432)*Z := by ring
          _ ≤ 0.0285*Z := mul_le_mul_of_nonneg_right hc1 hZnn
      have h4 : (12.6/608)*(Dm*S₀) ≤ 0.0052*Z := by
        have hc1 : ((12.6:ℝ)/608)/4 ≤ 0.0052 := by norm_num
        calc (12.6/608)*(Dm*S₀) ≤ (12.6/608)*(Z/4) :=
              mul_le_mul_of_nonneg_left hDmS0 (by norm_num)
          _ = ((12.6/608)/4)*Z := by ring
          _ ≤ 0.0052*Z := mul_le_mul_of_nonneg_right hc1 hZnn
      linarith only [h1, h2, h3, h4, hZnn]
    have t4 : 6.3*Dm*(x*Ξ^J)*(c₀+3) ≤ 19.6*Dm := by
      have hc : c₀ + 3 ≤ 3.1 := by
        have h := bwLocal491_c0_le_I; rw [hc0def]; linarith only [h]
      have h : (x*Ξ^J)*(c₀+3) ≤ 3.1 := by
        have h := mul_le_mul hxe1 hc (by linarith only [hc0nn] : (0:ℝ) ≤ c₀+3) (by norm_num)
        linarith only [h]
      have h2 : 6.3*Dm*((x*Ξ^J)*(c₀+3)) ≤ 6.3*Dm*3.1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : 6.3*Dm*(x*Ξ^J)*(c₀+3) = 6.3*Dm*((x*Ξ^J)*(c₀+3)) := by ring
      have h4 : 6.3*Dm*(3.1:ℝ) = 19.53*Dm := by ring
      linarith only [h2, h3, h4, hDpos]
    have hR1_2r : R1 ≤ 2^r := by
      rw [hR1def]
      calc (((r-1:ℕ)):ℝ) ≤ (r:ℝ) := by
            rw [Nat.cast_sub hr1, Nat.cast_one]; linarith only [hrR]
        _ ≤ (2:ℝ)^r := bwLocal491_r_le_two_pow r
    have tR : 12.6*R1*Dm ≤ 0.0208*Z := by
      have h2rDm : 2^r*Dm ≤ Z/608 := by
        rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 608)]
        have h1 : (608:ℝ)*Dm ≤ S₀*Dm := mul_le_mul_of_nonneg_right hS608 hDpos.le
        have h2 : 2^r*((608:ℝ)*Dm) ≤ 2^r*(S₀*Dm) := mul_le_mul_of_nonneg_left h1 h2rpos.le
        linarith only [h2]
      have hc1 : (12.6:ℝ)/608 ≤ 0.0208 := by norm_num
      calc 12.6*R1*Dm = 12.6*(R1*Dm) := by ring
        _ ≤ 12.6*(2^r*Dm) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR1_2r hDpos.le)
                (by norm_num)
        _ ≤ 12.6*(Z/608) := mul_le_mul_of_nonneg_left h2rDm (by norm_num)
        _ = ((12.6:ℝ)/608)*Z := by ring
        _ ≤ 0.0208*Z := mul_le_mul_of_nonneg_right hc1 hZnn
    have tD : 32.2*Dm ≤ 0.0133*Z := by
      have hc1 : (32.2:ℝ)/2432 ≤ 0.0133 := by norm_num
      calc 32.2*Dm ≤ 32.2*(Z/2432) := mul_le_mul_of_nonneg_left hDmZdiv (by norm_num)
        _ = ((32.2:ℝ)/2432)*Z := by ring
        _ ≤ 0.0133*Z := mul_le_mul_of_nonneg_right hc1 hZnn
    calc 12.6*Dm*(x*Ξ^J)*R1*Real.log 2 + 12.6*Dm*(x*Ξ^J)*Real.log k
          + 12.6*Dm*(x*Ξ^J)*Real.log S₀ + 6.3*Dm*(x*Ξ^J)*(c₀+3)
        ≤ 12.6*Dm*R1 + 32.2*Dm + 0.034*Z := by linarith only [t1, t2, t3, t4]
      _ ≤ 0.0208*Z + 0.0133*Z + 0.034*Z := by linarith only [tR, tD]
      _ ≤ 0.071*Z := by nlinarith only [hZnn]
  have hrem : 2*Real.log A + c₀ + 3 ≤ 1.4*R1 + 87*L + S₀/300 + 15 := by
    rw [hlogA]
    have h5 : R1*Real.log 2 ≤ R1*0.6932 := mul_le_mul_of_nonneg_left bwLocal491_log_two_le_I hR1nn
    have hc : c₀ ≤ 0.1 := by rw [hc0def]; exact bwLocal491_c0_le_I
    linarith only [h5, hlogS, hlogk, hc, hS608, hR1nn]
  -- Z facts
  have hZdm : 2432*Dm ≤ Z := by
    rw [hZdef]
    have h1 : (2432:ℝ) ≤ 2^r*S₀ := by
      calc (2432:ℝ) = 4*608 := by norm_num
        _ ≤ 2^r*S₀ := mul_le_mul h2r4 hS608 (by norm_num) (by positivity)
    calc 2432*Dm ≤ (2^r*S₀)*Dm := mul_le_mul_of_nonneg_right h1 hDpos.le
      _ = 2^r*S₀*Dm := by ring
  have hZ8 : (8.8e8:ℝ) ≤ Z := by nlinarith only [hZdm, hDm363]
  have hZx2 : 0.5847*Z ≤ Zx := by
    rw [hZxdef, hZdef]
    have h0 : (0:ℝ) ≤ 2^r*S₀*Dm := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hxlo h0]
  have hslack : 0.12*Z + 0.1323*Zx ≥ 0.1973*Z := by
    have h1 : 0.1323*(0.5847*Z) ≤ 0.1323*Zx := mul_le_mul_of_nonneg_left hZx2 (by norm_num)
    linarith only [h1, hZnn]
  have hS0Z : S₀ ≤ Z/4 := by
    rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have h0 : (0:ℝ) ≤ S₀ := by linarith only [hS608]
    have h1 : S₀*4 ≤ S₀*2^r := mul_le_mul_of_nonneg_left h2r4 h0
    have h2 : S₀*2^r ≤ 2^r*S₀*Dm := by
      have hx := mul_le_mul_of_nonneg_left hDm1 (by positivity : (0:ℝ) ≤ 2^r*S₀)
      linarith only [hx]
    linarith only [h1, h2]
  have h2rZdiv : 2^r ≤ Z/608 := by
    rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 608)]
    have h1 : (608:ℝ) ≤ S₀*Dm := by
      have h := mul_le_mul_of_nonneg_left hS608 hDpos.le
      linarith only [h, hDm1]
    nlinarith only [mul_le_mul_of_nonneg_left h1 h2rpos.le]
  have hR1Z : 2.1*R1 ≤ 0.004*Z := by
    have hR1_2r : R1 ≤ 2^r := by
      rw [hR1def]
      calc (((r-1:ℕ)):ℝ) ≤ (r:ℝ) := by
            rw [Nat.cast_sub hr1, Nat.cast_one]; linarith only [hrR]
        _ ≤ (2:ℝ)^r := bwLocal491_r_le_two_pow r
    have hc1 : (2.1:ℝ)/608 ≤ 0.004 := by norm_num
    calc 2.1*R1 ≤ 2.1*2^r := mul_le_mul_of_nonneg_left hR1_2r (by norm_num)
      _ ≤ 2.1*(Z/608) := mul_le_mul_of_nonneg_left h2rZdiv (by norm_num)
      _ = ((2.1:ℝ)/608)*Z := by ring
      _ ≤ 0.004*Z := mul_le_mul_of_nonneg_right hc1 hZnn
  have hDmZdiv' : Dm ≤ Z/2432 := by
    rw [hZdef, le_div_iff₀ (by norm_num : (0:ℝ) < 2432)]
    have h1 : 4*608*Dm ≤ 4*(S₀*Dm) := by
      have h := mul_le_mul_of_nonneg_left hS608 (by linarith only [hDpos] : (0:ℝ) ≤ 4*Dm)
      linarith only [h]
    have h2 : 4*(S₀*Dm) ≤ 2^r*(S₀*Dm) := mul_le_mul_of_nonneg_right h2r4 (by positivity)
    linarith only [h1, h2]
  have hLZ : 130.5*L ≤ 0.0005*Z := by
    have h1 : 130.5*L ≤ 0.0005*Dm := by
      have a : L ≤ Dm/262144 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 262144)]; linarith only [hKL]
      calc 130.5*L ≤ 130.5*(Dm/262144) := mul_le_mul_of_nonneg_left a (by norm_num)
        _ = (130.5/262144)*Dm := by ring
        _ ≤ 0.0005*Dm := mul_le_mul_of_nonneg_right (by norm_num) hDpos.le
    calc 130.5*L ≤ 0.0005*Dm := h1
      _ ≤ 0.0005*(Z/2432) := mul_le_mul_of_nonneg_left hDmZdiv' (by norm_num)
      _ = (0.0005/2432)*Z := by ring
      _ ≤ 0.0005*Z := mul_le_mul_of_nonneg_right (by norm_num) hZnn
  have hDmZ : Dm/608 ≤ 0.0007*Z := by
    calc Dm/608 ≤ (Z/2432)/608 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          linarith only [hDmZdiv']
      _ = (1/(2432*608))*Z := by ring
      _ ≤ 0.0007*Z := mul_le_mul_of_nonneg_right (by norm_num) hZnn
  have hconst : 34 ≤ 4e-8*Z := by linarith only [hZ8]
  -- beta*2A
  have hbetaA : β*(2*A) = 6.3*Zx := by
    have h2 : β*(2*A) = 6.3*Dm*x*(Ξ^J*k)*(2*2^(r-1))*S₀ := by rw [hβdef, hAdef]; ring
    rw [hΞk] at h2
    have h3 : 6.3*Dm*x*(1:ℝ)*(2*2^(r-1))*S₀ = 6.3*Dm*x*2^r*S₀ := by
      rw [h2r]; ring
    have h4 : 6.3*Dm*x*2^r*S₀ = 6.3*Zx := by rw [hZxdef]; ring
    linarith only [h2, h3, h4]
  have hZeq1 : 2^r*S₀*Dm*(-0.12 - 6.4323*x) = -0.12*Z - 6.4323*Zx := by
    rw [hZdef, hZxdef]; ring
  have hI2' : 2^r * ((d:ℝ)*hh*(ξ^(r-1)*(Ξ^J*T₀)) - 7.893*S₀*Dm
      + 1.01*(2.5*(Ξ⁻¹)^J*S₀/2^J)*Dm + 0.044*J/L*S₀*Dm)
      ≤ -0.12*Z - 6.4323*Zx - 2.042*A := by linarith only [hI2, hZeq1]
  -- final assembly
  calc Real.log ((2*(X:ℝ)+1) * ((Tp:ℝ) + 1)) + Real.log 2 +
        2^r * ((d:ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) - 7.893 * S₀ * Dm +
          1.01 * (2.5 * (Ξ⁻¹)^J * S₀ / 2^J) * Dm +
          0.044 * J / L * S₀ * Dm)
        + ((Tp:ℝ) + 1) * C
      ≤ Real.log ((2*A+1)*(β+1)) + Real.log 2 + (-0.12*Z - 6.4323*Zx - 2.042*A)
        + (β+1)*C := by linarith only [hlogle, hI2', hTC]
    _ = Real.log ((2*A+1)*(β+1)) + Real.log 2 + (-0.12*Z - 6.4323*Zx - 2.042*A)
        + (β*(2*A) + β*(2*Real.log A + c₀ + 3) + 2*A + (2*Real.log A + c₀ + 3)) := by
        rw [hCexp]
    _ = Real.log (2*A+1) + Real.log (β+1) + Real.log 2 + β*(2*Real.log A + c₀ + 3)
        + (2*Real.log A + c₀ + 3) - 0.12*Z - 0.1323*Zx - 0.042*A := by
        rw [Real.log_mul (by positivity) (by positivity), hbetaA]
        ring
    _ < -Real.log 2 := by
        linarith only [hla, hlb, bwLocal491_log_two_le_I, hbet, hrem, hslack, hR1Z, hLZ, hDmZ,
          hconst, hZ8, hS0Z, hAnn]

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_half_step -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 8000000

open Complex
namespace Work.BW

private lemma bwLocal492_pxi_nonneg_h (r : ℕ) : 0 ≤ pxi r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp [pxi]
  · have h1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast h
    simp only [pxi]
    rw [sub_nonneg, div_le_one (by linarith : (0:ℝ) < (r:ℝ))]
    linarith

private lemma bwLocal492_pxi_pos_h {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have h1 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have h3 : (0:ℝ) < (r:ℝ) := by linarith
  simp only [pxi]
  rw [sub_pos, div_lt_one h3]
  linarith

private lemma bwLocal492_pxi_le_one_h (r : ℕ) : pxi r ≤ 1 := by
  have h : 0 ≤ (0.536:ℝ) / (r:ℝ) := by positivity
  simp only [pxi]; linarith

private lemma bwLocal492_SJ_eq (K : Type*) [Field K] [NumberField K] {n : ℕ} (r : ℕ) (b : Fin n → ℤ)
    (v J : ℕ) : SJ K r b v J = ((pxi r ^ r)⁻¹)^J * acS K r b v := by
  rw [SJ, show pxi r ^ (-((r * J : ℕ) : ℤ)) = ((pxi r ^ r)⁻¹)^J by
    rw [zpow_neg, zpow_natCast, pow_mul, inv_pow]]

private lemma bwLocal492_TJ_eq (K : Type*) [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) (J : ℕ) :
    TJ K σ J = (pxi r ^ r)^J * acT K σ := by
  rw [TJ, pow_mul]

/-- `|B(x;X)|^{Tp+1}` bound (BW (23)) allowing `|x| ≤ X+1`. -/
private lemma bwLocal492_one_div_sq_le_exp3 (X : ℕ) (hX : 1 ≤ X) :
    (1 + 1/(X:ℝ)) ^ (2*X+1) ≤ Real.exp 3 := by
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hX0 : (0:ℝ) < (X:ℝ) := by linarith
  have h1 : (1 + 1/(X:ℝ)) ≤ Real.exp (1/(X:ℝ)) := by
    have := Real.add_one_le_exp (1/(X:ℝ)); linarith
  calc (1 + 1/(X:ℝ)) ^ (2*X+1) ≤ (Real.exp (1/(X:ℝ))) ^ (2*X+1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (((2*X+1 : ℕ) : ℝ) * (1/(X:ℝ))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 3 := by
        apply Real.exp_le_exp.mpr
        have hm : (((2*X+1 : ℕ)) : ℝ) = 2*(X:ℝ)+1 := by push_cast; ring
        rw [hm, show (2*(X:ℝ)+1) * (1/(X:ℝ)) = (2*(X:ℝ)+1)/(X:ℝ) by ring]
        rw [div_le_iff₀ hX0]
        nlinarith

private lemma bwLocal492_bprod_pow_le_exp' (X Tp : ℕ) (x : ℝ) (hX : 1 ≤ X) (hx : |x| ≤ (X : ℝ) + 1) :
    ‖(bprod (7.2 * (X : ℝ)) X x) ^ (Tp + 1)‖ ≤
      Real.exp (-((2 * (X : ℝ) + 1) * ((Tp : ℝ) + 1) * Real.log 7.2) + 3 * ((Tp : ℝ) + 1)) := by
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hX0 : (0:ℝ) < (X:ℝ) := by linarith
  have hR : (0:ℝ) < 7.2 * (X:ℝ) := by positivity
  have hX1' : (X:ℝ) + 1 ≤ 7.2 * (X:ℝ) := by nlinarith
  have hxR : |x| ≤ 7.2 * (X:ℝ) := le_trans hx hX1'
  have hb := (bprod_real_le (7.2 * (X:ℝ)) X (by nlinarith) x hxR).1
  have hmax : max |x| (X:ℝ) ≤ (X:ℝ) + 1 := max_le hx (by linarith)
  have hratio : max |x| (X:ℝ) / (7.2 * (X:ℝ)) ≤ (1 + 1/(X:ℝ)) / 7.2 := by
    rw [div_le_div_iff₀ hR (by norm_num : (0:ℝ) < 7.2)]
    have h : (1 + 1/(X:ℝ)) * (7.2 * (X:ℝ)) = 7.2 * ((X:ℝ) + 1) := by
      calc (1 + 1/(X:ℝ)) * (7.2 * (X:ℝ)) = (1 + 1/(X:ℝ)) * 7.2 * (X:ℝ) := by ring
        _ = (7.2 + 7.2/(X:ℝ)) * (X:ℝ) := by ring
        _ = 7.2 * (X:ℝ) + 7.2/(X:ℝ) * (X:ℝ) := by ring
        _ = 7.2 * (X:ℝ) + 7.2 := by rw [div_mul_cancel₀ _ hX0.ne']
        _ = 7.2 * ((X:ℝ) + 1) := by ring
    rw [h]; nlinarith [hmax]
  have hstep1 := bwLocal492_one_div_sq_le_exp3 X hX
  have hlog : Real.log ((1 + 1/(X:ℝ))/7.2) ≤ (1/(X:ℝ)) - Real.log 7.2 := by
    rw [Real.log_div (x := 1 + 1/(X:ℝ)) (y := 7.2) (by positivity) (by norm_num)]
    have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/(X:ℝ) by positivity)
    linarith
  have hqpos : (0:ℝ) < (1 + 1/(X:ℝ))/7.2 := by positivity
  have hmain : ((1 + 1/(X:ℝ))/7.2) ^ ((2*X+1)*(Tp+1)) ≤
      Real.exp (-((2*(X:ℝ)+1) * ((Tp:ℝ)+1) * Real.log 7.2) + 3*((Tp:ℝ)+1)) := by
    have hm : ((((2*X+1)*(Tp+1) : ℕ)) : ℝ) = (2*(X:ℝ)+1)*((Tp:ℝ)+1) := by push_cast; ring
    have hTp0 : (0:ℝ) ≤ ((Tp:ℝ)+1) := by positivity
    calc ((1 + 1/(X:ℝ))/7.2) ^ ((2*X+1)*(Tp+1))
        = (Real.exp (Real.log ((1 + 1/(X:ℝ))/7.2))) ^ ((2*X+1)*(Tp+1)) := by
          rw [Real.exp_log hqpos]
      _ = Real.exp ((((2*X+1)*(Tp+1) : ℕ) : ℝ) * Real.log ((1 + 1/(X:ℝ))/7.2)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-((2*(X:ℝ)+1) * ((Tp:ℝ)+1) * Real.log 7.2) + 3*((Tp:ℝ)+1)) := by
          apply Real.exp_le_exp.mpr
          rw [hm]
          have hml : (2*(X:ℝ)+1)*((Tp:ℝ)+1) * (1/(X:ℝ)) ≤ 3*((Tp:ℝ)+1) := by
            rw [show (2*(X:ℝ)+1)*((Tp:ℝ)+1) * (1/(X:ℝ))
                = (2*(X:ℝ)+1)*((Tp:ℝ)+1) / (X:ℝ) by ring]
            rw [div_le_iff₀ hX0]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hlog
            (by positivity : (0:ℝ) ≤ (2*(X:ℝ)+1)*((Tp:ℝ)+1)), hml]
  calc ‖(bprod (7.2 * (X:ℝ)) X x) ^ (Tp + 1)‖
      = ‖bprod (7.2 * (X:ℝ)) X x‖ ^ (Tp + 1) := by rw [norm_pow]
    _ ≤ ((max |x| (X:ℝ) / (7.2 * (X:ℝ))) ^ (2*X+1)) ^ (Tp+1) :=
        pow_le_pow_left₀ (by positivity) hb _
    _ = (max |x| (X:ℝ) / (7.2 * (X:ℝ))) ^ ((2*X+1)*(Tp+1)) := by rw [pow_mul]
    _ ≤ ((1 + 1/(X:ℝ))/7.2) ^ ((2*X+1)*(Tp+1)) :=
        pow_le_pow_left₀ (by positivity) hratio _
    _ ≤ _ := hmain

/-- (24) in the power form, allowing `|x| ≤ X+1`. -/
private lemma bwLocal492_bprod_ratio_pow_le' (X Tp : ℕ) (x : ℝ) (z : ℂ) (l : ℤ) (η : ℝ)
    (hX : 1 ≤ X) (hη : 0 < η) (hη' : η < 1/2) (hx : |x| ≤ (X:ℝ) + 1)
    (hl : |l| ≤ (X:ℤ)) (hz : ‖z - (l:ℂ)‖ = η) :
    ‖(bprod (7.2*(X:ℝ)) X x)^(Tp+1)‖ ≤ ‖(bprod (7.2*(X:ℝ)) X z)^(Tp+1)‖ *
      Real.exp (((Tp:ℝ)+1) * (Real.log ((2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 *
        Real.exp (2*(X:ℝ))) + 3)) := by
  set C : ℝ := (2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ)) with hC
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hX0 : (0:ℝ) < (X:ℝ) := by linarith
  have h1η : (0:ℝ) < 1 - η := by linarith [hη']
  have hR : (0:ℝ) < 7.2*(X:ℝ) := by positivity
  have hXR : (X:ℝ) + η ≤ 7.2*(X:ℝ) := by nlinarith
  have hxR : |x| ≤ 7.2*(X:ℝ) := by nlinarith
  have hb := bprod_ratio24 (7.2*(X:ℝ)) η hη hη' X hX hXR l hl z hz x hxR
  have hCpos : 0 < C := by rw [hC]; positivity
  have hmaxle : (max 1 (|x|/(X:ℝ)))^(2*X+1) ≤ Real.exp 3 := by
    have hxle : |x|/(X:ℝ) ≤ 1 + 1/(X:ℝ) := by
      rw [div_le_iff₀ hX0]
      have h : (1 + 1/(X:ℝ)) * (X:ℝ) = (X:ℝ) + 1 := by
        calc (1 + 1/(X:ℝ)) * (X:ℝ) = (X:ℝ) + 1/(X:ℝ) * (X:ℝ) := by ring
          _ = (X:ℝ) + 1 := by rw [div_mul_cancel₀ _ hX0.ne']
      rw [h]; linarith
    have hmax : max 1 (|x|/(X:ℝ)) ≤ 1 + 1/(X:ℝ) := by
      have h1 : (1:ℝ) ≤ 1 + 1/(X:ℝ) := by
        have : (0:ℝ) ≤ 1/(X:ℝ) := by positivity
        linarith
      exact max_le h1 hxle
    calc (max 1 (|x|/(X:ℝ)))^(2*X+1) ≤ (1 + 1/(X:ℝ))^(2*X+1) :=
          pow_le_pow_left₀ (by positivity) hmax _
      _ ≤ Real.exp 3 := bwLocal492_one_div_sq_le_exp3 X hX
  have hone : (1:ℝ) ≤ (2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ)) := by
    have hA : (1:ℝ)/4 ≤ (2*Real.pi*η)⁻¹ := by
      have hq : (2*Real.pi*η) ≤ 4 := by nlinarith [Real.pi_lt_four, hη', Real.pi_pos]
      have := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*Real.pi*η) hq
      simpa only [one_div] using this
    have hB : (1:ℝ) ≤ (1-η)⁻¹^2 := by
      have h : (1:ℝ) ≤ (1-η)⁻¹ := by rw [one_le_inv₀ h1η]; linarith [hη]
      nlinarith
    have hX2 : (1:ℝ) ≤ (X:ℝ)^2 := by nlinarith
    have hE : (4:ℝ) ≤ Real.exp (2*(X:ℝ)) := by
      have h2 : (2:ℝ) ≤ 2*(X:ℝ) := by linarith
      have he : (4:ℝ) ≤ Real.exp 2 := by
        have h3 : (2:ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1:ℝ); linarith
        calc (4:ℝ) = 2*2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h3 h3 (by norm_num) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      linarith only [Real.exp_le_exp.mpr h2, he]
    calc (1:ℝ) = (1/4) * 1 * 1 * 4 := by norm_num
      _ ≤ (2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ)) := by
          gcongr
  have hstep : ‖bprod (7.2*(X:ℝ)) X x‖ ≤ ‖bprod (7.2*(X:ℝ)) X z‖ * (C * Real.exp 3) := by
    have hgoal : (2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ)) *
          (max 1 (|x|/(X:ℝ)))^(2*X+1)
        ≤ (2*Real.pi*η)⁻¹ * (1-η)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ)) * Real.exp 3 :=
      mul_le_mul_of_nonneg_left hmaxle (by positivity)
    refine le_trans hb ?_
    rw [hC]
    exact mul_le_mul_of_nonneg_left hgoal (norm_nonneg _)
  calc ‖(bprod (7.2*(X:ℝ)) X x)^(Tp+1)‖
      = ‖bprod (7.2*(X:ℝ)) X x‖^(Tp+1) := by rw [norm_pow]
    _ ≤ (‖bprod (7.2*(X:ℝ)) X z‖ * (C * Real.exp 3))^(Tp+1) :=
        pow_le_pow_left₀ (by positivity) hstep _
    _ = ‖(bprod (7.2*(X:ℝ)) X z)^(Tp+1)‖ * Real.exp (((Tp:ℝ)+1) * (Real.log C + 3)) := by
        have hcast : (((Tp+1 : ℕ)) : ℝ) = (Tp:ℝ) + 1 := by push_cast; ring
        have h1 : C^(Tp+1) = Real.exp (((Tp:ℝ)+1) * Real.log C) := by
          conv_lhs => rw [show C = Real.exp (Real.log C) from (Real.exp_log hCpos).symm]
          rw [← hcast, ← Real.exp_nat_mul]
        have h2 : (Real.exp 3)^(Tp+1) = Real.exp (((Tp:ℝ)+1)*3) := by
          rw [← hcast, ← Real.exp_nat_mul]
        rw [mul_pow, mul_pow, norm_pow, h1, h2, ← Real.exp_add]
        congr 1
        ring

/-- BW §19 last step (p. 55–56) at level `J`: from `|s| ≤ 2^{r-1}S^{(J)}`, `|t| ≤ ξ^{r-1}T^{(J)}` to the half-integers `g^{(J)}(s/2;t) = 0`, `|s| ≤ 4S^{(J)}`, `|t| ≤ ξ^rT^{(J)}`. Even `s` are integers already covered; for odd `s`: `extrap_core` at `s/2` with `S' = ⌊2^{r-1}S^{(J)}⌋`, `R = 7·2S'`, `κ = ½`, `η = 1/3`; `U` from `est18`, `V` from `est22`; `W`: `(23)` gives `log|F(s/2)| ≤ −(2S'+1)(T'+1) log 7·2`; conditions from `num19_half`. -/
theorem extrap_half_step {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K))
    (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r (dK K) σ j : ℝ)) (μ : Fin r → ℕ)
    (hvan : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 ^ (r - 1) * SJ K r b v J)) 1 (pxi r ^ (r - 1) * TJ K σ J)) :
    VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (4 * SJ K r b v J)) 2 (pxi r ^ r * TJ K σ J) := by
  classical
  simp only [VanSet, ballZ, Set.mem_setOf_eq] at hvan ⊢
  intro s hs t0 t ht
  have hr2top : 2 ≤ r := H.hr
  rcases Int.even_or_odd s with hev | hod
  · -- even case
    obtain ⟨u, hu⟩ := hev
    subst hu
    have hs' : ((|u| : ℤ) : ℝ) ≤ 2 ^ (r - 1) * SJ K r b v J := by
      have h1 : ((|(u + u : ℤ)| : ℤ) : ℝ) = 2 * ((|u| : ℤ) : ℝ) := by
        rw [show u + u = 2 * u by ring, abs_mul]
        push_cast
        ring
      have hSp : (0:ℝ) ≤ SJ K r b v J := by
        rw [SJ]
        exact mul_nonneg (zpow_nonneg (bwLocal492_pxi_nonneg_h r) _) (by positivity)
      have h2pow : (2:ℝ) ≤ 2 ^ (r - 1) := by
        have hle : (1:ℕ) ≤ r - 1 := by omega
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
        have h2 : (2:ℝ)^(1:ℕ) ≤ (2:ℝ)^(r-1) := by exact_mod_cast this
        simpa using h2
      nlinarith [hs, h1, hSp, h2pow]
    have ht' : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r ^ (r - 1) * TJ K σ J := by
      have hξpos : 0 < pxi r := bwLocal492_pxi_pos_h hr2top
      have hξle : pxi r ≤ 1 := bwLocal492_pxi_le_one_h r
      have hTJ : 0 ≤ TJ K σ J := by
        rw [TJ]; exact mul_nonneg (pow_nonneg hξpos.le _) (by positivity)
      have hp : pxi r ^ r ≤ pxi r ^ (r - 1) :=
        pow_le_pow_of_le_one hξpos.le hξle (by omega)
      nlinarith only [ht, hTJ, hp]
    have hthis := hvan u hs' t0 t ht'
    have hgoal : ((u + u : ℤ) : ℂ) / ((2:ℕ) : ℂ) = (u : ℂ) := by push_cast; ring
    simpa only [hgoal, Nat.cast_one, div_one] using hthis
  · -- odd case
    have hodd : Odd s := hod
    by_cases hg0 : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) = 0
    · exact hg0
    exfalso
    set ξ : ℝ := pxi r with hξ
    set Ξ : ℝ := ξ ^ r with hΞ
    set S₀ : ℝ := acS K r b v with hS₀
    set T₀ : ℝ := acT K σ with hT₀
    set Dm : ℝ := acD K σ with hDm
    set hh : ℝ := (acH K b v : ℝ) with hhh
    set dd : ℝ := (dK K : ℝ) with hdd
    set SJv : ℝ := SJ K r b v J with hSJv
    set TJv : ℝ := TJ K σ J with hTJv
    set Sp : ℝ := 2 ^ (r - 1) * SJv with hSp
    set X : ℕ := ⌊Sp⌋₊ with hX
    set R : ℝ := 7.2 * (X : ℝ) with hR
    set Tp : ℕ := ⌊(1 - ξ) * ξ ^ (r - 1) * TJv⌋₊ with hTp
    set ZZ : Finset ℤ := Finset.Icc (-(X : ℤ)) (X : ℤ) with hZZ
    set sc : ℂ := (s : ℂ) / 2 with hsc
    set δ : ℝ := R - ‖sc‖ with hδ
    set f : ℂ → ℂ := acf φ α b k L ι v σ p J μ t0 t with hf
    set U : ℝ := 2 ^ r * (dd * hh * (ξ ^ r * TJv) + 1.087 * S₀ * Dm +
        1.008 * ((R / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * Dm + kumJ K b v σ J) with hUdef
    set V : ℝ := 2 ^ r * (dd * hh * (ξ ^ (r - 1) * TJv) - 7.893 * S₀ * Dm +
        1.01 * (((X : ℝ) / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * Dm + kumJ K b v σ J) with hVdef
    set W : ℝ := (2 * (X : ℝ) + 1) * ((Tp : ℝ) + 1) * Real.log 7.2 - 3 * ((Tp : ℝ) + 1) with hWdef
    set Y : ℝ := ((Tp : ℝ) + 1) * (Real.log ((2 * Real.pi * (1/3 : ℝ))⁻¹ * (1 - 1/3)⁻¹ ^ 2 *
        (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ))) + 3) with hYdef
    have hgsc : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) ≠ 0 := hg0
    -- ============ basic facts ============
    have hr2 : 2 ≤ r := H.hr
    have hξpos : 0 < ξ := by rw [hξ]; exact bwLocal492_pxi_pos_h hr2
    have hξle1 : ξ ≤ 1 := by rw [hξ]; exact bwLocal492_pxi_le_one_h r
    have hΞpos : 0 < Ξ := by rw [hΞ]; positivity
    have hΞle1 : Ξ ≤ 1 := by rw [hΞ]; exact pow_le_one₀ (le_of_lt hξpos) hξle1
    have hd1 : 1 ≤ dK K := by
      show 1 ≤ Module.finrank ℚ K
      exact Module.finrank_pos
    have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
    have hh19 : 19 ≤ acH K b v := (acH_lower H).1
    obtain ⟨hT1, hT2, hT3, hS608⟩ := num_T (d := dK K) (h := acH K b v) hr2 hd1 hh19 σ hσ
    have hT1' : 6.297 * Dm ≤ (1 - ξ) * T₀ := by
      simpa only [hDm, hT₀, hξ] using hT1
    have hT2' : (1 - ξ) * T₀ ≤ 6.3 * Dm := by
      simpa only [hDm, hT₀, hξ] using hT2
    have hT3' : dd * hh * T₀ ≤ 0.735 * S₀ * Dm := by
      simpa only [hDm, hT₀, hdd, hhh, hS₀] using hT3
    have hS608' : (608:ℝ) ≤ S₀ := by rw [hS₀]; exact hS608
    obtain ⟨hDlow, hDjr⟩ := num_D_lower (d := dK K) hr2 hd1 σ hσ
    have hDlow' : 2 * (r:ℝ)^r * 32^(r+1) * (dK K : ℝ) * Real.log (2 * r * (dK K : ℝ)) ≤ Dm := by
      rw [hDm]; exact hDlow
    have hDmpos : 0 < Dm := by
      have h1r : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_trans (by norm_num) hr2)
      have h1d : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
      have hlogpos : (0:ℝ) < Real.log (2 * (r:ℝ) * (dK K : ℝ)) :=
        Real.log_pos (by nlinarith)
      have hpos : (0:ℝ) < 2 * (r:ℝ)^r * 32^(r+1) * (dK K : ℝ) *
          Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by positivity
      linarith only [hDlow', hpos]
    have hacDpos : (0:ℝ) < acD K σ := by rw [← hDm]; exact hDmpos
    obtain ⟨hΞinv87, hΞ535, hξr1le, hξjge, h2Ξge⟩ := num_xi hr2
    have h2Ξge' : 1.07 ≤ 2 * Ξ := by rw [hΞ, hξ]; exact h2Ξge
    have hSJ_eq : SJv = (Ξ⁻¹)^J * S₀ := by
      rw [hSJv, hS₀, hΞ]
      exact bwLocal492_SJ_eq K r b v J
    have hTJ_eq : TJv = Ξ^J * T₀ := by
      rw [hTJv, hT₀, hΞ]
      exact bwLocal492_TJ_eq K σ J
    have hT0nn : (0:ℝ) ≤ T₀ := by rw [hT₀]; positivity
    have hS0nn : (0:ℝ) ≤ S₀ := by rw [hS₀]; positivity
    have hSJv608 : (608:ℝ) ≤ SJv := by
      have h1 : (1:ℝ) ≤ (Ξ⁻¹)^J := one_le_pow₀ (by rw [one_le_inv₀ hΞpos]; exact hΞle1)
      rw [hSJ_eq]
      nlinarith only [h1, hS608']
    have hXnn : (0:ℝ) ≤ Sp := by rw [hSp]; positivity
    have hXle : (X:ℝ) ≤ Sp := by show (⌊Sp⌋₊ : ℝ) ≤ Sp; exact Nat.floor_le hXnn
    have hXlt : Sp < (X:ℝ) + 1 := by show Sp < (⌊Sp⌋₊ : ℝ) + 1; exact Nat.lt_floor_add_one Sp
    have h2r : (2:ℝ) ≤ 2^(r-1) := by
      have hle : (1:ℕ) ≤ r - 1 := by omega
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
      have h2 : (2:ℝ)^(1:ℕ) ≤ (2:ℝ)^(r-1) := by exact_mod_cast this
      simpa using h2
    have hSp_ge : 2 * SJv ≤ Sp := by rw [hSp]; nlinarith only [h2r, hSJv608]
    have hX1 : 1 ≤ X := by
      have h : (1:ℝ) < (X:ℝ) + 1 := by
        have hSp1 : (1:ℝ) ≤ Sp := by nlinarith only [hSJv608, hSp_ge]
        linarith [hXlt]
      have h' : (1:ℕ) < X + 1 := by exact_mod_cast h
      omega
    have hSp_le' : Sp ≤ (X:ℝ) + 1 := le_of_lt hXlt
    have hTJnn : (0:ℝ) ≤ TJv := by rw [hTJ_eq]; positivity
    have hTp_le : (Tp:ℝ) ≤ (1 - ξ) * ξ ^ (r - 1) * TJv := by
      rw [hTp]
      refine Nat.floor_le ?_
      exact mul_nonneg (mul_nonneg (by linarith [hξle1]) (pow_nonneg hξpos.le _)) hTJnn
    have hTp_lt : (1 - ξ) * ξ ^ (r - 1) * TJv < (Tp:ℝ) + 1 := by
      rw [hTp]; exact Nat.lt_floor_add_one _
    have hTpnn : (0:ℝ) ≤ (Tp:ℝ) := by positivity
    have hZmem : ∀ l ∈ ZZ, ((|l| : ℤ) : ℝ) ≤ (X:ℝ) := by
      intro l hl
      rw [hZZ, Finset.mem_Icc] at hl
      have h1 : |l| ≤ (X:ℤ) := by
        rw [abs_le]; exact ⟨by linarith [hl.1], hl.2⟩
      exact_mod_cast h1
    have hZmem' : ∀ l ∈ ZZ, |l| ≤ (X:ℤ) := by
      intro l hl
      rw [hZZ, Finset.mem_Icc] at hl
      rw [abs_le]; exact ⟨by linarith [hl.1], hl.2⟩
    have hcard : (ZZ.card : ℝ) = 2 * (X:ℝ) + 1 := by
      rw [hZZ]
      have h1 : (Finset.Icc (-(X:ℤ)) (X:ℤ)).card = (2 * X + 1 : ℕ) := by
        rw [Int.card_Icc, show (X:ℤ) + 1 - (-(X:ℤ)) = 2 * (X:ℤ) + 1 by ring]
        have h2 : ((2 * (X:ℤ) + 1).toNat : ℤ) = 2 * (X:ℤ) + 1 :=
          Int.toNat_of_nonneg (by omega)
        omega
      rw [h1]
      push_cast
      ring
    have hsc_norm : ‖sc‖ = ((|s| : ℤ) : ℝ) / 2 := by
      rw [hsc, norm_div, Complex.norm_intCast, ← Int.cast_abs]
      norm_num
    have hsc_le : ‖sc‖ ≤ 2 * SJv := by
      rw [hsc_norm]
      have h1 : ((|s| : ℤ) : ℝ) ≤ 4 * SJv := hs
      linarith only [h1]
    have hs18 : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 4 * acS K r b v := by
      have h1 : ((|s| : ℤ) : ℝ) ≤ 4 * ((Ξ⁻¹)^J * S₀) := by
        have h1a : ((|s| : ℤ) : ℝ) ≤ 4 * SJv := hs
        linarith only [h1a, hSJ_eq]
      have h2 : (Ξ⁻¹ / 2 : ℝ) ^ J ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        have heq : Ξ⁻¹ / 2 = (2*Ξ)⁻¹ := by rw [div_eq_mul_inv, mul_comm, ← mul_inv, mul_comm]
        rw [heq, inv_le_one₀ (by positivity)]
        linarith only [h2Ξge']
      have h5 : (Ξ⁻¹)^J ≤ 2^J := by
        have h6 : (Ξ⁻¹)^J / 2^J ≤ 1 := by rw [← div_pow]; exact h2
        rwa [div_le_one (by positivity)] at h6
      have h4 : ((Ξ⁻¹)^J * S₀) / 2^J ≤ S₀ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [h5, hS0nn]
      have h3 : 4 * ((Ξ⁻¹)^J * S₀) / 2^J ≤ 4 * acS K r b v := by
        rw [show 4 * ((Ξ⁻¹)^J * S₀) / 2^J = 4 * (((Ξ⁻¹)^J * S₀) / 2^J) by ring]
        rw [hS₀]
        linarith only [h4]
      have h7 : ((|s| : ℤ) : ℝ) / 2^J ≤ 4 * ((Ξ⁻¹)^J * S₀) / 2^J :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith only [h7, h3]
    have ht1 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ ξ ^ r * TJv := by
      simpa only [hξ, hTJv] using ht
    have ht2 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ ξ ^ (r - 1) * TJv := by
      have hp : ξ ^ r ≤ ξ ^ (r - 1) := pow_le_pow_of_le_one hξpos.le hξle1 (by omega)
      nlinarith only [ht1, hp, hTJnn]
    have hTst1' : ξ ^ r * TJv ≤ acT K σ := by
      rw [← hT₀, hTJ_eq]
      have hp : Ξ ^ (J+1) ≤ 1 := pow_le_one₀ hΞpos.le hΞle1
      calc ξ ^ r * (Ξ ^ J * T₀) = Ξ ^ (J+1) * T₀ := by rw [← hΞ, pow_succ']; ring
        _ ≤ T₀ := by nlinarith only [hp, hT0nn]
    -- ============ U from est18 ============
    have hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ‖f sc‖ * Real.exp U := by
      intro z hz
      have h18 := est18 H J hJ μ (ξ ^ r * TJv) hTst1' t0 t ht1 s hs18
        (by rw [← hsc]; exact hgsc) z
      simpa only [hf, hsc, hUdef, hdd, hhh, hS₀, hDm, hz] using h18
    -- ============ V from est22 ============
    have hV : ∀ l ∈ ZZ, ∀ m ≤ Tp, ‖taylorC f m (l:ℂ)‖ ≤ ‖f sc‖ * Real.exp V := by
      intro l hl m hm
      have hlX : ((|l| : ℤ) : ℝ) ≤ (X:ℝ) := hZmem l hl
      have hnl : ‖((l:ℂ))‖ ≤ (X:ℝ) := by
        rw [Complex.norm_intCast, ← Int.cast_abs]; exact hlX
      have hsumT : (Tp:ℝ) + ξ ^ r * TJv ≤ ξ ^ (r-1) * TJv := by
        have hp : ξ ^ r = ξ ^ (r-1) * ξ := by
          conv_lhs => rw [show r = (r-1) + 1 by omega]
          rw [pow_succ', mul_comm]
        have hp2 : ξ * ξ ^ (r-1) = ξ ^ r := by rw [mul_comm, ← hp]
        have hkey : (1 - ξ) * ξ ^ (r-1) * TJv = ξ ^ (r-1) * TJv - ξ ^ r * TJv := by
          rw [← hp2]; ring
        linarith only [hTp_le, hkey]
      have hTst2 : ξ ^ (r - 1) * TJv ≤ acT K σ := by
        rw [← hT₀, hTJ_eq]
        have hp : Ξ ^ J ≤ 1 := pow_le_one₀ hΞpos.le hΞle1
        have hξr1 : ξ ^ (r-1) ≤ 1 := pow_le_one₀ hξpos.le hξle1
        have hT0' : Ξ ^ J * T₀ ≤ T₀ := by nlinarith only [hp, hT0nn]
        have h1 := mul_le_mul hξr1 hT0' (mul_nonneg (pow_nonneg hΞpos.le J) hT0nn)
          (by norm_num : (0:ℝ) ≤ 1)
        linarith only [h1]
      have hv22 : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ),
          ((t0' + ∑ mm, t' mm : ℕ) : ℝ) ≤ (Tp:ℝ) + ξ ^ r * TJv →
          acg φ α b k L ι v σ p J μ t0' t' ((l:ℂ)) = 0 := by
        intro t0' t' hlt
        have h2 : ((|l| : ℤ) : ℝ) ≤ 2 ^ (r - 1) * SJ K r b v J := by
          have h2a : 2 ^ (r-1) * SJ K r b v J = Sp := by rw [← hSp]
          rw [h2a]
          linarith only [hlX, hXle]
        have h3 : ((t0' + ∑ mm, t' mm : ℕ) : ℝ) ≤ pxi r ^ (r - 1) * TJ K σ J := by
          have h3a : pxi r ^ (r-1) * TJ K σ J = ξ ^ (r-1) * TJv := by rw [hξ, hTJv]
          rw [h3a]
          linarith only [hlt, hsumT]
        have hres := hvan l h2 t0' t' h3
        simpa only [Nat.cast_one, div_one] using hres
      have h22 := est22 H J hJ μ (ξ^(r-1)*TJv) hTst2 (Tp:ℝ) (ξ^r*TJv) hTpnn hsumT
        ((l:ℂ)) hv22 t0 t ht1 m (by exact_mod_cast hm) s hs18 (by rw [← hsc]; exact hgsc)
      have h22' : ‖taylorC f m (l:ℂ)‖ ≤ ‖f sc‖ * Real.exp (2^r *
          ((dK K : ℝ) * (acH K b v : ℝ) * (ξ^(r-1)*TJv) - 7.893 * acS K r b v * acD K σ +
            1.01 * ((‖((l:ℂ))‖ / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J) * acD K σ + kumJ K b v σ J)) := by
        simpa only [hf, hsc] using h22
      refine le_trans h22' ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hml : (‖((l:ℂ))‖ / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J ≤
          ((X:ℝ) / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J := by
        apply div_le_div_of_nonneg_right _ (pow_pos (by norm_num : (0:ℝ) < 2) J).le
        exact add_le_add (div_le_div_of_nonneg_right hnl
          (pow_pos (by norm_num : (0:ℝ) < 2) r).le) le_rfl
      have hExp : 2^r * ((dK K : ℝ) * (acH K b v : ℝ) * (ξ^(r-1)*TJv) -
            7.893 * acS K r b v * acD K σ +
            1.01 * ((‖((l:ℂ))‖ / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J) * acD K σ + kumJ K b v σ J)
          ≤ 2^r * ((dK K : ℝ) * (acH K b v : ℝ) * (ξ^(r-1)*TJv) -
            7.893 * acS K r b v * acD K σ +
            1.01 * (((X:ℝ) / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J) * acD K σ + kumJ K b v σ J) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2^r)
        have h3 := mul_le_mul_of_nonneg_right hml (by positivity : (0:ℝ) ≤ acD K σ)
        nlinarith only [h3]
      rw [hVdef, hdd, hhh, hS₀, hDm]
      exact hExp
    -- ============ W from (23) ============
    have hWnum : ‖∏ l ∈ ZZ, bfac R l sc ^ (Tp + 1)‖ ≤ Real.exp (-W) := by
      have h1 : ∏ l ∈ ZZ, bfac R l sc ^ (Tp + 1) = (bprod R X sc) ^ (Tp + 1) := by
        rw [hZZ, hR, bprod, Finset.prod_pow]
      have hscR : sc = ((((s:ℤ):ℝ)/2 : ℝ) : ℂ) := by rw [hsc]; push_cast; ring
      have hx' : |(((s:ℤ):ℝ)/2)| ≤ (X:ℝ) + 1 := by
        have h1' : ((|s| : ℤ) : ℝ) ≤ 4 * SJv := hs
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ← Int.cast_abs]
        linarith only [h1', hSp_ge, hSp_le']
      have hbpos := bwLocal492_bprod_pow_le_exp' X Tp (((s:ℤ):ℝ)/2) hX1 hx'
      have hgoal : ‖(bprod R X sc) ^ (Tp + 1)‖ ≤ Real.exp (-W) := by
        rw [hR, hscR]
        have hWneg : -W = -((2 * (X:ℝ) + 1) * ((Tp:ℝ) + 1) * Real.log 7.2) + 3 * ((Tp:ℝ) + 1) := by
          rw [hWdef]; ring
        rw [hWneg]
        exact hbpos
      rwa [h1]
    -- ============ Y from (24) ============
    have hYnum : ∀ l ∈ ZZ, ∀ z : ℂ, ‖z - (l:ℂ)‖ = (1/3:ℝ) →
        ‖∏ l' ∈ ZZ, bfac R l' sc ^ (Tp + 1)‖ ≤
          ‖∏ l' ∈ ZZ, bfac R l' z ^ (Tp + 1)‖ * Real.exp Y := by
      intro l hl z hz
      have hlX : |l| ≤ (X:ℤ) := hZmem' l hl
      have hscR : sc = ((((s:ℤ):ℝ)/2 : ℝ) : ℂ) := by rw [hsc]; push_cast; ring
      have hx' : |(((s:ℤ):ℝ)/2)| ≤ (X:ℝ) + 1 := by
        have h1' : ((|s| : ℤ) : ℝ) ≤ 4 * SJv := hs
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ← Int.cast_abs]
        linarith only [h1', hSp_ge, hSp_le']
      have hb := bwLocal492_bprod_ratio_pow_le' X Tp (((s:ℤ):ℝ)/2) z l (1/3) hX1 (by norm_num) (by norm_num)
        hx' hlX hz
      have h1a : ∏ l' ∈ ZZ, bfac R l' sc ^ (Tp + 1) = (bprod R X sc) ^ (Tp + 1) := by
        rw [hZZ, hR, bprod, Finset.prod_pow]
      have h1b : ∏ l' ∈ ZZ, bfac R l' z ^ (Tp + 1) = (bprod R X z) ^ (Tp + 1) := by
        rw [hZZ, hR, bprod, Finset.prod_pow]
      have hgoal : ‖(bprod R X sc) ^ (Tp + 1)‖ ≤
          ‖(bprod R X z) ^ (Tp + 1)‖ * Real.exp Y := by
        rw [hR, hscR, hYdef]
        exact hb
      rwa [h1a, h1b]
    -- ============ f sc ≠ 0 from est_f_ge_half_g ============
    have hfg : ‖acg φ α b k L ι v σ p J μ t0 t sc‖ ≤ 2 * ‖acf φ α b k L ι v σ p J μ t0 t sc‖ := by
      have h := (est_f_ge_half_g H J hJ μ (ξ ^ r * TJv) hTst1' t0 t ht1 s).2 hs18
      rwa [← hsc] at h
    have hfsc : f sc ≠ 0 := by
      intro hzero
      have h1 : ‖acf φ α b k L ι v σ p J μ t0 t sc‖ = 0 := by rw [← hf, hzero, norm_zero]
      have h2 : ‖acg φ α b k L ι v σ p J μ t0 t sc‖ = 0 := by
        have h3 := hfg
        rw [h1, mul_zero] at h3
        exact le_antisymm h3 (norm_nonneg _)
      exact hgsc (norm_eq_zero.mp h2)
    have hh19' : (19:ℝ) ≤ hh := by rw [hhh]; exact_mod_cast hh19
    have hJ50 : (J:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
      have h := hJ
      have h' : (J:ℝ) ≤ ((pI r (dK K) : ℕ) : ℝ) := by exact_mod_cast h
      have h'' : ((pI r (dK K) : ℕ) : ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
        have hlogpos : (0:ℝ) < Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
          have h1r : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_trans (by norm_num) hr2)
          have h1d : (1:ℝ) ≤ (dK K:ℝ) := by exact_mod_cast hd1
          exact Real.log_pos (by nlinarith only [h1r, h1d])
        have hfl := Nat.floor_le (show (0:ℝ) ≤ 50 * Real.log (2 * (r:ℝ) * (dK K:ℝ)) by positivity)
        simpa only [pI] using hfl
      linarith only [h', h'']
    -- ============ the two numerical conditions ============
    have hDmpos' := hDmpos
    have hX1'' : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    have hδpos : 0 < δ := by
      have h1 : ‖sc‖ ≤ R/2 := by
        rw [hR]
        have h2 : (X:ℝ) + 1 ≤ 7.2 * (X:ℝ) / 2 := by nlinarith only [hX1'']
        linarith only [hsc_le, hSp_ge, hSp_le', h2]
      rw [hδ]; linarith
    have hδge : R/2 ≤ δ := by
      rw [hδ, hR]
      have h2 : (X:ℝ) + 1 ≤ 7.2 * (X:ℝ) / 2 := by nlinarith only [hX1'']
      linarith only [hsc_le, hSp_ge, hSp_le', h2]
    have hsc_norm' : ((|s| : ℤ) : ℝ) / 2 ≤ 2 * (Ξ⁻¹)^J * S₀ := by
      have h := hsc_le
      rw [hsc_norm, hSJ_eq] at h
      simpa only [mul_assoc] using h
    -- the exact vocabulary of the numeric lemmas
    have hXleΞ : (X:ℝ) ≤ 2^(r-1) * (Ξ⁻¹)^J * S₀ := by
      have h := hXle
      rw [hSp] at h
      rw [hSJ_eq] at h
      simpa only [mul_assoc] using h
    have hXltΞ : 2^(r-1) * (Ξ⁻¹)^J * S₀ < (X:ℝ) + 1 := by
      have h := hXlt
      rw [hSp] at h
      rw [hSJ_eq] at h
      simpa only [mul_assoc] using h
    have hTpleΞ : (Tp:ℝ) ≤ (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) := by
      have h := hTp_le
      rw [hTJ_eq] at h
      exact h
    have hTpltΞ : (1-ξ) * ξ^(r-1) * (Ξ^J * T₀) < (Tp:ℝ) + 1 := by
      have h := hTp_lt
      rw [hTJ_eq] at h
      exact h
    have hδgeΞ : 3.6 * (X:ℝ) ≤ δ := by
      have h := hδge
      rw [hR] at h
      linarith only [h]
    have hξS : (1 - ξ) * S₀ = 8.576 * (dK K : ℝ) * hh := by
      have hr0 : (r:ℝ) ≠ 0 := by positivity
      have h1 : (1 - ξ) = 0.536 / (r:ℝ) := by
        rw [hξ]; simp only [pxi]; ring
      have h2 : S₀ = 16 * (r:ℝ) * (dK K : ℝ) * (acH K b v : ℝ) := by
        rw [hS₀]; simp only [acS, pS]; push_cast; ring
      rw [h1, h2, hhh]
      field_simp
      ring
    -- U bound
    have hUbound : U ≤ 2^r * ((dK K : ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
        1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm) := by
      have key : (dK K : ℝ) * hh * (ξ^r * TJv) = (dK K : ℝ) * hh * (Ξ^(J+1) * T₀) := by
        rw [hTJ_eq, ← hΞ, pow_succ']; ring
      have hkum : kumJ K b v σ J =
          0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm := by
        rw [kumJ, hS₀, hDm]
      have hthird : 1.008 * ((R / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * Dm ≤
          1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm := by
        have h1 : R / 2^r + ((|s| : ℤ) : ℝ) / 2 ≤ 7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀ := by
          rw [hR]; linarith only [hsc_norm']
        have h2 : (0:ℝ) < 2^J := by positivity
        have h3 : (R / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J ≤
            (7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J :=
          div_le_div_of_nonneg_right h1 h2.le
        have h4 : (0:ℝ) ≤ Dm := le_of_lt hDmpos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4
      rw [hUdef, hdd, hkum, key]
      have hbr : (dK K : ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
            1.008 * ((R / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J) * Dm +
            0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm
          ≤ (dK K : ℝ) * hh * (Ξ^(J+1) * T₀) + 1.087 * S₀ * Dm +
            1.008 * ((7.2 * (X:ℝ) / 2^r + 2 * (Ξ⁻¹)^J * S₀) / 2^J) * Dm +
            0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm := by
        linarith only [hthird]
      exact mul_le_mul_of_nonneg_left hbr (by positivity : (0:ℝ) ≤ 2^r)
    -- V bound
    have hVbound : V ≤ 2^r * ((dK K : ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) - 7.893 * S₀ * Dm +
        1.01 * (2.5 * (Ξ⁻¹)^J * S₀ / 2^J) * Dm +
        0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm) := by
      have key : (dK K : ℝ) * hh * (ξ^(r-1) * TJv) = (dK K : ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) := by
        rw [hTJ_eq]
      have hkum : kumJ K b v σ J =
          0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm := by
        rw [kumJ, hS₀, hDm]
      have hthird : 1.01 * (((X : ℝ) / 2 ^ r + ((|s| : ℤ) : ℝ) / 2) / 2 ^ J) * Dm ≤
          1.01 * (2.5 * (Ξ⁻¹)^J * S₀ / 2^J) * Dm := by
        have h1 : (X:ℝ) / 2^r + ((|s| : ℤ) : ℝ) / 2 ≤ 2.5 * (Ξ⁻¹)^J * S₀ := by
          have h2 : (X:ℝ) / 2^r ≤ (Ξ⁻¹)^J * S₀ / 2 := by
            rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2^r) (by norm_num : (0:ℝ) < 2)]
            have h2r' : (2:ℝ)^r = 2^(r-1) * 2 := by
              conv_lhs => rw [show r = (r-1) + 1 by omega]
              rw [pow_succ', mul_comm]
            nlinarith [hXleΞ, h2r']
          linarith only [h2, hsc_norm']
        have h2 : (0:ℝ) < 2^J := by positivity
        have h3 : ((X:ℝ) / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J ≤ 2.5 * (Ξ⁻¹)^J * S₀ / 2^J :=
          div_le_div_of_nonneg_right h1 h2.le
        have h4 : (0:ℝ) ≤ Dm := le_of_lt hDmpos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4
      rw [hVdef, hdd, hkum, key]
      have hbr : (dK K : ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) - 7.893 * S₀ * Dm +
            1.01 * (((X:ℝ) / 2^r + ((|s| : ℤ) : ℝ) / 2) / 2^J) * Dm +
            0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm
          ≤ (dK K : ℝ) * hh * (ξ^(r-1) * (Ξ^J * T₀)) - 7.893 * S₀ * Dm +
            1.01 * (2.5 * (Ξ⁻¹)^J * S₀ / 2^J) * Dm +
            0.044 * J / Real.log (2*(r:ℝ)*(dK K : ℝ)) * S₀ * Dm := by
        linarith only [hthird]
      exact mul_le_mul_of_nonneg_left hbr (by positivity : (0:ℝ) ≤ 2^r)
    -- Y bound
    have hYbound : Y ≤ ((Tp:ℝ) + 1) * (2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) +
        2 * Real.log (2^(r-1) * (Ξ⁻¹)^J * S₀) +
        Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + 3) := by
      rw [hYdef]
      have hSp_pos : 0 < 2^(r-1) * (Ξ⁻¹)^J * S₀ := by
        have h1 : (1:ℝ) ≤ 2^(r-1) := by nlinarith only [h2r]
        have h2 : (0:ℝ) < (Ξ⁻¹)^J := by positivity
        nlinarith [h1, h2, hS608']
      have hlog : Real.log (X:ℝ) ≤ Real.log (2^(r-1) * (Ξ⁻¹)^J * S₀) := by
        apply Real.log_le_log (by positivity)
        exact hXleΞ
      have hlogX : Real.log ((X:ℝ)^2) = 2 * Real.log (X:ℝ) := by
        rw [Real.log_pow]; push_cast; ring
      have hXb : 2 * (X:ℝ) ≤ 2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) := by linarith only [hXleΞ]
      have hmul : Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2 * (X:ℝ)^2 * Real.exp (2*(X:ℝ))) =
          Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + Real.log ((X:ℝ)^2) +
          Real.log (Real.exp (2*(X:ℝ))) := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity)]
      rw [hmul, hlogX, Real.log_exp]
      have hTpnn : (0:ℝ) ≤ (Tp:ℝ) + 1 := by positivity
      have hkey : Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + 2 * Real.log (X:ℝ) +
          2 * (X:ℝ) + 3 ≤
          2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) + 2 * Real.log (2^(r-1) * (Ξ⁻¹)^J * S₀) +
          Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + 3 := by
        linarith only [hlog, hXb]
      have hgoal : ((Tp:ℝ) + 1) * (Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) +
          2 * Real.log (X:ℝ) + 2 * (X:ℝ) + 3) ≤
          ((Tp:ℝ) + 1) * (2 * (2^(r-1) * (Ξ⁻¹)^J * S₀) +
          2 * Real.log (2^(r-1) * (Ξ⁻¹)^J * S₀) +
          Real.log ((2*Real.pi*(1/3:ℝ))⁻¹ * (1-1/3)⁻¹^2) + 3) :=
        mul_le_mul_of_nonneg_left hkey hTpnn
      push_cast
      exact hgoal
    -- apply the numeric lemmas
    have h1num : Real.log (R / δ) + U - W < -Real.log 2 := by
      have h := half_num_J (ξ := ξ) (Ξ := Ξ) (S₀ := S₀) (Dm := Dm) (T₀ := T₀) (hh := hh)
        (δ := δ) (X := X) (Tp := Tp)
        hr2 hd1 J hJ50 hξ hΞ hS608' hDmpos hT0nn hh19'
        hDlow' hT1' hT2' hT3' hξS hXleΞ hXltΞ hTpleΞ hTpltΞ hδgeΞ hδpos
      have hW' : W = (2 * (X:ℝ) + 1) * ((Tp:ℝ) + 1) * Real.log 7.2 - 3 * ((Tp:ℝ) + 1) := hWdef
      rw [hR]
      linarith only [h, hUbound, hW']
    have h2num : Real.log ((ZZ.card : ℝ) * ((Tp:ℝ) + 1)) +
        Real.log ((1/3:ℝ) / ((1/2:ℝ) - 1/3)) + V + Y < -Real.log 2 := by
      have hlog2 : Real.log ((1/3:ℝ) / ((1/2:ℝ) - 1/3)) = Real.log 2 := by norm_num
      have hq0 : (0:ℝ) ≤ (Ξ⁻¹)^J / Dm :=
        div_nonneg (le_of_lt (pow_pos (inv_pos.mpr hΞpos) J)) (le_of_lt hDmpos)
      have hq1 : (Ξ⁻¹)^J / Dm ≤ (2*Ξ)⁻¹^J / (r:ℝ) := by
        obtain ⟨j, hj⟩ := hnd
        have hjr : ((pDj r (dK K) σ j : ℕ) : ℝ) ≤ Dm / (r:ℝ) := by
          have := hDjr j; rw [hDm]; exact this
        have hrpos : (0:ℝ) < (r:ℝ) := by positivity
        have h2Jpos : (0:ℝ) < 2^J := by positivity
        have hr2J : (r:ℝ) * 2^J ≤ Dm := by
          have h1 : (r:ℝ) * 2^J ≤ (r:ℝ) * (Dm / (r:ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hj hjr) hrpos.le
          rwa [mul_div_cancel₀ _ hrpos.ne'] at h1
        have hΞinv : (0:ℝ) < (Ξ⁻¹)^J := pow_pos (inv_pos.mpr hΞpos) J
        have h2Ξinv : (2*Ξ)⁻¹^J = (2:ℝ)⁻¹^J * (Ξ⁻¹)^J := by rw [mul_inv, mul_pow, mul_comm]
        have h1 : (2:ℝ)^J * (2:ℝ)⁻¹^J = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_pow]
        have hkey : (r:ℝ) ≤ (2:ℝ)⁻¹^J * Dm := by
          have hm := mul_le_mul_of_nonneg_right hr2J (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹^J)
          have h2 : ((r:ℝ) * 2^J) * (2:ℝ)⁻¹^J = (r:ℝ) := by rw [mul_assoc, h1, mul_one]
          rw [h2, mul_comm] at hm
          exact hm
        rw [h2Ξinv, div_le_div_iff₀ hDmpos hrpos]
        nlinarith only [hkey, hΞinv]
      have hq2 : (Ξ⁻¹)^J / Dm ≤ (Ξ⁻¹)^J /
          (2 * (r:ℝ)^r * 32^(r+1) * (dK K:ℝ) * Real.log (2*(r:ℝ)*(dK K:ℝ))) := by
        have hlowpos : (0:ℝ) < 2 * (r:ℝ)^r * 32^(r+1) * (dK K:ℝ) * Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
          have hlogpos : (0:ℝ) < Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
            have h1r : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_trans (by norm_num) hr2)
            have h1d : (1:ℝ) ≤ (dK K:ℝ) := by exact_mod_cast hd1
            exact Real.log_pos (by nlinarith only [h1r, h1d])
          positivity
        rw [div_le_div_iff₀ hDmpos hlowpos]
        have hΞinvnn : (0:ℝ) ≤ (Ξ⁻¹)^J := le_of_lt (pow_pos (inv_pos.mpr hΞpos) J)
        nlinarith [hDlow', hΞinvnn]
      have h := half_num_I (ξ := ξ) (Ξ := Ξ) (S₀ := S₀) (Dm := Dm) (T₀ := T₀) (hh := hh)
        (X := X) (Tp := Tp) (q := (Ξ⁻¹)^J / Dm)
        hr2 hd1 J hJ50 hξ hΞ hS608' hDmpos hT0nn hh19'
        hDlow' hT1' hT2' hT3' rfl hq0 hq1 hq2 hXleΞ hXltΞ hTpleΞ hTpltΞ
      rw [hcard, hlog2]
      linarith only [h, hVbound, hYbound]
    -- ============ the hypotheses of extrap_core ============
    have hZcond : ∀ l ∈ ZZ, ((|l| : ℤ) : ℝ) + 1/3 < R := by
      intro l hl
      have h1 := hZmem l hl
      have hX1' : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
      rw [hR]; nlinarith only [h1, hX1'']
    have hsR : ‖sc‖ + δ ≤ R := by rw [hδ]; linarith
    have hsZcond : ∀ l ∈ ZZ, (1/2:ℝ) ≤ ‖sc - (l:ℂ)‖ := by
      intro l hl
      have hne : s - 2*l ≠ 0 := by
        intro hcon
        have he : s = l + l := by omega
        obtain ⟨mm, hm⟩ := hodd
        omega
      have hge : (1:ℝ) ≤ ((|s - 2*l| : ℤ) : ℝ) := by
        have h1 : (1:ℤ) ≤ |s - 2*l| := Int.one_le_abs hne
        exact_mod_cast h1
      rw [hsc, show (s:ℂ)/2 - (l:ℂ) = (((s - 2*l : ℤ)):ℂ)/2 by push_cast; ring]
      rw [norm_div, Complex.norm_intCast, ← Int.cast_abs]
      rw [show ‖(2:ℂ)‖ = 2 by norm_num]
      linarith only [hge]
    have hdis : Differentiable ℂ f := by
      rw [hf]
      exact differentiable_fAt (ellM φ α b k v L) (QJ φ b k L ι v σ p J μ t0 t)
    exact hfsc (extrap_core f hdis R (1/3) (1/2) δ (by norm_num) (by norm_num) ZZ hZcond Tp sc
      hδpos hsR (by norm_num) hsZcond U V W Y hU hV hWnum hYnum h1num h2num)

end Work.BW
end
