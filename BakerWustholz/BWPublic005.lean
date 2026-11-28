/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic004
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.MvPolynomial.Funext
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.sysRow_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic bound for the `Θ`-term: `(D₀+1)·(3+log(2+16rd)) ≤ 0.2137·11.75·r·D`
with `D₀ = pD0 r d σ`, `D = pD r d σ`, under `σ_j ≥ 1/d`.

Write `A = (32rd)^{r+1}∏σ_j`; then `r·D = 2·A·log(2rd)`, `D₀ ≤ A` and `A ≥ 262144`. -/
theorem pD0_arith {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 ≤ (d : ℝ) * σ j) :
    ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r : ℝ) * (d : ℝ)))
      ≤ 0.2137 * (11.75 * (r : ℝ) * pD r d σ) := by
  have hR2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hRnn : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hdne : (d:ℝ) ≠ 0 := ne_of_gt hdpos
  have hσpos : ∀ j, 0 < σ j := by intro j; have h := hσ j; nlinarith [hdpos]
  have hPnn : 0 ≤ ∏ j, σ j := Finset.prod_nonneg (fun j _ => (hσpos j).le)
  have hLpos : 0 < Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    apply Real.log_pos; nlinarith
  have hDnn : 0 ≤ pD r d σ := by
    unfold pD
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hRnn r))
      (pow_nonneg (by positivity) (r+1))) (le_of_lt hLpos)) hPnn
  set A : ℝ := (32 * (r:ℝ) * (d:ℝ))^(r+1) * ∏ j, σ j with hA
  have hApos : 0 < A := by
    rw [hA]
    exact mul_pos (pow_pos (by positivity) _) (Finset.prod_pos (fun j _ => hσpos j))
  have hrel : (r:ℝ) * pD r d σ = 2 * A * Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    rw [hA]
    unfold pD
    have hpow : (32*(r:ℝ)*(d:ℝ))^(r+1) = (32*(d:ℝ))^(r+1) * (r:ℝ)^(r+1) := by
      rw [show (32*(r:ℝ)*(d:ℝ)) = (32*(d:ℝ))*(r:ℝ) by ring, mul_pow]
    rw [hpow, show (r:ℝ)^(r+1) = (r:ℝ)^r * (r:ℝ) from pow_succ _ _]
    ring
  have hpD0le : (pD0 r d σ : ℝ) ≤ A := by
    have h1 : (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*(r:ℝ)*(d:ℝ))) := by
      unfold pD0
      exact Nat.floor_le (by apply div_nonneg (mul_nonneg hRnn hDnn); positivity)
    have h2 : (r:ℝ) * pD r d σ / (2 * Real.log (2*(r:ℝ)*(d:ℝ))) = A := by
      rw [hrel]
      rw [show 2 * A * Real.log (2*(r:ℝ)*(d:ℝ)) = A * (2 * Real.log (2*(r:ℝ)*(d:ℝ))) by ring]
      rw [mul_div_cancel_right₀ A (by positivity)]
    linarith [h1, h2]
  have hAge : (262144:ℝ) ≤ A := by
    rw [hA]
    have hPsig : (1/(d:ℝ))^r ≤ ∏ j, σ j := by
      have h1 : ∀ j ∈ (Finset.univ : Finset (Fin r)), (1/(d:ℝ)) ≤ σ j := by
        intro j _
        rw [div_le_iff₀ hdpos]
        nlinarith [hσ j]
      have := Finset.prod_le_prod (fun j _ => by positivity) h1
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    have h1 : (32*(r:ℝ)*(d:ℝ))^(r+1) * (1/(d:ℝ))^r ≤ (32*(r:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j :=
      mul_le_mul_of_nonneg_left hPsig (pow_nonneg (by positivity) _)
    have hpow1 : (32*(r:ℝ)*(d:ℝ))^(r+1) = 32^(r+1) * (r:ℝ)^(r+1) * (d:ℝ)^(r+1) := by
      rw [show (32*(r:ℝ)*(d:ℝ)) = 32 * (r:ℝ) * (d:ℝ) from rfl, mul_pow, mul_pow]
    have hdv : (d:ℝ)^(r+1) * (1/(d:ℝ))^r = (d:ℝ) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, pow_succ']
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hdne)]
    have hval : (32*(r:ℝ)*(d:ℝ))^(r+1) * (1/(d:ℝ))^r = 32^(r+1) * (r:ℝ)^(r+1) * (d:ℝ) := by
      rw [hpow1,
        show 32^(r+1) * (r:ℝ)^(r+1) * (d:ℝ)^(r+1) * (1/(d:ℝ))^r
            = 32^(r+1) * (r:ℝ)^(r+1) * ((d:ℝ)^(r+1) * (1/(d:ℝ))^r) by ring, hdv]
    have h2 : (262144:ℝ) ≤ (32*(r:ℝ)*(d:ℝ))^(r+1) * (1/(d:ℝ))^r := by
      rw [hval]
      have e1 : (32:ℝ)^3 ≤ 32^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ r+1)
      have e2 : (2:ℝ)^3 ≤ (r:ℝ)^(r+1) := by
        have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR2 (r+1)
        have hb : (2:ℝ)^3 ≤ 2^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ r+1)
        linarith
      have h32 : (0:ℝ) < 32^(r+1) := pow_pos (by norm_num) _
      have hrr : (0:ℝ) < (r:ℝ)^(r+1) := pow_pos (by linarith) _
      have hm1 : (32:ℝ)^3 * 2^3 ≤ 32^(r+1) * (r:ℝ)^(r+1) :=
        mul_le_mul e1 e2 (by norm_num) (le_of_lt h32)
      have hm2 : (32:ℝ)^3 * 2^3 * 1 ≤ 32^(r+1) * (r:ℝ)^(r+1) * (d:ℝ) :=
        mul_le_mul hm1 hd1 (by norm_num) (mul_nonneg (le_of_lt h32) (le_of_lt hrr))
      linarith [hm2]
    linarith [h1, h2]
  have hlog_rhs : 3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ)) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) + 5.4069 := by
    have hlog2ge : (0.6931:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hrdpos : 0 < (r:ℝ)*(d:ℝ) := by positivity
    have hsplit : Real.log (2*(r:ℝ)*(d:ℝ)) = Real.log 2 + Real.log ((r:ℝ)*(d:ℝ)) := by
      rw [show (2*(r:ℝ)*(d:ℝ)) = 2 * ((r:ℝ)*(d:ℝ)) by ring,
          Real.log_mul (by norm_num) (ne_of_gt hrdpos)]
    have hle18 : Real.log (2 + 16*(r:ℝ)*(d:ℝ)) ≤ Real.log 18 + Real.log ((r:ℝ)*(d:ℝ)) := by
      have h : (2:ℝ) + 16*(r:ℝ)*(d:ℝ) ≤ 18 * ((r:ℝ)*(d:ℝ)) := by nlinarith [hR2, hd1, hrdpos]
      calc Real.log (2 + 16*(r:ℝ)*(d:ℝ)) ≤ Real.log (18 * ((r:ℝ)*(d:ℝ))) :=
            Real.log_le_log (by nlinarith [hR2, hd1]) h
        _ = Real.log 18 + Real.log ((r:ℝ)*(d:ℝ)) :=
            Real.log_mul (by norm_num) (ne_of_gt hrdpos)
    have hlog18 : Real.log 18 ≤ 3.1 := by
      have h3 : Real.log 3 ≤ Real.log 2 + 1/2 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num)] at h
        linarith
      have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
        rw [show (18:ℝ) = 2 * 3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]
        ring
      have h2 := Real.log_two_lt_d9
      rw [h18]; linarith
    linarith [hle18, hlog18, hsplit]
  have hLbig : (1.3862943:ℝ) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
    have h4 : (1.3862943:ℝ) ≤ Real.log 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; linarith [Real.log_two_gt_d9]
    refine le_trans h4 ?_
    apply Real.log_le_log (by norm_num)
    nlinarith [hR2, hd1]
  have hstep3 : (1 + 1/262144) * A * (3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ)))
      ≤ 0.2137 * (11.75 * (r:ℝ) * pD r d σ) := by
    have hc : (1 + (1:ℝ)/262144) * (Real.log (2*(r:ℝ)*(d:ℝ)) + 5.4069)
        ≤ 5.02195 * Real.log (2*(r:ℝ)*(d:ℝ)) := by nlinarith [hLbig]
    calc (1 + 1/262144) * A * (3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ)))
        ≤ (1 + 1/262144) * A * (Real.log (2*(r:ℝ)*(d:ℝ)) + 5.4069) :=
          mul_le_mul_of_nonneg_left hlog_rhs (by positivity)
      _ = A * ((1 + 1/262144) * (Real.log (2*(r:ℝ)*(d:ℝ)) + 5.4069)) := by ring
      _ ≤ A * (5.02195 * Real.log (2*(r:ℝ)*(d:ℝ))) :=
          mul_le_mul_of_nonneg_left hc (le_of_lt hApos)
      _ = 0.2137 * (11.75 * (r:ℝ) * pD r d σ) := by
          rw [show (11.75 * (r:ℝ) * pD r d σ) = 11.75 * ((r:ℝ) * pD r d σ) by ring, hrel]
          ring
  have hfinal : ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ)))
      ≤ (1 + 1/262144) * A * (3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ))) := by
    have hY : (0:ℝ) ≤ 3 + Real.log (2 + 16*(r:ℝ)*(d:ℝ)) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 + 16*(r:ℝ)*(d:ℝ) by nlinarith [hR2, hd1])
      linarith
    apply mul_le_mul_of_nonneg_right _ hY
    have hAinv : 1/A ≤ 1/262144 := one_div_le_one_div_of_le (by norm_num) hAge
    calc (pD0 r d σ : ℝ) + 1 ≤ A + 1 := by linarith [hpD0le]
      _ = A * (1 + 1/A) := by rw [mul_add, mul_one, mul_one_div, div_self (ne_of_gt hApos)]
      _ ≤ A * (1 + 1/262144) :=
          mul_le_mul_of_nonneg_left (by linarith [hAinv]) (le_of_lt hApos)
      _ = (1 + 1/262144) * A := by ring
  exact le_trans hfinal hstep3

/-- Arithmetic core of the row-height bound: the logarithm of the explicit bound `M` for
`|coefRat|` is at most `1.7·h·(11.75 r D)`. Here `G0` bounds `|γ_m|`, `t0 + ∑t ≤ T`. -/
theorem sysRow_arith {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 ≤ (d : ℝ) * σ j)
    (G0 : ℝ) (hG0 : 0 ≤ G0) (hG0le : G0 ≤ 2 * Real.exp ((h : ℝ) + 1) * pD r d σ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (hsum : t0 + ∑ m, t m ≤ pT r d σ) :
    (∑ m, (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))))
      + (t0 : ℝ) * Real.log (ulcm h : ℝ)
      + (h : ℝ) * ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r : ℝ) * (d : ℝ)))
      ≤ 1.7 * (h : ℝ) * (11.75 * (r : ℝ) * pD r d σ) := by
  have hRnn : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
  have hR2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hHnn : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
  have hH19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hσpos : ∀ j, 0 < σ j := by
    intro j; have h := hσ j; nlinarith [hdpos]
  have hprod : 0 ≤ ∏ j, σ j := Finset.prod_nonneg (fun j _ => (hσpos j).le)
  have hlogpos : 0 ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    apply Real.log_nonneg; nlinarith [hR2, hd1]
  have hDnn : 0 ≤ pD r d σ := by
    unfold pD
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hRnn r))
      (pow_nonneg (by positivity) (r+1))) hlogpos) hprod
  have hTnn : 0 ≤ 11.75 * (r:ℝ) * pD r d σ :=
    mul_nonneg (mul_nonneg (by norm_num) hRnn) hDnn
  have hpT : ((pT r d σ : ℕ):ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by
    unfold pT
    exact Nat.floor_le hTnn
  have hsumR : (t0:ℝ) + ∑ m, (t m : ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by
    have h1 : (t0:ℝ) + ∑ m, (t m : ℝ) ≤ (pT r d σ : ℝ) := by exact_mod_cast hsum
    linarith [h1, hpT]
  have hSnn : (0:ℝ) ≤ ∑ m, (t m : ℝ) := by positivity
  -- Term 1
  have hGexp : G0 * Real.exp (1 - (h:ℝ)) ≤ 15 * pD r d σ := by
    have hexpnn : (0:ℝ) ≤ Real.exp (1 - (h:ℝ)) := (Real.exp_pos _).le
    have h1 : G0 * Real.exp (1 - (h:ℝ)) ≤ (2 * Real.exp ((h:ℝ) + 1) * pD r d σ) * Real.exp (1 - (h:ℝ)) :=
      mul_le_mul_of_nonneg_right hG0le hexpnn
    have hexp2 : Real.exp ((h:ℝ) + 1) * Real.exp (1 - (h:ℝ)) = Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : 2 * Real.exp 2 ≤ 15 := by
      have h1e := Real.exp_one_lt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [he2]; nlinarith [Real.exp_pos 1, h1e]
    calc G0 * Real.exp (1 - (h:ℝ))
        ≤ (2 * Real.exp ((h:ℝ) + 1) * pD r d σ) * Real.exp (1 - (h:ℝ)) := h1
      _ = 2 * pD r d σ * (Real.exp ((h:ℝ) + 1) * Real.exp (1 - (h:ℝ))) := by ring
      _ = 2 * pD r d σ * Real.exp 2 := by rw [hexp2]
      _ ≤ 15 * pD r d σ := by
          have := mul_le_mul_of_nonneg_right h2e hDnn
          nlinarith [this]
  have hB1 : (∑ m, (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))))
      ≤ (h:ℝ) * (∑ m, (t m : ℝ)) + 15 * (r:ℝ) * pD r d σ := by
    have hstep : (∑ m, (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))))
        ≤ ∑ m, ((t m : ℝ) * (h:ℝ) + G0 * Real.exp (1 - (h:ℝ))) := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_log_one_add_le hG0 (by linarith [hH19]) (Nat.cast_nonneg _)
    have hsplit : (∑ m, ((t m : ℝ) * (h:ℝ) + G0 * Real.exp (1 - (h:ℝ))))
        = (h:ℝ) * (∑ m, (t m : ℝ)) + ((r - 1 : ℕ) : ℝ) * (G0 * Real.exp (1 - (h:ℝ))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul]; ring
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
    rw [hsplit] at hstep
    refine le_trans hstep ?_
    have hrm1 : ((r - 1 : ℕ) : ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 1
    have hmul := mul_le_mul hrm1 hGexp (mul_nonneg hG0 (Real.exp_pos _).le) hRnn
    nlinarith [hmul]
  -- Term 2
  have hlog4 : Real.log 4 ≤ 1.3863 := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  have hulcm : Real.log (ulcm h : ℝ) ≤ (h:ℝ) * 1.3863 := by
    have hpos : 0 < (ulcm h : ℝ) := by exact_mod_cast ulcm_pos h
    have hle : (ulcm h : ℝ) ≤ 4^h := ulcm_le_four_pow h
    calc Real.log (ulcm h : ℝ) ≤ Real.log (4^h : ℝ) := Real.log_le_log hpos hle
      _ = (h:ℝ) * Real.log 4 := by rw [Real.log_pow]
      _ ≤ (h:ℝ) * 1.3863 := mul_le_mul_of_nonneg_left hlog4 hHnn
  have hB2 : (t0:ℝ) * Real.log (ulcm h : ℝ) ≤ 1.3863 * (h:ℝ) * (t0:ℝ) := by
    have := mul_le_mul_of_nonneg_left hulcm (Nat.cast_nonneg t0)
    nlinarith [this]
  -- Term 3
  have hB3 : (h:ℝ) * ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)))
      ≤ 0.2137 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := by
    have hpD0 := pD0_arith hr hd σ hσ
    calc (h:ℝ) * ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)))
        = (h:ℝ) * (((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)))) := by ring
      _ ≤ (h:ℝ) * (0.2137 * (11.75 * (r:ℝ) * pD r d σ)) := mul_le_mul_of_nonneg_left hpD0 hHnn
      _ = 0.2137 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := by ring
  -- final assembly
  have hkey : (h:ℝ) * (∑ m, (t m : ℝ)) + 1.3863 * (h:ℝ) * (t0:ℝ)
      ≤ 1.3863 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := by
    have ht0leT : (t0:ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by linarith [hsumR, hSnn]
    have hS1 : (∑ m, (t m : ℝ)) + 1.3863 * (t0:ℝ) ≤ 1.3863 * (11.75 * (r:ℝ) * pD r d σ) := by
      nlinarith [hsumR, ht0leT]
    nlinarith [hS1, hHnn]
  have h10 : 15 * (r:ℝ) * pD r d σ ≤ 0.1 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := by
    have hA : (0:ℝ) ≤ 1.175 * (h:ℝ) - 15 := by nlinarith [hH19]
    have hB : (0:ℝ) ≤ (r:ℝ) * pD r d σ := mul_nonneg hRnn hDnn
    have hm := mul_nonneg hA hB
    nlinarith [hm]
  have hfin : (∑ m, (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))))
        + (t0 : ℝ) * Real.log (ulcm h : ℝ)
        + (h : ℝ) * ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r : ℝ) * (d : ℝ)))
      ≤ 1.3863 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ))
        + 0.2137 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ))
        + 0.1 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := by
    linarith [hB1, hB2, hB3, hkey, h10]
  calc (∑ m, (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))))
        + (t0 : ℝ) * Real.log (ulcm h : ℝ)
        + (h : ℝ) * ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r : ℝ) * (d : ℝ)))
      ≤ 1.3863 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ))
        + 0.2137 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ))
        + 0.1 * ((h:ℝ) * (11.75 * (r:ℝ) * pD r d σ)) := hfin
    _ = 1.7 * (h:ℝ) * (11.75 * (r:ℝ) * pD r d σ) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.sysRow_height_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]

/-- `1/d ≤ modifiedHeight`. -/
lemma one_div_finrank_le_modifiedHeight (φ : K →+* ℂ) (α : K) :
    (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ α := by
  unfold BakerWustholz.modifiedHeight
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- `1/d ≤ hmod`. -/
lemma one_div_finrank_le_hmod (β : K) (ℓ : ℂ) :
    (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod β ℓ := by
  unfold hmod
  exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma thetaRat_one_zero (x : ℤ) (k : ℕ) : thetaRat x k 1 0 = deltaRat x k := by
  simp [thetaRat, deltaRat, Polynomial.hasseDeriv_zero]

lemma exp_mul_log_two (v : ℕ) : Real.exp ((v : ℝ) * Real.log 2) = (2 : ℝ) ^ v := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `1 ≤ a * b` for reals. -/
lemma one_le_mul_real {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h := mul_le_mul ha hb zero_le_one (le_trans zero_le_one ha)
  simpa using h

/-- `pD` is nonnegative. -/
lemma pD_nonneg {r d : ℕ} (σ : Fin r → ℝ) (hσ : ∀ j, 0 < σ j) : 0 ≤ pD r d σ := by
  rw [pD]
  have hlog : 0 ≤ Real.log ((2:ℝ) * (r:ℝ) * (d:ℝ)) := by
    rw [show (2:ℝ) * (r:ℝ) * (d:ℝ) = (((2 * r * d : ℕ)) : ℝ) by push_cast; ring]
    exact Real.log_natCast_nonneg _
  have hprod : 0 ≤ ∏ j, σ j := Finset.prod_nonneg fun j _ => le_of_lt (hσ j)
  have h2 : (0:ℝ) ≤ (r:ℝ)^r := by positivity
  have h3 : (0:ℝ) ≤ ((32:ℝ) * (d:ℝ))^(r+1) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) h3) hlog) hprod

/-- The `α'`-monomial part of a row of the linear system has height
`≤ [ℚ(α'):ℚ]·|s|·D/d`. -/
lemma mon_height_le {r : ℕ} (α' : Fin r → K) (σ : Fin r → ℝ) (h : ℕ)
    (hσ : ∀ j, Height.logHeight₁ (α' j) ≤ (Module.finrank ℚ K : ℝ) * σ j)
    (hσpos : ∀ j, 0 < σ j) (hr : 2 ≤ r) (s : ℤ) :
    Height.logHeight (fun lm : AuxIdx r h (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) =>
      ∏ j, alphaF α' j ^ (s * ((lm.2.2 j : ℕ) : ℤ)))
      ≤ (Module.finrank ℚ (auxField α'))
        * (|(s : ℝ)| * pD r (Module.finrank ℚ K) σ / (Module.finrank ℚ K : ℝ)) := by
  have hFpos : (0 : ℝ) < (Module.finrank (auxField α') K : ℝ) := by
    have hh : 0 < Module.finrank (auxField α') K := Module.finrank_pos
    exact_mod_cast hh
  have hdFpos : (0 : ℝ) < (Module.finrank ℚ (auxField α') : ℝ) := by
    have hh : 0 < Module.finrank ℚ (auxField α') := Module.finrank_pos
    exact_mod_cast hh
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have hh : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast hh
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hFne : (Module.finrank (auxField α') K : ℝ) ≠ 0 := ne_of_gt hFpos
  have hdFne : (Module.finrank ℚ (auxField α') : ℝ) ≠ 0 := ne_of_gt hdFpos
  have hpD := pD_nonneg (r := r) (d := Module.finrank ℚ K) σ hσpos
  have hrdσ : ∀ j, (0:ℝ) ≤ (r : ℝ) * (Module.finrank ℚ K : ℝ) * σ j :=
    fun j => mul_nonneg (mul_nonneg (le_of_lt hrpos) (le_of_lt hdpos)) (le_of_lt (hσpos j))
  have hdσ : ∀ j, (0:ℝ) ≤ (Module.finrank ℚ K : ℝ) * σ j :=
    fun j => mul_nonneg (le_of_lt hdpos) (le_of_lt (hσpos j))
  have hdσne : ∀ j, (Module.finrank ℚ K : ℝ) * σ j ≠ 0 :=
    fun j => ne_of_gt (mul_pos hdpos (hσpos j))
  have hsF : (0:ℝ) ≤ |(s : ℝ)| / (Module.finrank (auxField α') K : ℝ) :=
    div_nonneg (abs_nonneg _) (le_of_lt hFpos)
  have htower : (Module.finrank ℚ K : ℝ)
      = (Module.finrank (auxField α') K : ℝ) * (Module.finrank ℚ (auxField α') : ℝ) := by
    have hh := (Module.finrank_mul_finrank ℚ (auxField α') K).symm
    have h2 : Module.finrank ℚ K
        = Module.finrank (auxField α') K * Module.finrank ℚ (auxField α') :=
      hh.trans (mul_comm _ _)
    exact_mod_cast h2
  have hheight : ∀ j, Height.logHeight₁ (alphaF α' j)
      ≤ (Module.finrank ℚ K : ℝ) * σ j / (Module.finrank (auxField α') K : ℝ) := by
    intro j
    have hone := logHeight_one_intermediate (auxField α') (alphaF α' j)
    rw [alphaF_coe] at hone
    have h1 : Height.logHeight₁ (α' j) ≤ (Module.finrank ℚ K : ℝ) * σ j := hσ j
    rw [hone] at h1
    rw [le_div_iff₀ hFpos]
    linarith [h1]
  have hDj : ∀ j, (pDj r (Module.finrank ℚ K) σ j : ℝ)
      ≤ pD r (Module.finrank ℚ K) σ / ((r : ℝ) * (Module.finrank ℚ K : ℝ) * σ j) := by
    intro j
    rw [pDj]
    exact Nat.floor_le (div_nonneg hpD (hrdσ j))
  calc Height.logHeight (fun lm : AuxIdx r h (pD0 r (Module.finrank ℚ K) σ)
          (pDj r (Module.finrank ℚ K) σ) =>
        ∏ j, alphaF α' j ^ (s * ((lm.2.2 j : ℕ) : ℤ)))
      = Height.logHeight ((fun lmj : (j : Fin r) → Fin (pDj r (Module.finrank ℚ K) σ j + 1) =>
            ∏ j, alphaF α' j ^ (s * ((lmj j : ℕ) : ℤ)))
          ∘ fun lm : AuxIdx r h (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) => lm.2.2) := rfl
    _ ≤ Height.logHeight (fun lmj : (j : Fin r) → Fin (pDj r (Module.finrank ℚ K) σ j + 1) =>
            ∏ j, alphaF α' j ^ (s * ((lmj j : ℕ) : ℤ))) :=
          Height.logHeight_comp_le (fun lm : AuxIdx r h (pD0 r (Module.finrank ℚ K) σ)
            (pDj r (Module.finrank ℚ K) σ) => lm.2.2) _
    _ ≤ ∑ j, (|(s : ℝ)| * (pDj r (Module.finrank ℚ K) σ j : ℝ)) *
            Height.logHeight₁ (alphaF α' j) :=
          logHeight_monomial_le (alphaF α') s (pDj r (Module.finrank ℚ K) σ)
    _ ≤ ∑ j, (|(s : ℝ)| * (pDj r (Module.finrank ℚ K) σ j : ℝ)) *
            ((Module.finrank ℚ K : ℝ) * σ j / (Module.finrank (auxField α') K : ℝ)) := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (hheight j) (by positivity)
    _ = |(s : ℝ)| / (Module.finrank (auxField α') K : ℝ) *
          ∑ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) * ((Module.finrank ℚ K : ℝ) * σ j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
    _ ≤ |(s : ℝ)| / (Module.finrank (auxField α') K : ℝ)
          * ∑ _j : Fin r, pD r (Module.finrank ℚ K) σ / (r : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hsF
          apply Finset.sum_le_sum; intro j _
          calc (pDj r (Module.finrank ℚ K) σ j : ℝ) * ((Module.finrank ℚ K : ℝ) * σ j)
              ≤ (pD r (Module.finrank ℚ K) σ / ((r : ℝ) * (Module.finrank ℚ K : ℝ) * σ j))
                  * ((Module.finrank ℚ K : ℝ) * σ j) := by
                apply mul_le_mul_of_nonneg_right (hDj j); exact hdσ j
            _ = pD r (Module.finrank ℚ K) σ / (r : ℝ) := by
                rw [div_mul_eq_mul_div, show (r : ℝ) * (Module.finrank ℚ K : ℝ) * σ j
                    = (r : ℝ) * ((Module.finrank ℚ K : ℝ) * σ j) by ring]
                exact mul_div_mul_right _ _ (hdσne j)
    _ = |(s : ℝ)| / (Module.finrank (auxField α') K : ℝ) * pD r (Module.finrank ℚ K) σ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm (r : ℝ) (pD r (Module.finrank ℚ K) σ / (r : ℝ)),
            div_mul_cancel₀ (pD r (Module.finrank ℚ K) σ) hrne]
    _ = (Module.finrank ℚ (auxField α'))
          * (|(s : ℝ)| * pD r (Module.finrank ℚ K) σ / (Module.finrank ℚ K : ℝ)) := by
          rw [htower]
          field_simp

set_option maxHeartbeats 1000000 in
/-- The rational (integer-valued) part of a row has height `≤ [ℚ(α'):ℚ]·1.7·h·(11.75 r D)`. -/
lemma rat_height_le {n r : ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ)
    (hst : Standing φ α b k c) (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ)
    (α' : Fin r → K) (σ : Fin r → ℝ) (hBH : BH φ α b v c r L α' σ)
    (ι : Fin (r - 1) → Fin n) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (hsum : t0 + ∑ m, t m ≤ pT r (Module.finrank ℚ K) σ) (s : ℤ)
    (hs : |(s : ℝ)| ≤ (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ)) :
    Height.logHeight (fun lm : AuxIdx r (ph (hL b (Module.finrank ℚ K)) v)
        (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) =>
      (coefRat b k L ι (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) t0 t s lm : auxField α'))
      ≤ (Module.finrank ℚ (auxField α'))
        * (1.7 * (ph (hL b (Module.finrank ℚ K)) v : ℝ)
            * (11.75 * (r : ℝ) * pD r (Module.finrank ℚ K) σ)) := by
  classical
  have hd1 : (1 : ℕ) ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1
  set hN : ℕ := ph (hL b (Module.finrank ℚ K)) v with hNdef
  set G0 : ℝ := 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2 : ℝ) ^ v
      * pD r (Module.finrank ℚ K) σ with hG0def
  set M : ℝ := (∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m))
      * ((ulcm hN : ℕ) : ℝ) ^ t0
      * (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
          ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1)) with hMdef
  set cD : AuxIdx r hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) →
      Fin (r - 1) → ℤ :=
    fun lm m => Classical.choose (tijdeman_int (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) 1 0)
    with hcDdef
  set cT : AuxIdx r hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) → ℤ :=
    fun lm => Classical.choose (tijdeman_int (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0)
    with hcTdef
  set n : AuxIdx r hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) → ℤ :=
    fun lm => (∏ m : Fin (r - 1), cD lm m) * cT lm with hn
  have hσpos : ∀ j, 0 < σ j := fun j => hBH.2.2.2.2.1 j
  have hσ1 : ∀ j, (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * σ j := by
    intro j
    have h1 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod (α' j) (lamP φ α v L j) :=
      one_div_finrank_le_hmod _ _
    have h2 : hmod (α' j) (lamP φ α v L j) ≤ σ j := hBH.2.2.2.2.2.1 j
    have h3 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ σ j := le_trans h1 h2
    rw [div_le_iff₀ hdR] at h3
    linarith
  have hN19 : 19 ≤ hN := by rw [hNdef]; exact ph_ge_nineteen φ α b k c v hst
  have hpDnn : 0 ≤ pD r (Module.finrank ℚ K) σ := pD_nonneg (r := r) (d := Module.finrank ℚ K) σ hσpos
  have hulcm : 0 < ((ulcm hN : ℕ) : ℝ) := by exact_mod_cast ulcm_pos hN
  have hG0nn : 0 ≤ G0 := by
    rw [hG0def]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hpDnn
  have hG0le : G0 ≤ 2 * Real.exp ((hN : ℝ) + 1) * pD r (Module.finrank ℚ K) σ := by
    rw [hG0def]
    have h2v : (2 : ℝ) ^ v = Real.exp ((v : ℝ) * Real.log 2) := (exp_mul_log_two v).symm
    have hexp : Real.exp (hL b (Module.finrank ℚ K)) * (2 : ℝ) ^ v
        = Real.exp (hL b (Module.finrank ℚ K) + (v : ℝ) * Real.log 2) := by
      rw [h2v, ← Real.exp_add]
    have hle : hL b (Module.finrank ℚ K) + (v : ℝ) * Real.log 2 ≤ (hN : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one (hL b (Module.finrank ℚ K) + (v : ℝ) * Real.log 2)
      rw [hNdef]
      simp only [ph]
      linarith [hlt]
    have hone : Real.exp (hL b (Module.finrank ℚ K) + (v : ℝ) * Real.log 2)
        ≤ Real.exp ((hN : ℝ) + 1) := Real.exp_le_exp.mpr hle
    calc 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2 : ℝ) ^ v * pD r (Module.finrank ℚ K) σ
        = 2 * (Real.exp (hL b (Module.finrank ℚ K)) * (2 : ℝ) ^ v)
            * pD r (Module.finrank ℚ K) σ := by ring
      _ = 2 * Real.exp (hL b (Module.finrank ℚ K) + (v : ℝ) * Real.log 2)
            * pD r (Module.finrank ℚ K) σ := by rw [hexp]
      _ ≤ 2 * Real.exp ((hN : ℝ) + 1) * pD r (Module.finrank ℚ K) σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone (by norm_num)) hpDnn
  have hcD : ∀ lm m,
      deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) = (cD lm m : ℚ) := by
    intro lm m
    have h1 : (ulcm (t m) : ℚ) ^ 0
        * thetaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) 1 0
        = deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) := by
      rw [pow_zero, one_mul, thetaRat_one_zero]
    simp only [hcDdef]
    exact h1.symm.trans (Classical.choose_spec (tijdeman_int
      (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) 1 0))
  have hcT : ∀ lm, (ulcm hN : ℚ) ^ t0 * thetaRat (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0
      = (cT lm : ℚ) := by
    intro lm
    simp only [hcTdef]
    exact Classical.choose_spec (tijdeman_int (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0)
  have hncoef : ∀ lm, coefRat b k L ι hN (pD0 r (Module.finrank ℚ K) σ)
      (pDj r (Module.finrank ℚ K) σ) t0 t s lm = (n lm : ℚ) := by
    intro lm
    calc coefRat b k L ι hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ)
            t0 t s lm
        = (∏ m : Fin (r - 1), deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * ((ulcm hN : ℚ) ^ t0 * thetaRat (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0) := by
          rw [coefRat]; ring
      _ = (∏ m : Fin (r - 1), (cD lm m : ℚ)) * (cT lm : ℚ) := by
          rw [Finset.prod_congr rfl (fun m _ => hcD lm m), hcT lm]
      _ = (n lm : ℚ) := by
          rw [hn]; simp only []; push_cast; ring
  have hbound : ∀ lm, |((n lm : ℤ) : ℝ)| ≤ M := by
    intro lm
    have hdlt : ∀ m : Fin (r - 1),
        |((cD lm m : ℤ) : ℝ)| ≤ (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m) := by
      intro m
      have hspecR : (deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) : ℝ)
          = ((cD lm m : ℤ) : ℝ) := by
        have hc := congrArg (fun q : ℚ => (q : ℝ)) (hcD lm m)
        push_cast at hc
        exact hc
      have hγ : |(((gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) : ℤ) : ℝ)| ≤ G0 := by
        rw [hG0def]
        exact gamInt_abs_le φ α b k v c L α' σ hBH ι m lm.2.2
      calc |((cD lm m : ℤ) : ℝ)|
          = |(deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) : ℝ)| := by rw [hspecR]
        _ = ‖Delta (((gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) : ℤ) : ℂ) (t m)‖ := by
            rw [Delta_eq_deltaRat, Complex.norm_ratCast]
        _ ≤ (Real.exp 1 * (1 + ‖(((gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) : ℤ) : ℂ)‖
              / (t m : ℝ))) ^ (t m) := norm_Delta_le _ _
        _ = (Real.exp 1 * (1 + |(((gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) : ℤ) : ℝ)|
              / (t m : ℝ))) ^ (t m) := by rw [Complex.norm_intCast]
        _ ≤ (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m) := by
            apply pow_le_pow_left₀
            · exact mul_nonneg (le_of_lt (Real.exp_pos 1))
                (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
            exact mul_le_mul_of_nonneg_left
              (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hγ (Nat.cast_nonneg _)))
              (le_of_lt (Real.exp_pos 1))
    have hc1 : |((cT lm : ℤ) : ℝ)|
        ≤ ((ulcm hN : ℕ) : ℝ) ^ t0
          * (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
              ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1)) := by
      have hspecR : ((ulcm hN : ℕ) : ℝ) ^ t0
            * (thetaRat (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0 : ℝ)
          = ((cT lm : ℤ) : ℝ) := by
        have hc := congrArg (fun q : ℚ => (q : ℝ)) (hcT lm)
        push_cast at hc
        exact hc
      have hNpos : (0 : ℝ) < (hN : ℝ) := by
        have : (0:ℕ) < hN := by omega
        exact_mod_cast this
      have hz1 : |(((s + (lm.1 : ℤ)) : ℤ) : ℝ)| ≤ (hN : ℝ) * (16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) + 1) := by
        have hlm : ((lm.1 : ℕ) : ℝ) ≤ (hN : ℝ) := by
          have : (lm.1 : ℕ) ≤ hN := le_of_lt lm.1.2
          exact_mod_cast this
        have hcast1 : (((lm.1 : ℤ)) : ℝ) = ((lm.1 : ℕ) : ℝ) := by push_cast; ring
        have hcast2 : (((s + (lm.1 : ℤ)) : ℤ) : ℝ) = (s : ℝ) + ((lm.1 : ℕ) : ℝ) := by
          rw [show (((s + (lm.1 : ℤ)) : ℤ) : ℝ) = (s : ℝ) + (((lm.1 : ℤ)) : ℝ) by push_cast; ring,
            hcast1]
        rw [hcast2]
        calc |(s : ℝ) + ((lm.1 : ℕ) : ℝ)|
            ≤ |(s : ℝ)| + |((lm.1 : ℕ) : ℝ)| := abs_add_le _ _
          _ = |(s : ℝ)| + ((lm.1 : ℕ) : ℝ) := by
              rw [abs_of_nonneg (show (0:ℝ) ≤ ((lm.1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
          _ ≤ 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (hN : ℝ) + (hN : ℝ) := by
              have hthis : |(s : ℝ)| + ((lm.1 : ℕ) : ℝ)
                  ≤ ((pS r (Module.finrank ℚ K) hN : ℕ) : ℝ) + (hN : ℝ) := add_le_add hs hlm
              have hthis2 : ((pS r (Module.finrank ℚ K) hN : ℕ) : ℝ) + (hN : ℝ)
                  = 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (hN : ℝ) + (hN : ℝ) := by
                simp only [pS]; push_cast; ring
              linarith [hthis, hthis2.le, hthis2.ge]
          _ = (hN : ℝ) * (16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) + 1) := by ring
      calc |((cT lm : ℤ) : ℝ)|
          = ((ulcm hN : ℕ) : ℝ) ^ t0
              * |(thetaRat (s + (lm.1 : ℤ)) hN ((lm.2.1 : ℕ) + 1) t0 : ℝ)| := by
            rw [← hspecR, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hulcm) _)]
        _ = ((ulcm hN : ℕ) : ℝ) ^ t0
              * ‖Theta (((s + (lm.1 : ℤ)) : ℤ) : ℂ) hN ((lm.2.1 : ℕ) + 1) t0‖ := by
            rw [Theta_eq_thetaRat, Complex.norm_ratCast]
        _ ≤ ((ulcm hN : ℕ) : ℝ) ^ t0
              * (Real.exp 3 * (1 + ‖(((s + (lm.1 : ℤ)) : ℤ) : ℂ)‖ / (hN : ℝ)))
                  ^ (hN * ((lm.2.1 : ℕ) + 1)) := by
            exact mul_le_mul_of_nonneg_left (norm_Theta_le _ _ _ _) (pow_nonneg (le_of_lt hulcm) _)
        _ = ((ulcm hN : ℕ) : ℝ) ^ t0
              * (Real.exp 3 * (1 + |(((s + (lm.1 : ℤ)) : ℤ) : ℝ)| / (hN : ℝ)))
                  ^ (hN * ((lm.2.1 : ℕ) + 1)) := by rw [Complex.norm_intCast]
        _ ≤ ((ulcm hN : ℕ) : ℝ) ^ t0
              * (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
                  ^ (hN * ((lm.2.1 : ℕ) + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hulcm) _)
            apply pow_le_pow_left₀
            · exact mul_nonneg (le_of_lt (Real.exp_pos 3))
                (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (le_of_lt hNpos)))
            have hc : 1 + |(((s + (lm.1 : ℤ)) : ℤ) : ℝ)| / (hN : ℝ)
                ≤ 2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) := by
              have hb : 1 + |(((s + (lm.1 : ℤ)) : ℤ) : ℝ)| / (hN : ℝ)
                  ≤ 1 + ((hN : ℝ) * (16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) + 1)) / (hN : ℝ) :=
                add_le_add (le_refl 1) (div_le_div_of_nonneg_right hz1 (le_of_lt hNpos))
              have hb2 : 1 + ((hN : ℝ) * (16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) + 1)) / (hN : ℝ)
                  = 2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) := by
                field_simp
                ring
              linarith [hb, hb2.le, hb2.ge]
            exact mul_le_mul_of_nonneg_left hc (le_of_lt (Real.exp_pos 3))
        _ ≤ ((ulcm hN : ℕ) : ℝ) ^ t0
              * (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
                  ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hulcm) _)
            apply pow_le_pow_right₀
            · exact one_le_mul_real (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
                (by
                  have h2nn : (0:ℝ) ≤ 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) := by positivity
                  linarith)
            have hlm : (lm.2.1 : ℕ) + 1 ≤ pD0 r (Module.finrank ℚ K) σ + 1 := by
              have : (lm.2.1 : ℕ) ≤ pD0 r (Module.finrank ℚ K) σ := by
                have := lm.2.1.2
                omega
              omega
            exact Nat.mul_le_mul_left _ hlm
    have hP : |((((∏ m : Fin (r - 1), cD lm m) : ℤ) : ℝ))|
        ≤ ∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m) := by
      have hcast : (((∏ m : Fin (r - 1), cD lm m) : ℤ) : ℝ)
          = ∏ m : Fin (r - 1), ((cD lm m : ℤ) : ℝ) :=
        map_prod (Int.castRingHom ℝ) (fun m : Fin (r - 1) => cD lm m) Finset.univ
      rw [hcast, Finset.abs_prod]
      exact Finset.prod_le_prod (fun m _ => abs_nonneg _) (fun m _ => hdlt m)
    have hn_val : n lm = (∏ m : Fin (r - 1), cD lm m) * cT lm := by simp only [hn]
    rw [hn_val, Int.cast_mul, abs_mul]
    calc |((((∏ m : Fin (r - 1), cD lm m) : ℤ) : ℝ))| * |(((cT lm : ℤ)) : ℝ)|
        ≤ (∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m))
            * ((((ulcm hN : ℕ) : ℝ) ^ t0)
              * (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
                  ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1))) :=
          mul_le_mul hP hc1 (abs_nonneg _) (Finset.prod_nonneg fun m _ => pow_nonneg (by positivity) _)
      _ = M := by rw [hMdef]; ring
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    have hA1 : ∀ m : Fin (r - 1), 1 ≤ (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m) := fun m =>
      one_le_pow₀ (one_le_mul_real
        (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
        (le_add_of_nonneg_right (div_nonneg hG0nn (Nat.cast_nonneg _))))
    have hAprod : 1 ≤ ∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m) :=
      Finset.one_le_prod (fun m _ => hA1 m)
    have hB1 : 1 ≤ ((ulcm hN : ℕ) : ℝ) ^ t0 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ulcm_ne_zero hN))
    have hC1 : 1 ≤ (Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
        ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1)) :=
      one_le_pow₀ (one_le_mul_real
        (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
        (by
          have h2nn : (0:ℝ) ≤ 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ) := by positivity
          linarith))
    exact one_le_mul_real (one_le_mul_real hAprod hB1) hC1
  have hlogM : Real.log M ≤ 1.7 * (hN : ℝ)
      * (11.75 * (r : ℝ) * pD r (Module.finrank ℚ K) σ) := by
    have hexp : Real.log (∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m))
        = ∑ m : Fin (r - 1), (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ))) := by
      have hA : (∏ m : Fin (r - 1), (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m))
          = Real.exp (∑ m : Fin (r - 1),
              (t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ)))) := by
        rw [Real.exp_sum]
        apply Finset.prod_congr rfl; intro m _
        have hlt : (Real.exp 1 * (1 + G0 / (t m : ℝ))) ^ (t m)
            = Real.exp ((t m : ℝ) * (1 + Real.log (1 + G0 / (t m : ℝ)))) := by
          have hbase : (1 + G0 / (t m : ℝ)) = Real.exp (Real.log (1 + G0 / (t m : ℝ))) := by
            rw [Real.exp_log]
            exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg hG0nn (Nat.cast_nonneg _)))
          nth_rewrite 1 [hbase]
          rw [← Real.exp_add, ← Real.exp_nat_mul]
        rw [hlt]
      rw [hA, Real.log_exp]
    rw [hMdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), hexp, Real.log_pow]
    rw [show Real.log ((Real.exp 3 * (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ)))
        ^ (hN * (pD0 r (Module.finrank ℚ K) σ + 1)))
        = (hN : ℝ) * ((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1)
          * (3 + Real.log (2 + 16 * (r : ℝ) * (Module.finrank ℚ K : ℝ))) by
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
      push_cast; ring]
    exact sysRow_arith (r := r) (d := Module.finrank ℚ K) (h := hN) hr hd1 hN19 σ hσ1 G0 hG0nn hG0le t0 t hsum
  have hmain : Height.logHeight (fun lm : AuxIdx r hN (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) =>
      (coefRat b k L ι hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ)
        t0 t s lm : auxField α'))
      ≤ (Module.finrank ℚ (auxField α') : ℝ) * Real.log M := by
    have hto : (fun lm => ((n lm : ℤ) : auxField α'))
        = (fun lm => (coefRat b k L ι hN (pD0 r (Module.finrank ℚ K) σ)
            (pDj r (Module.finrank ℚ K) σ) t0 t s lm : auxField α')) := by
      funext lm
      rw [← Rat.cast_intCast (n lm)]
      exact (congrArg (fun q : ℚ => (q : auxField α')) (hncoef lm)).symm
    have hh := logHeight_intTuple_le (K := auxField α') n hM1 hbound
    rwa [hto] at hh
  calc Height.logHeight (fun lm : AuxIdx r hN (pD0 r (Module.finrank ℚ K) σ)
          (pDj r (Module.finrank ℚ K) σ) =>
        (coefRat b k L ι hN (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ)
          t0 t s lm : auxField α'))
      ≤ (Module.finrank ℚ (auxField α') : ℝ) * Real.log M := hmain
    _ ≤ (Module.finrank ℚ (auxField α') : ℝ)
          * (1.7 * (hN : ℝ) * (11.75 * (r : ℝ) * pD r (Module.finrank ℚ K) σ)) :=
        mul_le_mul_of_nonneg_left hlogM (by positivity)
    _ = (Module.finrank ℚ (auxField α'))
          * (1.7 * (ph (hL b (Module.finrank ℚ K)) v : ℝ)
              * (11.75 * (r : ℝ) * pD r (Module.finrank ℚ K) σ)) := by rw [hNdef]

/-- Height of a row of the BW §13 linear system, relative to `F = ℚ(α')`.

PROOF SKETCH (the constant 1.7 is attainable and comfortably sufficient, because the number of
equations is `M_e = (2S+1)·binom(T+r,r)` while the number of unknowns is
`M_u = h(D_0+1)∏(D_j+1) ≥ 3.4·M_e`, so `ρ := M_e/(M_u-M_e) ≤ 0.415` and the final check reads
`ρ(0.7344·1.7 + 0.5008) ≤ 0.73 ≤ 0.85`).

Write `F = auxField α'`, `d = [K:ℚ]`, `d_F = [F:ℚ]`, `h = ph (hL b d) v`, `D = pD r d σ`,
`D₀ = pD0 r d σ`, `D_j = pDj r d σ`, `T_0 = 11.75 r D`, and for the equation `e = (s,(t₀,t))` and
unknown `lm : AuxIdx` put `γ = gamInt b k L (ι m) (·) = ∑ᵢ (b_k L_{i,j} - b_j L_{i,k})·lm.2.2 i ∈ ℤ`.

1. `sysRow e lm = (coefRat … lm : F) * ∏_j alphaF α' j ^ (s * lm.2.2 j)`, a pointwise product of
   two tuples, so `Height.logHeight_mul_le` gives `h_F(row) ≤ h_F(rational tuple) + h_F(monomial tuple)`.
2. Rational tuple: each `coefRat` is an integer (use `tijdeman_int` for `u(h)^{t₀}Θ`, and
   `tijdeman_int` with `m = 0, l = 1` for `Δ ∈ ℤ`).  Apply `logHeight_intTuple_le` with the bound
   `M ≤ exp(Σ_m t_m·(1+log(1+G/T_0)) + t₀·log(u(h)) + h(λ₀+1)(3+log(2+16rd)))`,
   where `G := 2·e^{h+1}·D`:  `norm_Delta_le` with `‖γ‖ ≤ G` for each `Δ(γ;t_m)`, then
   `norm_Theta_le` + `Theta_eq_thetaRat` for `Θ`, and `t₀·log(u(h)) ≤ t₀·h·log 4` from
   `ulcm_le_four_pow`.  KEY: bound `t_m(1+log(1+G/t_m)) ≤ t_m(1+log(1+G/T_0))` (the factor
   `t ↦ 1+log(1+G/t)` is antitone) — bounding `G/t_m` by `G` instead would introduce `log D` and
   break the constant.
3. Monomial tuple: `logHeight_monomial_le` (transfer along the projection `lm ↦ lm.2.2` with
   `Height.logHeight_comp_le`) plus `logHeight₁(a) ≤ d_F·σ_j` and `pDj … j ≤ D/(r·d·σ_j)`
   (both from `BH`, whose 6th conjunct bounds `hmod (α'_j) (lamP …)` by `σ_j`, and the fact that
   `logHeight₁_F = (1/[K:F])·logHeight₁_K` from `logHeight_one_intermediate`).
4. The `γ` bound: `BH`'s 7th conjunct `∑ᵢ |L j i|·h'(α_i) ≤ 2^v σ_j` gives `|L i j| ≤ 2^v σ_i/h'(α_j)`,
   and `h'(α_j) ≥ 1/d`, `σ_i ≥ 1/d`, `lm.2.2 i ≤ D/(r d σ_i)`, `|b_i| ≤ e^{hL b d}`; the `σ_i`
   cancels and `d·h'(α_j) ≥ 1`, so `|γ| ≤ 2 e^{hL}2^v D ≤ 2 e^{h+1} D` (no factor `d`).
5. Arithmetic: `t₀ ≤ T₀`, `Σ_m t_m ≤ T₀`, `h ≥ 19`, `‖e.1‖ = |s|`, and
   `(1+log(1+G/T_0)) ≤ h+2`, `(D₀+1)(3+log(2+16rd)) ≤ 0.2137·T₀`. -/
theorem sysRow_height_bound {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ)
    (hst : Standing φ α b k c) (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ)
    (α' : Fin r → K) (σ : Fin r → ℝ) (hBH : BH φ α b v c r L α' σ)
    (ι : Fin (r - 1) → Fin n)
    (e : AuxEqnIdx r (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v))
                 (pT r (Module.finrank ℚ K) σ)) :
    Height.logHeight (fun lm : AuxIdx r (ph (hL b (Module.finrank ℚ K)) v)
        (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) =>
      sysRow b k L ι α' (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) e lm)
      ≤ (Module.finrank ℚ (auxField α'))
        * (1.7 * (ph (hL b (Module.finrank ℚ K)) v : ℝ)
            * (11.75 * r * pD r (Module.finrank ℚ K) σ)
           + |(e.1 : ℤ)| * pD r (Module.finrank ℚ K) σ / (Module.finrank ℚ K : ℝ)) := by
  have hfun : (fun lm : AuxIdx r (ph (hL b (Module.finrank ℚ K)) v)
        (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ) =>
        sysRow b k L ι α' (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
          (pDj r (Module.finrank ℚ K) σ) e lm)
      = (fun lm => (coefRat b k L ι (ph (hL b (Module.finrank ℚ K)) v)
            (pD0 r (Module.finrank ℚ K) σ) (pDj r (Module.finrank ℚ K) σ)
            e.2.1.1 e.2.1.2 (e.1 : ℤ) lm : auxField α'))
        * (fun lm => ∏ j, alphaF α' j ^ ((e.1 : ℤ) * ((lm.2.2 j : ℕ) : ℤ))) := by
    funext lm; rfl
  have hs : |((e.1 : ℤ) : ℝ)| ≤ (pS r (Module.finrank ℚ K)
      (ph (hL b (Module.finrank ℚ K)) v) : ℝ) := by
    have hmem := e.1.2
    rw [Finset.mem_Icc] at hmem
    rw [abs_le]
    exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  have hsum := e.2.2
  have hrat := rat_height_le φ α b k c hst hr v L α' σ hBH ι e.2.1.1 e.2.1.2 hsum (e.1 : ℤ) hs
  have hmon := mon_height_le α' σ (ph (hL b (Module.finrank ℚ K)) v)
    (fun j => by
      have h2 : hmod (α' j) (lamP φ α v L j) ≤ σ j := hBH.2.2.2.2.2.1 j
      have h1 : Height.logHeight₁ (α' j) / (Module.finrank ℚ K : ℝ)
          ≤ hmod (α' j) (lamP φ α v L j) := by
        unfold hmod
        exact le_max_left _ _
      have h0 : 0 < (Module.finrank ℚ K : ℝ) := by
        have : (0:ℕ) < Module.finrank ℚ K := Module.finrank_pos
        exact_mod_cast this
      rw [div_le_iff₀ h0] at h1
      nlinarith [h1, h2, h0.le])
    (fun j => hBH.2.2.2.2.1 j) hr (e.1 : ℤ)
  rw [hfun]
  refine le_trans (Height.logHeight_mul_le _ _) ?_
  have hcast : ((|(e.1 : ℤ)| : ℤ) : ℝ) = |((e.1 : ℤ) : ℝ)| := Int.cast_abs
  rw [← hcast] at hmon
  have hsum2 : (Module.finrank ℚ (auxField α'))
        * (1.7 * (ph (hL b (Module.finrank ℚ K)) v : ℝ)
            * (11.75 * (r : ℝ) * pD r (Module.finrank ℚ K) σ))
      + (Module.finrank ℚ (auxField α'))
        * (((|(e.1 : ℤ)| : ℤ) : ℝ) * pD r (Module.finrank ℚ K) σ / (Module.finrank ℚ K : ℝ))
      = (Module.finrank ℚ (auxField α'))
        * (1.7 * (ph (hL b (Module.finrank ℚ K)) v : ℝ)
            * (11.75 * r * pD r (Module.finrank ℚ K) σ)
          + |(e.1 : ℤ)| * pD r (Module.finrank ℚ K) σ / (Module.finrank ℚ K : ℝ)) := by
    ring
  linarith [hrat, hmon, hsum2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.slack_ge_dK_dF2_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- `[ℚ(α'):ℚ] ≤ [K:ℚ]` for the intermediate field `ℚ(α'₁,…,α'_r) ≤ K`.

Indeed `[K:ℚ] = [ℚ(α'):ℚ]·[K:ℚ(α')]` (`Module.finrank_mul_finrank`) and the second factor is
positive (`Module.finrank_pos`). -/
lemma finrank_auxField_le {K : Type*} [Field K] [NumberField K] {r : ℕ} (α' : Fin r → K) :
    Module.finrank ℚ ↥(auxField α') ≤ Module.finrank ℚ K := by
  have hmul : Module.finrank ℚ (auxField α') * Module.finrank (auxField α') K
      = Module.finrank ℚ K := Module.finrank_mul_finrank ℚ (auxField α') K
  have hpos : 0 < Module.finrank (auxField α') K := Module.finrank_pos
  have hle : Module.finrank ℚ (auxField α') * 1
      ≤ Module.finrank ℚ (auxField α') * Module.finrank (auxField α') K :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hpos)
  rw [hmul] at hle
  simpa using hle

/-- **Numeric core of the §13 slack estimate.**  For `r ≥ 2`, `d ≥ 1`, `h ≥ 19` and any
`σ : Fin r → ℝ` with `∏σ ≥ 0`,

`4·r·d^{r+2}·∏σ ≤ 0.1·pS r d h·pD r d σ`.

Unfolding `pS r d h = 16 r d h` and `pD r d σ = 2 r^r (32d)^{r+1} log(2rd)·∏σ`, both sides carry a
common factor `d^{r+2}·∏σ ≥ 0`, and the assertion reduces to
`4r ≤ 3.2·h·r^{r+1}·32^{r+1}·log(2rd)`.  This follows from `h ≥ 19`, `r^{r+1} ≥ r^3`,
`32^{r+1} ≥ 32^3` and `log(2rd) ≥ 1` (as `2rd ≥ 4 > e`): the right-hand side is at least
`60.8·32768·r^3`, against the left-hand side `4r` — a margin of a factor `≈ 5·10^5` in `r^2`. -/
lemma slack_core {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hP : 0 ≤ ∏ j, σ j) :
    4 * (r:ℝ) * (d:ℝ)^(r+2) * (∏ j, σ j) ≤
      0.1 * ((pS r d h : ℝ) * pD r d σ) := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hhR : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hlog : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_one_lt_three]
  have hbase : 4 * (r:ℝ) ≤
      3.2 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    have hB : (r:ℝ)^3 ≤ (r:ℝ)^(r+1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hC : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
      have h32 : (32:ℝ)^3 = 32768 := by norm_num
      rw [← h32]
      exact pow_le_pow_right₀ (show (1:ℝ) ≤ 32 by norm_num) (show 3 ≤ r + 1 by omega)
    have hA : (60.8:ℝ) ≤ 3.2 * (h:ℝ) := by linarith
    have h1 : 4 * (r:ℝ) ≤ 60.8 * (r:ℝ)^3 * 32768 * 1 := by
      have hr2 : (4:ℝ) ≤ (r:ℝ)^2 := by nlinarith
      have hr0 : (0:ℝ) ≤ (r:ℝ) := by linarith
      nlinarith [hr2, hr0]
    have h2 : 60.8 * (r:ℝ)^3 * 32768 * 1
        ≤ (3.2 * (h:ℝ)) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ)) := by
      have h3 : (0:ℝ) ≤ 3.2 * (h:ℝ) := by positivity
      have h4 : (0:ℝ) ≤ 3.2 * (h:ℝ) * (r:ℝ)^(r+1) := by positivity
      exact mul_le_mul (mul_le_mul (mul_le_mul hA hB (by positivity) h3) hC (by norm_num) h4)
        hlog (by norm_num) (by positivity)
    linarith [h1, h2]
  have hkey : (3.2 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ))) * (d:ℝ)^(r+2) * (∏ j, σ j)
        = 0.1 * ((pS r d h : ℝ) * pD r d σ) := by
    have h1 : (r:ℝ)^(r+1) = (r:ℝ)^r * (r:ℝ) := pow_succ _ _
    have h2 : (d:ℝ)^(r+2) = (d:ℝ) * (d:ℝ)^(r+1) := by
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
    have h3 : (32 * (d:ℝ))^(r+1) = (32:ℝ)^(r+1) * (d:ℝ)^(r+1) := mul_pow _ _ _
    rw [pS, pD]
    push_cast
    rw [h3, h2, h1]
    ring
  calc 4 * (r:ℝ) * (d:ℝ)^(r+2) * (∏ j, σ j)
      ≤ (3.2 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ))) * (d:ℝ)^(r+2) * (∏ j, σ j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbase (pow_nonneg (by positivity) _)) hP
    _ = 0.1 * ((pS r d h : ℝ) * pD r d σ) := hkey

/-- **Slack estimate (sum form).**  Under the Baker–Wüstholz standing hypotheses and §11 basic
hypothesis, the §13 "slack" term `0.1·pS·pD` dominates `4·[K:ℚ]·[F:ℚ]²·∑σⱼ`, where
`F = auxField α'`.

Ingredients: `hBH` gives `hmod(α'ⱼ, …) ≤ σⱼ`, and `Work.BW.one_div_finrank_le_hmod` (import
`BW/sysRow_height_bound`) gives `1/[K:ℚ] ≤ hmod`, so `σⱼ ≥ 1/[K:ℚ]`; then
`Work.BW.sigma_sum_le` (import `BW/sigma_sum_le`) gives `∑σ ≤ r·d^{r-1}·∏σ`.  Multiplying out
`pD = 2r^r(32d)^{r+1}log(2rd)·∏σ` and `pS = 16 r d h` with `0.1` gives
`0.1·pS·pD ≥ 3.2·h·r^r·32^{r+1}·d³·log(2rd)·∑σ`.  Use `h ≥ 19` (`Work.BW.ph_ge_nineteen`, import
`BW/ph_ge_nineteen`), `r ≥ 2`, `[F:ℚ] ≤ [K:ℚ] = d` (`Module.finrank_mul_finrank`,
`Module.finrank_pos`), and `log(2rd) ≥ log 4`; the numerical margin is a factor `≫ 10⁶`. -/
theorem slack_ge_dK_dF2_sum {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) ^ 2 * (Finset.univ.sum fun j => σ j)
      ≤ 0.1 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ) := by
  have hr1 : 1 ≤ r := by omega
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hfd : Module.finrank ℚ ↥(auxField α') ≤ Module.finrank ℚ K := finrank_auxField_le α'
  have h19 : 19 ≤ ph (hL b (Module.finrank ℚ K)) v := ph_ge_nineteen φ α b k c v hst
  have hσpos : ∀ j, 0 < σ j := fun j => hBH.2.2.2.2.1 j
  have hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j := fun j =>
    le_trans (one_div_finrank_le_hmod (α' j) (lamP φ α v L j)) (hBH.2.2.2.2.2.1 j)
  have hSle := sigma_sum_le (K := K) σ hσ
  have hSnn : (0:ℝ) ≤ ∑ j, σ j := Finset.sum_nonneg fun j _ => le_of_lt (hσpos j)
  have hPnn : (0:ℝ) ≤ ∏ j, σ j := Finset.prod_nonneg fun j _ => le_of_lt (hσpos j)
  have hfdR : (Module.finrank ℚ ↥(auxField α') : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast hfd
  have hf2 : ((Module.finrank ℚ ↥(auxField α') : ℝ))^2 ≤ ((Module.finrank ℚ K : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hfdR 2
  have hpw : (Module.finrank ℚ K : ℝ)^(r+2)
      = (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^(r-1)
        * (Module.finrank ℚ K : ℝ)^2 := by
    rw [show r + 2 = (1 + (r - 1)) + 2 by omega, pow_add, pow_add, pow_one]
  calc 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) ^ 2 * (∑ j, σ j)
      ≤ 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^2 * (∑ j, σ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf2 (by positivity)) hSnn
    _ ≤ 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^2
          * ((r : ℝ) * (Module.finrank ℚ K : ℝ)^(r-1) * ∏ j, σ j) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = 4 * (r : ℝ) * (Module.finrank ℚ K : ℝ)^(r+2) * ∏ j, σ j := by
        rw [hpw]; ring
    _ ≤ 0.1 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ)
          * pD r (Module.finrank ℚ K) σ) := slack_core hr hd1 h19 σ hPnn

end Work.BW

end

/- SOURCE: Submission.Work.BW.slack_ge_log_factorial -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `log (n!) ≤ n log n` for `n : ℕ` (from `n! ≤ n^n`). -/
private lemma bwLocal289_log_factorial_le (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  calc Real.log ((n.factorial : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow n n

/-- `log d ≤ X(n,d)` for `n ≥ 2`, `d ≥ 1`, where
`X(n,d) = log C(n,d) − n log d − log(n+d)`.

Indeed `(d)^{n+1}·(n+d) ≤ d^{n+1}·d·(n+1) ≤ C(n,d)`, because `n + d ≤ d(n+1)` and
`(n+1) ≤ 18·(n+1)!·n^{n+1}·32^{n+2}·log(2nd)`; taking logarithms and using
`log(d^{n+1}(n+d)) = (n+1) log d + log(n+d)` gives the claim. -/
private lemma bwLocal289_log_le_Xbw (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    Real.log (d : ℝ) ≤ Xbw n d := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hfacle : (n : ℝ) + 1 ≤ (((n + 1).factorial : ℕ) : ℝ) := by
    have h := Nat.self_le_factorial (n + 1)
    exact_mod_cast h
  have hn1p : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ hn1
  have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
  have hNpos : (0 : ℝ) < 2 * (n : ℝ) * (d : ℝ) := by nlinarith
  have hN4 : (4 : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
  have hlogN1 : (1 : ℝ) ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    (Real.le_log_iff_exp_le hNpos).mpr (by linarith [Real.exp_one_lt_three])
  have h12 : (1:ℝ) * ((n:ℝ)+1) ≤ 18 * (((n+1).factorial : ℕ) : ℝ) :=
    mul_le_mul (by norm_num) hfacle (by linarith) (by norm_num)
  have h123 : (1:ℝ) * ((n:ℝ)+1) * 1 ≤ 18 * (((n+1).factorial:ℕ) : ℝ) * (n:ℝ)^(n+1) :=
    mul_le_mul h12 hn1p (by norm_num) (by positivity)
  have h1234 : (1:ℝ) * ((n:ℝ)+1) * 1 * 1
      ≤ 18 * (((n+1).factorial:ℕ):ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) :=
    mul_le_mul h123 h32 (by norm_num) (by positivity)
  have hA : (n:ℝ) + 1 ≤ 18 * (((n+1).factorial:ℕ):ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2)
      * Real.log (2 * (n:ℝ) * (d:ℝ)) := by
    have h12345 := mul_le_mul h1234 hlogN1 (by norm_num) (by positivity)
    calc (n:ℝ)+1 = (1:ℝ) * ((n:ℝ)+1) * 1 * 1 * 1 := by ring
      _ ≤ _ := h12345
  have hCeq : BakerWustholz.C n d = 18 * (((n+1).factorial:ℕ):ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2)
      * (d:ℝ)^(n+2) * Real.log (2*(n:ℝ)*(d:ℝ)) := by
    rw [BakerWustholz.C, mul_pow]
    ring
  have hCle : ((n:ℝ)+1) * (d:ℝ)^(n+2) ≤ BakerWustholz.C n d := by
    have h1 := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ (d:ℝ)^(n+2))
    rw [hCeq]
    linarith [h1]
  have hnd : (n : ℝ) + (d : ℝ) ≤ (d : ℝ) * ((n : ℝ) + 1) := by
    have h2 := mul_le_mul_of_nonneg_left hd1 hn0
    nlinarith [h2]
  have hprod : (d:ℝ)^(n+1) * ((n:ℝ)+(d:ℝ)) ≤ BakerWustholz.C n d := by
    have h1 : (d:ℝ)^(n+1) * ((n:ℝ)+(d:ℝ)) ≤ (d:ℝ)^(n+1) * ((d:ℝ)*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hnd (by positivity)
    have h2 : (d:ℝ)^(n+1) * ((d:ℝ)*((n:ℝ)+1)) = ((n:ℝ)+1) * (d:ℝ)^(n+2) := by
      rw [pow_succ]
      ring
    linarith [h1, h2.le, h2.ge, hCle]
  rw [Xbw]
  have hlogmono := Real.log_le_log (by positivity : (0:ℝ) < (d:ℝ)^(n+1) * ((n:ℝ)+(d:ℝ))) hprod
  rw [Real.log_mul (by positivity : (d:ℝ)^(n+1) ≠ 0) (by positivity : (n:ℝ)+(d:ℝ) ≠ 0),
    Real.log_pow] at hlogmono
  push_cast at hlogmono ⊢
  linarith [hlogmono]

/-- **Slack estimate (constant form).**  Under the Baker–Wüstholz standing hypotheses and §11 basic
hypothesis, the §13 "slack" term `0.1·pS·pD` dominates `2·[K:ℚ]·log(([F:ℚ])!)`, where
`F = auxField α'`.

Ingredients: `hBH` gives `hmod(α'ⱼ, …) ≤ σⱼ`, and `Work.BW.one_div_finrank_le_hmod` (import
`BW/sysRow_height_bound`) gives `1/[K:ℚ] ≤ hmod`, so `σⱼ ≥ 1/[K:ℚ]` and `∏σⱼ ≥ (1/[K:ℚ])^r`.
Multiplying out `pS = 16 r d h`, `pD = 2r^r(32d)^{r+1}log(2rd)·∏σ` (`d = [K:ℚ]`) with `0.1` gives
`0.1·pS·pD ≥ 3.2·r·h·r^r·32^{r+1}·d²·log(2rd)`.  Use `h ≥ 19` (`Work.BW.ph_ge_nineteen`, import
`BW/ph_ge_nineteen`), `r ≥ 2`, `[F:ℚ] ≤ d` (`Module.finrank_mul_finrank`) and
`log(d!) ≤ d·log d ≤ d·log(2rd)`; the margin is a factor `≫ 10⁵`. -/
theorem slack_ge_log_factorial {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    2 * (Module.finrank ℚ K : ℝ) * Real.log (((Module.finrank ℚ ↥(auxField α')).factorial : ℝ))
      ≤ 0.1 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ) := by
  set dK : ℕ := Module.finrank ℚ K with hdK
  set dF : ℕ := Module.finrank ℚ ↥(auxField α') with hdF
  set hN : ℕ := ph (hL b dK) v with hhN
  set dR : ℝ := (dK : ℝ) with hdR
  set dFR : ℝ := (dF : ℝ) with hdFR
  set hR : ℝ := (hN : ℝ) with hhR
  set rR : ℝ := (r : ℝ) with hrR
  have hdK1 : 1 ≤ dK := by rw [hdK]; exact Module.finrank_pos (R := ℚ) (M := K)
  have hdRpos : (0:ℝ) < dR := by
    rw [hdR]; exact_mod_cast (show (0:ℕ) < dK from by omega)
  have hdRnn : (0:ℝ) ≤ dR := le_of_lt hdRpos
  have hdR1 : (1:ℝ) ≤ dR := by rw [hdR]; exact_mod_cast hdK1
  have hrR2 : (2:ℝ) ≤ rR := by rw [hrR]; exact_mod_cast hr
  have hrR1 : (1:ℝ) ≤ rR := by linarith
  have hrRnn : (0:ℝ) ≤ rR := by linarith
  have h19 : (19:ℝ) ≤ hR := by
    have h := ph_ge_nineteen φ α b k c v hst
    rw [hhR, hhN]
    exact_mod_cast h
  have hRpos : (0:ℝ) < hR := by linarith
  have hRnn : (0:ℝ) ≤ hR := le_of_lt hRpos
  have hdF1 : 1 ≤ dF := by rw [hdF]; exact Module.finrank_pos
  have hdF_le : dF ≤ dK := by
    have h := Module.finrank_mul_finrank ℚ ↥(auxField α') K
    have h1 : 0 < Module.finrank ↥(auxField α') K := Module.finrank_pos
    have h2 : Module.finrank ℚ ↥(auxField α')
        ≤ Module.finrank ℚ ↥(auxField α') * Module.finrank ↥(auxField α') K :=
      Nat.le_mul_of_pos_right _ h1
    rw [hdF, hdK]
    exact le_trans h2 h.le
  have hdR_le : dFR ≤ dR := by
    rw [hdFR, hdR]; exact_mod_cast hdF_le
  have hdFRnn : (0:ℝ) ≤ dFR := by rw [hdFR]; exact Nat.cast_nonneg dF
  -- `log d ≤ h + 1` via `X(n,d) ≤ h'(L)` and `h'(L) ≤ h + 1`
  have hlogd : Real.log dR ≤ hR + 1 := by
    have hX : Xbw n dK ≤ hL b dK := by rw [hdK]; exact hst.2.2.2.2.2.2.1
    have hlog : Real.log (dK:ℝ) ≤ Xbw n dK := bwLocal289_log_le_Xbw n dK hst.1 hdK1
    have hLb : hL b dK ≤ hR + 1 := by
      have hlt : hL b dK + (v:ℝ) * Real.log 2 < (hN : ℝ) + 1 := by
        rw [hhN]; exact Nat.lt_floor_add_one _
      have hv : (0:ℝ) ≤ (v:ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg v) (Real.log_nonneg (by norm_num))
      rw [hhR]
      linarith
    rw [hdR]
    linarith
  have hlogfact : Real.log ((dF.factorial : ℕ) : ℝ) ≤ dR * (hR + 1) := by
    have h1 : Real.log ((dF.factorial : ℕ) : ℝ) ≤ dFR * Real.log dFR := bwLocal289_log_factorial_le dF
    have h2 : Real.log dFR ≤ Real.log dR := by
      rw [hdFR, hdR]
      exact Real.log_le_log (by exact_mod_cast (by omega : (0:ℕ) < dF))
        (by exact_mod_cast hdF_le)
    have h3 : dFR * Real.log dFR ≤ dR * Real.log dR := by
      have ha : dFR * Real.log dFR ≤ dFR * Real.log dR := mul_le_mul_of_nonneg_left h2 hdFRnn
      have hb : dFR * Real.log dR ≤ dR * Real.log dR :=
        mul_le_mul_of_nonneg_right hdR_le (Real.log_nonneg hdR1)
      linarith
    have h4 : dR * Real.log dR ≤ dR * (hR + 1) := mul_le_mul_of_nonneg_left hlogd hdRnn
    linarith
  have hpS : ((pS r dK hN : ℕ) : ℝ) = 16 * rR * dR * hR := by
    rw [show pS r dK hN = 16 * r * dK * hN from rfl]
    push_cast
    rw [← hrR, ← hdR, ← hhR]
  have hpDeq : pD r dK σ = 2 * rR^r * (32 * dR)^(r+1) * Real.log (2 * rR * dR) * ∏ j, σ j := by
    rw [pD]
  have hsig : ∀ j : Fin r, (1:ℝ)/dR ≤ σ j := by
    intro j
    have h1 : (1:ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod (α' j) (lamP φ α v L j) :=
      one_div_finrank_le_hmod (α' j) (lamP φ α v L j)
    have h2 : hmod (α' j) (lamP φ α v L j) ≤ σ j := hBH.2.2.2.2.2.1 j
    have h3 : (1:ℝ) / (Module.finrank ℚ K : ℝ) = (1:ℝ)/dR := by rw [hdR, hdK]
    rw [h3] at h1
    linarith
  have hP : ((1:ℝ)/dR)^r ≤ ∏ j, σ j := by
    have hone : (∏ _j : Fin r, ((1:ℝ)/dR)) ≤ ∏ j, σ j :=
      Finset.prod_le_prod (fun j _ => div_nonneg zero_le_one hdRnn) (fun j _ => hsig j)
    have : (∏ _j : Fin r, ((1:ℝ)/dR)) = ((1:ℝ)/dR)^r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [this] at hone
  -- lower bound for `D = pD r d σ`
  have hDlow : 2 * rR^r * (32 * dR)^(r+1) * 1 * ((1:ℝ)/dR)^r
      ≤ 2 * rR^r * (32 * dR)^(r+1) * Real.log (2 * rR * dR) * ∏ j, σ j := by
    have hAnn : (0:ℝ) ≤ 2 * rR^r * (32 * dR)^(r+1) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hrRnn r))
        (pow_nonneg (mul_nonneg (by norm_num) hdRnn) (r+1))
    have hAnn1 : (0:ℝ) ≤ 2 * rR^r * (32 * dR)^(r+1) * 1 := mul_nonneg hAnn (by norm_num)
    have h2rd : (4:ℝ) ≤ 2 * rR * dR := by nlinarith
    have hL1 : (1:ℝ) ≤ Real.log (2 * rR * dR) :=
      (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < 2 * rR * dR)).mpr
        (by linarith [Real.exp_one_lt_three])
    have hAL : 2 * rR^r * (32 * dR)^(r+1) * 1
        ≤ 2 * rR^r * (32 * dR)^(r+1) * Real.log (2 * rR * dR) :=
      mul_le_mul_of_nonneg_left hL1 hAnn
    have hP0nn : (0:ℝ) ≤ ((1:ℝ)/dR)^r := pow_nonneg (div_nonneg zero_le_one hdRnn) r
    have hALnn : (0:ℝ) ≤ 2 * rR^r * (32 * dR)^(r+1) * Real.log (2 * rR * dR) :=
      le_trans hAnn1 hAL
    exact mul_le_mul hAL hP hP0nn hALnn
  have hdivpow : (32 * dR)^(r+1) * ((1:ℝ)/dR)^r = 32^(r+1) * dR := by
    have hxr : dR^r ≠ 0 := pow_ne_zero _ (ne_of_gt hdRpos)
    have h1 : dR^(r+1) * (dR^r)⁻¹ = dR := by
      rw [← div_eq_mul_inv, div_eq_iff hxr, pow_succ']
    rw [mul_pow, one_div_pow, one_div, mul_assoc, h1]
  have hfour : (4:ℝ) ≤ 3.2 * rR * rR^r * 32^(r+1) := by
    have hpow2 : rR^2 ≤ rR^r := pow_le_pow_right₀ hrR1 hr
    have h4r : (4:ℝ) ≤ rR^r := by
      have h44 : (4:ℝ) ≤ rR^2 := by nlinarith
      linarith
    have h32le : (32:ℝ)^3 ≤ 32^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have s1 : (3.2:ℝ) * 2 ≤ 3.2 * rR := mul_le_mul_of_nonneg_left hrR2 (by norm_num)
    have s2 : (3.2:ℝ) * 2 * 4 ≤ 3.2 * rR * rR^r :=
      mul_le_mul s1 h4r (by norm_num) (mul_nonneg (by norm_num) hrRnn)
    have s3 : (3.2:ℝ) * 2 * 4 * (32:ℝ)^3 ≤ 3.2 * rR * rR^r * 32^(r+1) :=
      mul_le_mul s2 h32le (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) hrRnn) (pow_nonneg hrRnn r))
    have hc : (4:ℝ) ≤ 3.2 * 2 * 4 * (32:ℝ)^3 := by norm_num
    linarith
  have hnum : 2 * (hR + 1) ≤ 3.2 * rR * rR^r * 32^(r+1) * hR := by
    have h4h : 2 * (hR + 1) ≤ 4 * hR := by linarith
    have hh := mul_le_mul_of_nonneg_right hfour hRnn
    linarith
  have hmain : 2 * dR * dR * (hR + 1) ≤ 0.1 * (↑(pS r dK hN) * pD r dK σ) := by
    rw [hpS, hpDeq]
    have h16 : (0:ℝ) ≤ 16 * rR * dR * hR :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrRnn) hdRnn) hRnn
    have hstep : 0.1 * (16 * rR * dR * hR * (2 * rR^r * (32 * dR)^(r+1) * 1 * ((1:ℝ)/dR)^r))
        ≤ 0.1 * (16 * rR * dR * hR *
            (2 * rR^r * (32 * dR)^(r+1) * Real.log (2 * rR * dR) * ∏ j, σ j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDlow h16) (by norm_num)
    have hkey : (2 * rR^r * (32 * dR)^(r+1) * 1 * ((1:ℝ)/dR)^r)
        = 2 * rR^r * 32^(r+1) * dR := by
      have h1 : (2 * rR^r * (32 * dR)^(r+1) * 1 * ((1:ℝ)/dR)^r)
          = (2 * rR^r * (32 * dR)^(r+1)) * ((1:ℝ)/dR)^r := by ring
      rw [h1, mul_assoc, hdivpow]
      ring
    have h2 : 0.1 * (16 * rR * dR * hR * (2 * rR^r * (32 * dR)^(r+1) * 1 * ((1:ℝ)/dR)^r))
        = 3.2 * rR * rR^r * 32^(r+1) * (dR * dR) * hR := by
      rw [hkey]; ring
    have h3 : 2 * dR * dR * (hR + 1) ≤ 3.2 * rR * rR^r * 32^(r+1) * (dR * dR) * hR := by
      have hm := mul_le_mul_of_nonneg_right hnum (mul_nonneg hdRnn hdRnn)
      linarith [hm]
    linarith [hstep, h2, h3]
  calc 2 * dR * Real.log ((dF.factorial : ℕ) : ℝ)
      ≤ 2 * dR * (dR * (hR + 1)) :=
        mul_le_mul_of_nonneg_left hlogfact (by linarith : (0:ℝ) ≤ 2 * dR)
    _ = 2 * dR * dR * (hR + 1) := by ring
    _ ≤ 0.1 * (↑(pS r dK hN) * pD r dK σ) := hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.discr_term_le_weak -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Height

/-- Arithmetic core of the discriminant-term estimate. -/
lemma discr_weak_arith {df : ℕ} {m dF dK X B L : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hdF : (df : ℝ) = dF) (hmul : m * dF = dK) (hm1 : 1 ≤ m) (hdF1 : 1 ≤ dF) (hX : 0 ≤ X)
    (hmain : (1 / 2) * L ≤ Real.log (df.factorial : ℝ) + 2 * dF ^ 3 * X)
    (hslA : 4 * dK * dF ^ 2 * X ≤ B)
    (hslB : 2 * dK * Real.log (df.factorial : ℝ) ≤ B) :
    m * ((1 / 2) * L) ≤ dK ^ 2 * (X + (1 / 2) * r * Real.log 2) + B := by
  have hm0 : (0 : ℝ) ≤ m := le_trans zero_le_one hm1
  have hdF0 : (0 : ℝ) ≤ dF := le_trans zero_le_one hdF1
  have hlog0 : (0 : ℝ) ≤ Real.log (df.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero df))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdK0 : (0 : ℝ) ≤ dK := by nlinarith [hmul, hm0, hdF0]
  have hX0 : (0 : ℝ) ≤ dK ^ 2 * X := mul_nonneg (sq_nonneg _) hX
  have h1 : m * ((1 / 2) * L) ≤ m * (Real.log (df.factorial : ℝ) + 2 * dF ^ 3 * X) :=
    mul_le_mul_of_nonneg_left hmain hm0
  have hmle : m ≤ dK := by nlinarith [hmul, hdF1]
  have h2 : m * Real.log (df.factorial : ℝ) ≤ B / 2 := by
    have h : m * Real.log (df.factorial : ℝ) ≤ dK * Real.log (df.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hmle hlog0
    linarith
  have h3 : m * (2 * dF ^ 3 * X) ≤ dK ^ 2 * X + B / 2 := by
    have hid : m * (2 * dF ^ 3 * X) = 2 * dK * dF ^ 2 * X := by
      have : m * dF ^ 3 = dK * dF ^ 2 := by nlinarith [hmul]
      nlinarith [this]
    linarith [hslA]
  have h4 : m * (Real.log (df.factorial : ℝ) + 2 * dF ^ 3 * X)
      = m * Real.log (df.factorial : ℝ) + m * (2 * dF ^ 3 * X) := by ring
  have h5 : B / 2 + (dK ^ 2 * X + B / 2) ≤ dK ^ 2 * (X + (1 / 2) * r * Real.log 2) + B := by
    have : (0 : ℝ) ≤ dK ^ 2 * ((1 / 2) * (r : ℝ) * Real.log 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  calc m * ((1 / 2) * L) ≤ m * (Real.log (df.factorial : ℝ) + 2 * dF ^ 3 * X) := h1
    _ = m * Real.log (df.factorial : ℝ) + m * (2 * dF ^ 3 * X) := h4
    _ ≤ B / 2 + (dK ^ 2 * X + B / 2) := add_le_add h2 h3
    _ ≤ dK ^ 2 * (X + (1 / 2) * r * Real.log 2) + B := h5

theorem discr_term_le_weak {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    (Module.finrank ↥(auxField α') K : ℝ) *
        ((1 / 2) * Real.log |((NumberField.discr ↥(auxField α') : ℤ) : ℝ)|)
      ≤ (Module.finrank ℚ K : ℝ) ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
        + 0.1 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
            pD r (Module.finrank ℚ K) σ) := by
  have hσpos : ∀ j, 0 < σ j := fun j => hBH.2.2.2.2.1 j
  have hhmod : ∀ j, hmod (α' j) (lamP φ α v L j) ≤ σ j := fun j => hBH.2.2.2.2.2.1 j
  have hgen : IntermediateField.adjoin ℚ (Set.range (alphaF α')) = ⊤ := by
    apply IntermediateField.lift_injective (auxField α')
    rw [IntermediateField.lift_adjoin (F := ℚ) (K := auxField α'), IntermediateField.lift_top]
    congr 1
    ext x
    simp [alphaF_coe]
  -- height hypothesis measured in `F = ℚ(α')`
  have hh : ∀ j : Fin r,
      Height.logHeight₁ (alphaF α' j) ≤ (Module.finrank ℚ ↥(auxField α') : ℝ) * σ j := by
    intro j
    have hK : Height.logHeight₁ ((alphaF α' j : ↥(auxField α')) : K)
        ≤ (Module.finrank ℚ K : ℝ) * σ j := by
      have h1 : Height.logHeight₁ (α' j) / (Module.finrank ℚ K : ℝ)
          ≤ hmod (α' j) (lamP φ α v L j) := le_max_left _ _
      have h2 : Height.logHeight₁ (α' j) / (Module.finrank ℚ K : ℝ) ≤ σ j :=
        le_trans h1 (hhmod j)
      have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
      rw [mul_comm]
      exact (div_le_iff₀ hpos).mp h2
    have hm : (Module.finrank ↥(auxField α') K : ℝ)
        * Height.logHeight₁ (alphaF α' j) ≤ (Module.finrank ℚ K : ℝ) * σ j := by
      rw [← logHeight_one_intermediate (auxField α') (alphaF α' j)]
      exact hK
    have htower : (Module.finrank ℚ K : ℝ)
        = (Module.finrank ↥(auxField α') K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) := by
      rw [← Nat.cast_mul, mul_comm,
        Module.finrank_mul_finrank (F := ℚ) (K := ↥(auxField α')) (A := K)]
    have hmpos : (0 : ℝ) < (Module.finrank ↥(auxField α') K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ↥(auxField α')) (M := K)
    rw [htower, mul_assoc] at hm
    exact le_of_mul_le_mul_left hm hmpos
  have hmain := half_log_discr_le (F := ↥(auxField α')) hr (alphaF α') hgen σ hσpos hh
  have hslA := slack_ge_dK_dF2_sum φ α b k c hst v L α' σ hBH hr
  have hslB := slack_ge_log_factorial φ α b k c hst v L α' σ hBH hr
  have htower : (Module.finrank ↥(auxField α') K : ℝ)
      * (Module.finrank ℚ ↥(auxField α') : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [← Nat.cast_mul, mul_comm,
      Module.finrank_mul_finrank (F := ℚ) (K := ↥(auxField α')) (A := K)]
  have hm1 : (1 : ℝ) ≤ (Module.finrank ↥(auxField α') K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ↥(auxField α')) (M := K)
  have hdF1 : (1 : ℝ) ≤ (Module.finrank ℚ ↥(auxField α') : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := ↥(auxField α'))
  have hX0 : (0 : ℝ) ≤ Finset.univ.sum fun j => σ j :=
    Finset.sum_nonneg (fun j _ => le_of_lt (hσpos j))
  exact discr_weak_arith (df := Module.finrank ℚ ↥(auxField α')) hr rfl htower hm1 hdF1 hX0
    hmain hslA hslB

end Work.BW

end

/- SOURCE: Submission.Work.BW.slack_ge_dK_dF2_sum_tiny -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- **Numeric core of the §13 slack estimate, sharpened constant.**  For `r ≥ 2`, `d ≥ 1`,
`h ≥ 19` and any `σ : Fin r → ℝ` with `∏σ ≥ 0`,

`4·r·d^{r+2}·∏σ ≤ 0.001·pS r d h·pD r d σ`.

Unfolding `pS r d h = 16 r d h` and `pD r d σ = 2 r^r (32d)^{r+1} log(2rd)·∏σ`, both sides carry
a common factor `d^{r+2}·∏σ ≥ 0`, and the assertion reduces to
`4r ≤ 0.032·h·r^{r+1}·32^{r+1}·log(2rd)`.  This follows from `h ≥ 19`, `r^{r+1} ≥ r^3`,
`32^{r+1} ≥ 32^3` and `log(2rd) ≥ 1` (as `2rd ≥ 4 > e`): the right-hand side is at least
`0.032·19·32768·r^3 = 19922.944 r^3`, against the left-hand side `4r` — a margin of a factor
`≈ 5·10^3` in `r^2`. -/
lemma slack_core_tiny {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hP : 0 ≤ ∏ j, σ j) :
    4 * (r:ℝ) * (d:ℝ)^(r+2) * (∏ j, σ j) ≤
      0.001 * ((pS r d h : ℝ) * pD r d σ) := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hhR : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hlog : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_one_lt_three]
  have hbase : 4 * (r:ℝ) ≤
      0.032 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    have hB : (r:ℝ)^3 ≤ (r:ℝ)^(r+1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hC : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
      have h32 : (32:ℝ)^3 = 32768 := by norm_num
      rw [← h32]
      exact pow_le_pow_right₀ (show (1:ℝ) ≤ 32 by norm_num) (show 3 ≤ r + 1 by omega)
    have hA : (0.608:ℝ) ≤ 0.032 * (h:ℝ) := by linarith
    have h1 : 4 * (r:ℝ) ≤ 0.608 * (r:ℝ)^3 * 32768 * 1 := by
      have hr2 : (4:ℝ) ≤ (r:ℝ)^2 := by nlinarith
      have hr0 : (0:ℝ) ≤ (r:ℝ) := by linarith
      nlinarith [hr2, hr0]
    have h2 : 0.608 * (r:ℝ)^3 * 32768 * 1
        ≤ (0.032 * (h:ℝ)) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ)) := by
      have h3 : (0:ℝ) ≤ 0.032 * (h:ℝ) := by positivity
      have h4 : (0:ℝ) ≤ 0.032 * (h:ℝ) * (r:ℝ)^(r+1) := by positivity
      exact mul_le_mul (mul_le_mul (mul_le_mul hA hB (by positivity) h3) hC (by norm_num) h4)
        hlog (by norm_num) (by positivity)
    linarith [h1, h2]
  have hkey : (0.032 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ))) * (d:ℝ)^(r+2) * (∏ j, σ j)
        = 0.001 * ((pS r d h : ℝ) * pD r d σ) := by
    have h1 : (r:ℝ)^(r+1) = (r:ℝ)^r * (r:ℝ) := pow_succ _ _
    have h2 : (d:ℝ)^(r+2) = (d:ℝ) * (d:ℝ)^(r+1) := by
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
    have h3 : (32 * (d:ℝ))^(r+1) = (32:ℝ)^(r+1) * (d:ℝ)^(r+1) := mul_pow _ _ _
    rw [pS, pD]
    push_cast
    rw [h3, h2, h1]
    ring
  calc 4 * (r:ℝ) * (d:ℝ)^(r+2) * (∏ j, σ j)
      ≤ (0.032 * (h:ℝ) * (r:ℝ)^(r+1) * (32:ℝ)^(r+1)
          * Real.log (2 * (r:ℝ) * (d:ℝ))) * (d:ℝ)^(r+2) * (∏ j, σ j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbase (pow_nonneg (by positivity) _)) hP
    _ = 0.001 * ((pS r d h : ℝ) * pD r d σ) := hkey

/-- **Slack estimate (sum form), sharpened constant.**  Under the Baker–Wüstholz standing hypotheses
and the §11 basic hypothesis, the §13 "slack" term `0.001·pS·pD` dominates
`4·[K:ℚ]·[F:ℚ]²·∑σⱼ`, where `F = auxField α'`.

The proof is the same as for `slack_ge_dK_dF2_sum`, with the numeric core `slack_core` replaced by
the sharper `slack_core_tiny` (the constant `0.1` becomes `0.001`, and the numerical margin
`≈ 5·10^3` against the factor `r^2` is more than enough). -/
theorem slack_ge_dK_dF2_sum_tiny {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) ^ 2 * (Finset.univ.sum fun j => σ j)
      ≤ 0.001 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ) := by
  have hr1 : 1 ≤ r := by omega
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hfd : Module.finrank ℚ ↥(auxField α') ≤ Module.finrank ℚ K := finrank_auxField_le α'
  have h19 : 19 ≤ ph (hL b (Module.finrank ℚ K)) v := ph_ge_nineteen φ α b k c v hst
  have hσpos : ∀ j, 0 < σ j := fun j => hBH.2.2.2.2.1 j
  have hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j := fun j =>
    le_trans (one_div_finrank_le_hmod (α' j) (lamP φ α v L j)) (hBH.2.2.2.2.2.1 j)
  have hSle := sigma_sum_le (K := K) σ hσ
  have hSnn : (0:ℝ) ≤ ∑ j, σ j := Finset.sum_nonneg fun j _ => le_of_lt (hσpos j)
  have hPnn : (0:ℝ) ≤ ∏ j, σ j := Finset.prod_nonneg fun j _ => le_of_lt (hσpos j)
  have hfdR : (Module.finrank ℚ ↥(auxField α') : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast hfd
  have hf2 : ((Module.finrank ℚ ↥(auxField α') : ℝ))^2 ≤ ((Module.finrank ℚ K : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hfdR 2
  have hpw : (Module.finrank ℚ K : ℝ)^(r+2)
      = (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^(r-1)
        * (Module.finrank ℚ K : ℝ)^2 := by
    rw [show r + 2 = (1 + (r - 1)) + 2 by omega, pow_add, pow_add, pow_one]
  calc 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) ^ 2 * (∑ j, σ j)
      ≤ 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^2 * (∑ j, σ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf2 (by positivity)) hSnn
    _ ≤ 4 * (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)^2
          * ((r : ℝ) * (Module.finrank ℚ K : ℝ)^(r-1) * ∏ j, σ j) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = 4 * (r : ℝ) * (Module.finrank ℚ K : ℝ)^(r+2) * ∏ j, σ j := by
        rw [hpw]; ring
    _ ≤ 0.001 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ)
          * pD r (Module.finrank ℚ K) σ) := slack_core_tiny hr hd1 h19 σ hPnn

end Work.BW

end

/- SOURCE: Submission.Work.BW.slack_core_lf_tiny -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric core: for `r ≥ 2`, `R ≥ 2`, `H ≥ 19`, `L ≥ 1` we have
`2(H+1) ≤ 0.032 · (32^{r+1} R^{r+1}) H L`. -/
private lemma bwLocal292_slack_core_lf_tiny_numCore {r : ℕ} (hr : 2 ≤ r) {R H L : ℝ}
    (hR : 2 ≤ R) (hH : 19 ≤ H) (hL : 1 ≤ L) :
    2 * (H + 1) ≤ 0.032 * ((32 : ℝ) ^ (r + 1) * R ^ (r + 1)) * H * L := by
  have h3 : 3 ≤ r + 1 := by omega
  have hp32 : (32768 : ℝ) ≤ (32 : ℝ) ^ (r + 1) := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 32 by norm_num) h3
    norm_num at h
    exact h
  have hpR : (8 : ℝ) ≤ R ^ (r + 1) := by
    have h2 : (2 : ℝ) ^ (r + 1) ≤ R ^ (r + 1) := pow_le_pow_left₀ (by norm_num) hR (r + 1)
    have h3' : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) h3
    norm_num at h3'
    linarith
  have hprod : (262144 : ℝ) ≤ (32 : ℝ) ^ (r + 1) * R ^ (r + 1) := by
    have hm := mul_le_mul hp32 hpR (by norm_num) (by positivity)
    norm_num at hm
    exact hm
  have hA : 2 * (H + 1) ≤ 0.032 * (262144 : ℝ) * H := by nlinarith [hH]
  have hB : 0.032 * (262144 : ℝ) * H ≤ 0.032 * (262144 : ℝ) * H * L := by
    have hc : (0 : ℝ) ≤ 0.032 * 262144 * H := by positivity
    simpa using mul_le_mul_of_nonneg_left hL hc
  have hC : 0.032 * (262144 : ℝ) * H * L
      ≤ 0.032 * ((32 : ℝ) ^ (r + 1) * R ^ (r + 1)) * H * L := by
    have hs0 : 0.032 * (262144 : ℝ) ≤ 0.032 * ((32 : ℝ) ^ (r + 1) * R ^ (r + 1)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    have hs1 := mul_le_mul_of_nonneg_right hs0 (by linarith : (0 : ℝ) ≤ H)
    exact mul_le_mul_of_nonneg_right hs1 (by linarith : (0 : ℝ) ≤ L)
  linarith [hA, hB, hC]

theorem slack_core_lf_tiny {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hP : ((1 : ℝ) / (d : ℝ)) ^ r ≤ ∏ j, σ j) :
    2 * (d : ℝ) * (d : ℝ) * ((h : ℝ) + 1) ≤
      0.001 * ((pS r d h : ℝ) * pD r d σ) := by
  have hR2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hD1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH19 : (19 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hRpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hDpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hHpos : (0 : ℝ) < (h : ℝ) := by linarith
  have hLpos : (0 : ℝ) < Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    nlinarith
  have hL1 : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) * (d : ℝ) := by nlinarith
    have hlog : Real.log 4 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) :=
      Real.log_le_log (by norm_num) h4
    have h14 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.exp_one_lt_three]
    linarith
  -- core numeric inequality
  have hnum : 2 * ((h : ℝ) + 1) ≤
      0.032 * ((32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1)) * (h : ℝ)
        * Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    bwLocal292_slack_core_lf_tiny_numCore hr hR2 hH19 hL1
  -- `1 ≤ d^r · ∏ σ` from `hP`
  have hstep : (1 : ℝ) ≤ (d : ℝ) ^ r * (∏ j, σ j) := by
    have hpow : 0 < (d : ℝ) ^ r := pow_pos hDpos r
    have h := mul_le_mul_of_nonneg_right hP (le_of_lt hpow)
    rw [div_pow, one_pow, div_mul_cancel₀ 1 (ne_of_gt hpow)] at h
    linarith [h]
  have hcoefnn : (0 : ℝ) ≤ 32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2
      * (h : ℝ) * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (32 : ℝ) ^ (r + 1) := pow_nonneg (by norm_num) _
    have h2 : (0 : ℝ) ≤ (r : ℝ) ^ (r + 1) := pow_nonneg (le_of_lt hRpos) _
    have h3 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    have h4 : (0 : ℝ) ≤ (h : ℝ) := le_of_lt hHpos
    have h5 : (0 : ℝ) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := le_of_lt hLpos
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) h3)
      h4) h5
  have hle : 32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
        * Real.log (2 * (r : ℝ) * (d : ℝ))
      ≤ 32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
        * Real.log (2 * (r : ℝ) * (d : ℝ)) * ((d : ℝ) ^ r * (∏ j, σ j)) := by
    simpa using mul_le_mul_of_nonneg_left hstep hcoefnn
  have hid : 32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
        * Real.log (2 * (r : ℝ) * (d : ℝ)) * ((d : ℝ) ^ r * (∏ j, σ j))
      = (16 * (r : ℝ) * (d : ℝ) * (h : ℝ)) *
        (2 * (r : ℝ) ^ r * (32 * (d : ℝ)) ^ (r + 1) * Real.log (2 * (r : ℝ) * (d : ℝ))
          * (∏ j, σ j)) := by
    rw [mul_pow, pow_succ (d : ℝ) r, pow_succ (r : ℝ) r]
    ring
  have hAunfold : ((pS r d h : ℝ) * pD r d σ)
      = (16 * (r : ℝ) * (d : ℝ) * (h : ℝ)) *
        (2 * (r : ℝ) ^ r * (32 * (d : ℝ)) ^ (r + 1) * Real.log (2 * (r : ℝ) * (d : ℝ))
          * (∏ j, σ j)) := by
    simp only [pS, pD]
    push_cast
    ring
  have hmain : 32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
        * Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ ((pS r d h : ℝ) * pD r d σ) := by
    rw [hAunfold, ← hid]
    exact hle
  have hfin : 2 * (d : ℝ) * (d : ℝ) * ((h : ℝ) + 1)
      ≤ 0.001 * (32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
          * Real.log (2 * (r : ℝ) * (d : ℝ))) := by
    have hD2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hnum hD2
    have hl : 2 * (d : ℝ) * (d : ℝ) * ((h : ℝ) + 1) = 2 * ((h : ℝ) + 1) * (d : ℝ) ^ 2 := by
      ring
    have he : 0.001 * (32 * (32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1) * (d : ℝ) ^ 2 * (h : ℝ)
          * Real.log (2 * (r : ℝ) * (d : ℝ)))
        = 0.032 * ((32 : ℝ) ^ (r + 1) * (r : ℝ) ^ (r + 1)) * (h : ℝ)
          * Real.log (2 * (r : ℝ) * (d : ℝ)) * (d : ℝ) ^ 2 := by
      have he' : (0.001 : ℝ) * 32 = 0.032 := by norm_num
      rw [← he']
      ring
    rw [hl, he]
    linarith [h2]
  rw [hAunfold]
  have h3 := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 0.001)
  linarith [hfin, h3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.elim_Xbw -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The elementary numerical core of `elim_Xbw`: with the Baker–Wüstholz constant
`C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)` one has
`n^n · d^{n+1} · (n+d) ≤ C(n,d)` for `n ≥ 2`, `d ≥ 1`.

The bound has enormous slack. Dividing by `n^n d^{n+1}` it is equivalent to
`n + d ≤ 18 (n+1)! n · 32^{n+2} · d · log(2nd)`; here `n + d ≤ 2nd`, and
`18 (n+1)! 32^{n+2} log(2nd) ≥ 18 · 6 · 32^4 · 1 ≥ 2` since `n + 1 ≥ 3` and `2nd ≥ 4 > e`. -/
private lemma bwLocal293_C_dominates_prod {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (n : ℝ) ^ n * (d : ℝ) ^ (n + 1) * ((n : ℝ) + (d : ℝ)) ≤ BakerWustholz.C n d := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- `(n+1)! ≥ 3! = 6`
  have hfact : (6 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    have h3 : (3 : ℕ) ≤ n + 1 := by omega
    have h := Nat.factorial_le h3
    norm_num at h
    exact_mod_cast h
  -- `32^(n+2) ≥ 32^4`
  have h32 : (32 : ℝ) ^ 4 ≤ (32 : ℝ) ^ (n + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  -- `log (2nd) ≥ log 4 ≥ 1`
  have harg : (4 : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h2]; linarith
  have hlog : (1 : ℝ) ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    le_trans hlog4 (Real.log_le_log (by norm_num) harg)
  -- the cofactor `18 (n+1)! 32^{n+2} log(2nd)` is `≥ 2`
  have hkey : (2 : ℝ) ≤
      18 * ((n + 1).factorial : ℝ) * (32 : ℝ) ^ (n + 2) * Real.log (2 * (n : ℝ) * (d : ℝ)) := by
    calc (2 : ℝ) ≤ 18 * 6 * 32 ^ 4 * 1 := by norm_num
      _ ≤ 18 * ((n + 1).factorial : ℝ) * (32 : ℝ) ^ (n + 2) *
            Real.log (2 * (n : ℝ) * (d : ℝ)) := by gcongr
  rw [BakerWustholz.C]
  -- `n + d ≤ 2 n d` for `n, d ≥ 1`
  have hnd : (n : ℝ) + (d : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
  have hA : (0 : ℝ) ≤ (n : ℝ) ^ n * (d : ℝ) ^ (n + 1) := by positivity
  calc (n : ℝ) ^ n * (d : ℝ) ^ (n + 1) * ((n : ℝ) + (d : ℝ))
      ≤ (n : ℝ) ^ n * (d : ℝ) ^ (n + 1) * (2 * (n : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hnd hA
    _ = 2 * (n : ℝ) ^ (n + 1) * (d : ℝ) ^ (n + 2) := by rw [pow_succ, pow_succ]; ring
    _ = (n : ℝ) ^ (n + 1) * (d : ℝ) ^ (n + 2) * 2 := by ring
    _ ≤ (n : ℝ) ^ (n + 1) * (d : ℝ) ^ (n + 2) *
          (18 * ((n + 1).factorial : ℝ) * (32 : ℝ) ^ (n + 2) *
            Real.log (2 * (n : ℝ) * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = 18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) *
          Real.log (2 * (n : ℝ) * (d : ℝ)) := by rw [mul_pow]; ring

theorem elim_Xbw {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (n : ℝ) * Real.log n + Real.log d ≤ Work.BW.Xbw n d := by
  -- Exponentiate the target: it suffices to compare `n^n · d^{n+1} · (n+d)` with `C(n,d)`.
  have hmain := bwLocal293_C_dominates_prod hn hd
  have hpos : (0 : ℝ) < (n : ℝ) ^ n * (d : ℝ) ^ (n + 1) * ((n : ℝ) + (d : ℝ)) := by
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hlogm := Real.log_le_log hpos hmain
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogm
  rw [Work.BW.Xbw]
  push_cast at hlogm ⊢
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_factorial_le_dK_mul -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `log (m!) ≤ m log m` for every natural number `m` (from `m! ≤ m^m`). -/
private lemma bwLocal294_log_fact_le_mul_log (m : ℕ) :
    Real.log (((m.factorial : ℕ) : ℝ)) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  have h1 : ((m.factorial : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hpos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  calc Real.log ((m.factorial : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log hpos h1
    _ = (m : ℝ) * Real.log (m : ℝ) := Real.log_pow m m

/-- **BW §11/§13 degree bookkeeping.**  For the intermediate field `F = ℚ(α'₁,…,α'_r) ≤ K`,
`log [F : ℚ]! ≤ [K : ℚ] · (h + 1)` where `h = ⌊h'(L) + v log 2⌋₊`.

Indeed `[F : ℚ] ≤ [K : ℚ]` (`Module.finrank_mul_finrank`), so
`log [F:ℚ]! ≤ [F:ℚ] log [F:ℚ] ≤ [K:ℚ] log [K:ℚ]`, and `log [K:ℚ] ≤ h + 1` because
`log d ≤ Xbw n d` (`elim_Xbw`), `Xbw n d ≤ h'(L)` (standing assumptions) and
`h'(L) ≤ h'(L) + v log 2 < ⌊h'(L) + v log 2⌋₊ + 1` (`Nat.lt_floor_add_one`). -/
theorem log_factorial_le_dK_mul {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ)
    (α' : Fin r → K)
    (hst : Standing φ α b k c) (v : ℕ) :
    Real.log ((Module.finrank ℚ ↥(auxField α')).factorial : ℝ)
      ≤ (Module.finrank ℚ K : ℝ) * ((ph (hL b (Module.finrank ℚ K)) v : ℝ) + 1) := by
  have hn2 : 2 ≤ n := hst.1
  have hX0 : Xbw n (Module.finrank ℚ K) ≤ hL b (Module.finrank ℚ K) := hst.2.2.2.2.2.2.1
  set dK : ℕ := Module.finrank ℚ K with hdK
  set dF : ℕ := Module.finrank ℚ ↥(auxField α') with hdF
  have hdK1 : 1 ≤ dK := by rw [hdK]; exact Module.finrank_pos (R := ℚ) (M := K)
  have hdF1 : 1 ≤ dF := by rw [hdF]; exact Module.finrank_pos
  -- `auxField α'` is an intermediate field of `K`, hence `[F : ℚ] ≤ [K : ℚ]`.
  have hdFle : dF ≤ dK := by
    have h := Module.finrank_mul_finrank ℚ ↥(auxField α') K
    have h1 : 0 < Module.finrank ↥(auxField α') K := Module.finrank_pos
    have h2 : Module.finrank ℚ ↥(auxField α') ≤
        Module.finrank ℚ ↥(auxField α') * Module.finrank ↥(auxField α') K :=
      Nat.le_mul_of_pos_right _ h1
    rw [hdF, hdK]
    exact le_trans h2 h.le
  -- `log [K:ℚ] ≤ h + 1`
  have hlogdK : Real.log (dK : ℝ) ≤ (ph (hL b dK) v : ℝ) + 1 := by
    have hX : Xbw n dK ≤ hL b dK := by simpa only [hdK] using hX0
    have hlog : Real.log (dK : ℝ) ≤ Xbw n dK := by
      have h := elim_Xbw hn2 hdK1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : (1 : ℕ) ≤ n := by omega
        exact_mod_cast this
      have hmul : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hn1)
      linarith
    have hfloor : hL b dK + (v : ℝ) * Real.log 2 < (ph (hL b dK) v : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hv : (0 : ℝ) ≤ (v : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg v) (Real.log_nonneg (by norm_num))
    linarith
  have hdFleR : (dF : ℝ) ≤ (dK : ℝ) := by exact_mod_cast hdFle
  have hlogmono : Real.log (dF : ℝ) ≤ Real.log (dK : ℝ) :=
    Real.log_le_log (by exact_mod_cast hdF1) hdFleR
  have hlogdKnn : (0 : ℝ) ≤ Real.log (dK : ℝ) := Real.log_nonneg (by exact_mod_cast hdK1)
  calc Real.log ((dF.factorial : ℕ) : ℝ)
      ≤ (dF : ℝ) * Real.log (dF : ℝ) := bwLocal294_log_fact_le_mul_log dF
    _ ≤ (dK : ℝ) * Real.log (dK : ℝ) := by
        have h1 : (dF : ℝ) * Real.log (dF : ℝ) ≤ (dF : ℝ) * Real.log (dK : ℝ) :=
          mul_le_mul_of_nonneg_left hlogmono (Nat.cast_nonneg dF)
        have h2 : (dF : ℝ) * Real.log (dK : ℝ) ≤ (dK : ℝ) * Real.log (dK : ℝ) :=
          mul_le_mul_of_nonneg_right hdFleR hlogdKnn
        linarith
    _ ≤ (dK : ℝ) * ((ph (hL b dK) v : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlogdK (Nat.cast_nonneg dK)

end Work.BW

end

/- SOURCE: Submission.Work.BW.slack_ge_log_factorial_tiny -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem slack_ge_log_factorial_tiny {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    2 * (Module.finrank ℚ K : ℝ) * Real.log (((Module.finrank ℚ ↥(auxField α')).factorial : ℝ))
      ≤ 0.001 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ) := by
  set dK : ℕ := Module.finrank ℚ K with hdK
  set dF : ℕ := Module.finrank ℚ ↥(auxField α') with hdF
  set hN : ℕ := ph (hL b dK) v with hhN
  set dR : ℝ := (dK : ℝ) with hdR
  set hR : ℝ := (hN : ℝ) with hhR
  have hdK1 : 1 ≤ dK := by rw [hdK]; exact Module.finrank_pos (R := ℚ) (M := K)
  have hdRpos : (0 : ℝ) < dR := by
    rw [hdR]; exact_mod_cast (show (0 : ℕ) < dK from by omega)
  have hdRnn : (0 : ℝ) ≤ dR := le_of_lt hdRpos
  -- `h = ph (h'(L)) v ≥ 19`
  have h19 : 19 ≤ hN := by rw [hhN, hdK]; exact ph_ge_nineteen φ α b k c v hst
  -- `∏σⱼ ≥ (1/[K:ℚ])^r`
  have hprod : ((1 : ℝ) / dR) ^ r ≤ ∏ j, σ j := by
    have hsig : ∀ j, (1 : ℝ) / dR ≤ σ j := by
      intro j
      have h1 := one_div_finrank_le_hmod (α' j) (lamP φ α v L j)
      have h2 := hBH.2.2.2.2.2.1 j
      have h3 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) = (1 : ℝ) / dR := by rw [hdR, hdK]
      rw [h3] at h1
      linarith
    have hone : (∏ _j : Fin r, ((1 : ℝ) / dR)) ≤ ∏ j, σ j :=
      Finset.prod_le_prod (fun j _ => div_nonneg zero_le_one hdRnn) (fun j _ => hsig j)
    have : (∏ _j : Fin r, ((1 : ℝ) / dR)) = ((1 : ℝ) / dR) ^ r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [this] at hone
  -- `log (dF!) ≤ dR (hR+1)`
  have hlogfact : Real.log ((dF.factorial : ℕ) : ℝ) ≤ dR * (hR + 1) :=
    log_factorial_le_dK_mul φ α b k c α' hst v
  -- numeric core
  have hcore : 2 * dR * dR * (hR + 1) ≤ 0.001 * (↑(pS r dK hN) * pD r dK σ) :=
    slack_core_lf_tiny (r := r) (d := dK) (h := hN) hr hdK1 h19 σ hprod
  calc 2 * dR * Real.log ((dF.factorial : ℕ) : ℝ)
      ≤ 2 * dR * (dR * (hR + 1)) := mul_le_mul_of_nonneg_left hlogfact (by linarith)
    _ = 2 * dR * dR * (hR + 1) := by ring
    _ ≤ 0.001 * (↑(pS r dK hN) * pD r dK σ) := hcore

end Work.BW

end

/- SOURCE: Submission.Work.BW.discr_term_le_tiny -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Height

/-- **Discriminant-term estimate with a small slack constant `0.001`.**

This is `Work.BW.discr_term_le_weak` re-proved with the slack constant `0.1` replaced by
`0.001`; the two quantities that the arithmetic core `discr_weak_arith` must absorb,
`4·[K:ℚ]·[F:ℚ]²·∑σⱼ` and `2·[K:ℚ]·log(([F:ℚ])!)`, are dominated by `0.001·S·D` by the
`_tiny` slack estimates (with a large numerical margin), using
`∑σ ≤ r·dK^{r-1}·∏σ` (`sigma_sum_le`), `dF ≤ dK`, `h ≥ 19` (`ph_ge_nineteen`) and
`∏σ ≥ (1/dK)^r`. -/
theorem discr_term_le_tiny {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (hr : 2 ≤ r) :
    (Module.finrank ↥(auxField α') K : ℝ) *
        ((1 / 2) * Real.log |((NumberField.discr ↥(auxField α') : ℤ) : ℝ)|)
      ≤ (Module.finrank ℚ K : ℝ) ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
        + 0.001 * ((pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
            pD r (Module.finrank ℚ K) σ) := by
  have hσpos : ∀ j, 0 < σ j := fun j => hBH.2.2.2.2.1 j
  have hhmod : ∀ j, hmod (α' j) (lamP φ α v L j) ≤ σ j := fun j => hBH.2.2.2.2.2.1 j
  have hgen : IntermediateField.adjoin ℚ (Set.range (alphaF α')) = ⊤ := by
    apply IntermediateField.lift_injective (auxField α')
    rw [IntermediateField.lift_adjoin (F := ℚ) (K := auxField α'), IntermediateField.lift_top]
    congr 1
    ext x
    simp [alphaF_coe]
  -- height hypothesis measured in `F = ℚ(α')`
  have hh : ∀ j : Fin r,
      Height.logHeight₁ (alphaF α' j) ≤ (Module.finrank ℚ ↥(auxField α') : ℝ) * σ j := by
    intro j
    have hK : Height.logHeight₁ ((alphaF α' j : ↥(auxField α')) : K)
        ≤ (Module.finrank ℚ K : ℝ) * σ j := by
      have h1 : Height.logHeight₁ (α' j) / (Module.finrank ℚ K : ℝ)
          ≤ hmod (α' j) (lamP φ α v L j) := le_max_left _ _
      have h2 : Height.logHeight₁ (α' j) / (Module.finrank ℚ K : ℝ) ≤ σ j :=
        le_trans h1 (hhmod j)
      have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
      rw [mul_comm]
      exact (div_le_iff₀ hpos).mp h2
    have hm : (Module.finrank ↥(auxField α') K : ℝ)
        * Height.logHeight₁ (alphaF α' j) ≤ (Module.finrank ℚ K : ℝ) * σ j := by
      rw [← logHeight_one_intermediate (auxField α') (alphaF α' j)]
      exact hK
    have htower : (Module.finrank ℚ K : ℝ)
        = (Module.finrank ↥(auxField α') K : ℝ) * (Module.finrank ℚ ↥(auxField α') : ℝ) := by
      rw [← Nat.cast_mul, mul_comm,
        Module.finrank_mul_finrank (F := ℚ) (K := ↥(auxField α')) (A := K)]
    have hmpos : (0 : ℝ) < (Module.finrank ↥(auxField α') K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ↥(auxField α')) (M := K)
    rw [htower, mul_assoc] at hm
    exact le_of_mul_le_mul_left hm hmpos
  have hmain := half_log_discr_le (F := ↥(auxField α')) hr (alphaF α') hgen σ hσpos hh
  have hslA := slack_ge_dK_dF2_sum_tiny φ α b k c hst v L α' σ hBH hr
  have hslB := slack_ge_log_factorial_tiny φ α b k c hst v L α' σ hBH hr
  have htower : (Module.finrank ↥(auxField α') K : ℝ)
      * (Module.finrank ℚ ↥(auxField α') : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [← Nat.cast_mul, mul_comm,
      Module.finrank_mul_finrank (F := ℚ) (K := ↥(auxField α')) (A := K)]
  have hm1 : (1 : ℝ) ≤ (Module.finrank ↥(auxField α') K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ↥(auxField α')) (M := K)
  have hdF1 : (1 : ℝ) ≤ (Module.finrank ℚ ↥(auxField α') : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := ↥(auxField α'))
  have hX0 : (0 : ℝ) ≤ Finset.univ.sum fun j => σ j :=
    Finset.sum_nonneg (fun j _ => le_of_lt (hσpos j))
  exact discr_weak_arith (df := Module.finrank ℚ ↥(auxField α')) hr rfl htower hm1 hdF1 hX0
    hmain hslA hslB

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_auxIdx -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem card_auxIdx (r h D0 : ℕ) (Dj : Fin r → ℕ) :
    Fintype.card (AuxIdx r h D0 Dj) = h * (D0 + 1) * ∏ j, (Dj j + 1) := by
  simp only [AuxIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_eqnS -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem card_eqnS (S : ℕ) :
    Fintype.card {s : ℤ // s ∈ Finset.Icc (-(S : ℤ)) S} = 2 * S + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_abs_Icc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The sum of `|s|` over the integer interval `[-S, S]` equals `S * (S + 1)`. -/
theorem sum_abs_Icc (S : ℕ) :
    ∑ s ∈ Finset.Icc (-(S : ℤ)) (S : ℤ), |s| = S * (S + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_Icc_succ_eq_add_endpoints (N := S)]
    rw [ih]
    have h1 : |(↑S + 1 : ℤ)| = ↑S + 1 := abs_of_nonneg (by positivity)
    have h2 : |(-(↑S + 1 : ℤ))| = ↑S + 1 := by rw [abs_neg, h1]
    rw [h1, h2]
    ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_eqnIdx_abs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

theorem sum_eqnIdx_abs (r S T : ℕ) :
    ∑ e : AuxEqnIdx r S T, |((e.1 : ℤ))| = ((Fintype.card (MultIdx r T) * (S * (S + 1)) : ℕ) : ℤ) := by
  rw [Fintype.sum_prod_type]
  trans ∑ x : {s : ℤ // s ∈ Finset.Icc (-(S:ℤ)) S},
      (Fintype.card (MultIdx r T) : ℤ) * |((x : ℤ))|
  · apply Finset.sum_congr rfl
    intro x _
    show (∑ y : MultIdx r T, |(((x : ℤ)))|) = (Fintype.card (MultIdx r T) : ℤ) * |((x : ℤ))|
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [← Finset.mul_sum]
    have hsub : (∑ x : {s : ℤ // s ∈ Finset.Icc (-(S:ℤ)) S}, |((x:ℤ))|)
        = ∑ s ∈ Finset.Icc (-(S:ℤ)) (S:ℤ), |s| :=
      (Finset.sum_subtype (Finset.Icc (-(S:ℤ)) (S:ℤ)) (fun x => Iff.rfl) (fun a => |a|)).symm
    rw [hsub, sum_abs_Icc]
    push_cast
    ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.rowsum_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- `#(AuxEqnIdx r S T) = (2S+1)·#(MultIdx r T)`. -/
theorem card_eqnIdx (r S T : ℕ) :
    Fintype.card (AuxEqnIdx r S T) = (2 * S + 1) * Fintype.card (MultIdx r T) := by
  simp only [AuxEqnIdx, Fintype.card_prod]
  rw [card_eqnS]

/-- The sum of `|s|` over the equation index set, as a real number. -/
theorem sum_abs_eqnIdx (r S T : ℕ) :
    ∑ e : AuxEqnIdx r S T, (((|(e.1 : ℤ)| : ℤ)) : ℝ)
      = (Fintype.card (MultIdx r T) : ℝ) * ((S : ℝ) * ((S : ℝ) + 1)) := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) (sum_eqnIdx_abs r S T)
  push_cast at hc
  rw [← hc]
  exact Finset.sum_congr rfl (fun e _ => by simp only [Int.cast_abs])

/-- Final real arithmetic of `rowsum_le`. -/
private theorem bwLocal301_rowsum_arith {dK dF dN MUp ME rho l X Y Sig2 : ℝ}
    (hK : 0 ≤ dK) (hd : dN = dK * dF) (hden : 0 < MUp - ME)
    (hrho : rho = ME / (MUp - ME))
    (hSig2 : Sig2 ≤ dF * (ME * (X + Y))) :
    dK * (1 / (MUp - ME) * (ME * (1 / 2 * dF * l) + Sig2))
      ≤ 1 / 2 * dN * rho * l + dN * rho * (X + Y) := by
  subst hd
  rw [hrho]
  have hpos : 0 ≤ 1 / (MUp - ME) := le_of_lt (div_pos one_pos hden)
  have h1 : dK * (1 / (MUp - ME) * (ME * (1 / 2 * dF * l) + Sig2))
      ≤ dK * (1 / (MUp - ME) * (ME * (1 / 2 * dF * l) + dF * (ME * (X + Y)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hpos) hK
  refine le_trans h1 (le_of_eq ?_)
  ring_nf

theorem rowsum_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (ι : Fin (r - 1) → Fin n) :
    let d : ℕ := Module.finrank ℚ K
    let h : ℕ := ph (hL b d) v
    let D : ℝ := pD r d σ
    let S : ℕ := pS r d h
    let Mu : ℕ := Fintype.card (AuxIdx r h (pD0 r d σ) (pDj r d σ))
    let Me : ℕ := Fintype.card (AuxEqnIdx r S (pT r d σ))
    let rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me)
    (Module.finrank ↥(auxField α') K : ℝ) * ((1 / ((Mu : ℝ) - Me)) *
        ∑ e : AuxEqnIdx r S (pT r d σ),
          ((1 / 2) * (Module.finrank ℚ ↥(auxField α') : ℝ) * Real.log (Mu : ℝ)
            + Height.logHeight (fun lm => sysRow b k L ι α' h (pD0 r d σ) (pDj r d σ) e lm)))
      ≤ (1 / 2) * (d : ℝ) * rho * Real.log (Mu : ℝ)
        + (d : ℝ) * rho * (1.7 * (h : ℝ) * (11.75 * r * D)
            + (D / d) * ((S : ℝ) * (S + 1) / (2 * (S : ℝ) + 1))) := by
  dsimp only
  -- Abbreviations for the scalar quantities.
  set dNR : ℝ := (Module.finrank ℚ K : ℝ) with hdNR
  set dF : ℝ := (Module.finrank ℚ (auxField α') : ℝ) with hdF
  set dK : ℝ := (Module.finrank (auxField α') K : ℝ) with hdK
  set hN : ℕ := ph (hL b (Module.finrank ℚ K)) v with hhN
  set D : ℝ := pD r (Module.finrank ℚ K) σ with hD
  set D0 : ℕ := pD0 r (Module.finrank ℚ K) σ with hD0
  set Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ with hDj
  set S0 : ℕ := pS r (Module.finrank ℚ K) hN with hS0
  set T : ℕ := pT r (Module.finrank ℚ K) σ with hT
  set Mu : ℕ := Fintype.card (AuxIdx r hN D0 Dj) with hMu
  set Me : ℕ := Fintype.card (AuxEqnIdx r S0 T) with hMe
  set l : ℝ := Real.log (Mu : ℝ) with hl
  set rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me) with hrho
  set X : ℝ := 1.7 * (hN : ℝ) * (11.75 * (r : ℝ) * D) with hX
  set Y : ℝ := D / dNR * ((S0 : ℝ) * ((S0 : ℝ) + 1) / (2 * (S0 : ℝ) + 1)) with hY
  -- Positivity of the degree of `K` over `F = auxField α'`.
  have hdKpos : 0 < dK := by
    rw [hdK]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (auxField α') K)
  -- The degree identity `[K:ℚ] = [K:F]·[F:ℚ]`.
  have hd : dNR = dK * dF := by
    have h := Module.finrank_mul_finrank ℚ (auxField α') K
    rw [hdNR, hdK, hdF, ← h]
    push_cast
    ring
  -- Every row of the §13 system has bounded height.
  have hrow : ∀ e : AuxEqnIdx r S0 T,
      Height.logHeight (fun lm => sysRow b k L ι α' hN D0 Dj e lm)
        ≤ dF * (X + (((|(e.1 : ℤ)| : ℤ)) : ℝ) * D / dNR) := by
    intro e
    have h := sysRow_height_bound φ α b k c hst hr v L α' σ hBH ι e
    simpa only [hdF, hX, hD, hdNR, hhN, hD0, hDj] using h
  -- `Me < Mu`, hence the Siegel denominator is positive.
  have hMuMeR : 0 < (Mu : ℝ) - (Me : ℝ) := by
    have h19 : 19 ≤ hN := by rw [hhN]; exact ph_ge_nineteen φ α b k c v hst
    have hσ1 : ∀ j, (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ σ j := by
      intro j
      exact le_trans (one_div_finrank_le_hmod (α' j) (lamP φ α v L j))
        (hBH.2.2.2.2.2.1 j)
    have hlt : Me < Mu := by
      have h := (Mu_ge_Me (K := K) r hN hr h19 σ hσ1).2
      have h2 : Fintype.card (AuxEqnIdx r S0 T) < hN * (D0 + 1) * ∏ j, (Dj j + 1) := by
        simpa only [hS0, hT, hD0, hDj] using h
      rw [hMe, hMu, card_auxIdx]
      exact h2
    have hcast : ((Mu - Me : ℕ) : ℝ) = (Mu : ℝ) - (Me : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    rw [← hcast]
    exact_mod_cast (Nat.sub_pos_of_lt hlt)
  -- Abbreviate the sum of the row heights.
  obtain ⟨Sig2, hSig2def⟩ : ∃ z : ℝ, z = ∑ e : AuxEqnIdx r S0 T,
      Height.logHeight (fun lm => sysRow b k L ι α' hN D0 Dj e lm) := ⟨_, rfl⟩
  -- The sum of the row heights is bounded by `dF·(Me·(X+Y))`.
  have hsum1 : Sig2 ≤ ∑ e : AuxEqnIdx r S0 T,
      dF * (X + (((|(e.1 : ℤ)| : ℤ)) : ℝ) * D / dNR) := by
    rw [hSig2def]
    exact Finset.sum_le_sum (fun e _ => hrow e)
  have hSig2 : Sig2 ≤ dF * (Me * (X + Y)) := by
    refine le_trans hsum1 (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMe]
    have hMeQ : (Me : ℝ) * ((S0 : ℝ) * ((S0 : ℝ) + 1) / (2 * (S0 : ℝ) + 1))
        = (Fintype.card (MultIdx r T) : ℝ) * ((S0 : ℝ) * ((S0 : ℝ) + 1)) := by
      have hS : (2 * (S0 : ℝ) + 1) ≠ 0 := by positivity
      rw [hMe, card_eqnIdx r S0 T]
      push_cast
      field_simp
    have hsumg : ∑ e : AuxEqnIdx r S0 T, (((|(e.1 : ℤ)| : ℤ)) : ℝ) * D / dNR
        = (Me : ℝ) * Y := by
      have h1 : ∑ e : AuxEqnIdx r S0 T, (((|(e.1 : ℤ)| : ℤ)) : ℝ) * D / dNR
          = ∑ e : AuxEqnIdx r S0 T, (((|(e.1 : ℤ)| : ℤ)) : ℝ) * (D / dNR) :=
        Finset.sum_congr rfl (fun e _ => mul_div_assoc _ _ _)
      have h2 : ∑ e : AuxEqnIdx r S0 T, (((|(e.1 : ℤ)| : ℤ)) : ℝ) * (D / dNR)
          = (∑ e : AuxEqnIdx r S0 T, (((|(e.1 : ℤ)| : ℤ)) : ℝ)) * (D / dNR) := by
        rw [Finset.sum_mul]
      rw [h1, h2, sum_abs_eqnIdx, ← hMeQ, hY]
      ring
    rw [hsumg]
    ring
  -- Split the sum in the goal.
  have hsplit : ∑ e : AuxEqnIdx r S0 T,
        (1 / 2 * dF * l + Height.logHeight (fun lm => sysRow b k L ι α' hN D0 Dj e lm))
      = (Me : ℝ) * (1 / 2 * dF * l) + Sig2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hMe, ← hSig2def]
  have key : dK * (1 / ((Mu : ℝ) - Me) * ((Me : ℝ) * (1 / 2 * dF * l) + Sig2))
      ≤ 1 / 2 * dNR * rho * l + dNR * rho * (X + Y) :=
    bwLocal301_rowsum_arith (le_of_lt hdKpos) hd hMuMeR hrho hSig2
  rw [hsplit]
  exact key

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qval_eq_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- Coercion of an integer power from an `IntermediateField` to the ambient field. -/
lemma IntermediateField.coe_intCast_zpow {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : IntermediateField K L) (x : S) (m : ℤ) : ((x ^ m : S) : L) = (x : L) ^ m := by
  rw [← Subfield.subtype_apply (s := S.toSubfield) (x := x ^ m),
      ← Subfield.subtype_apply (s := S.toSubfield) (x := x)]
  exact map_zpow₀ (S.toSubfield.subtype) x m

theorem Qval_eq_sum {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (α' : Fin r → K) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) :
    Qval φ b k L ι α' h D0 Dj p t0 t s
      = ∑ lm, φ (p lm) * φ (((coefF b k L ι α' h D0 Dj t0 t s lm : auxField α') : K)) := by
  rw [Qval]
  apply Finset.sum_congr rfl
  intro lm _
  rw [coefF]
  simp only [IntermediateField.coe_mul, IntermediateField.coe_prod,
    IntermediateField.coe_intCast_zpow, SubfieldClass.coe_ratCast, map_mul, map_prod,
    map_zpow₀, alphaF_coe]
  rw [map_ratCast, coefRat]
  push_cast
  simp only [← Delta_eq_deltaRat, ← Theta_eq_thetaRat, gamInt_cast]
  push_cast
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.aux_poly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# aux_poly — BW §12–13 (p. 37–41); 3–6k lines, medium-high risk (numerics)

**Claim.** Under `Standing` and `BH` at `r ≥ 2` with a valid `ι`, there is a nonzero
`p : AuxIdx → K` satisfying (9) and `h(p) ≤ 0.85SD` (12).

## Proof (as formalised)

`D, D₀, Dⱼ, h, S, T` are the §13 parameters.  `F = ℚ(α') ≤ K`, `d = [K:ℚ]`, `d_F = [F:ℚ]`.

1. `h ≥ 19` (`ph_ge_nineteen`) and `σⱼ ≥ 1/d` (`hmod ≥ 1/d`).
2. Siegel's box principle (`siegel_fintype`, from BW L1) over `F` for the linear system whose
   equation `(s,t)` is the row `sysRow` (the coefficients of `Q(s,α'^s;t) = 0` written in `F`);
   the number of equations is `Me = (2S+1)binom(T+r,r)`, the number of unknowns is
   `Mu = h(D₀+1)∏(Dⱼ+1) ≥ 3.3·Me` (`Mu_ge_Me`), so a nontrivial integral solution `x` exists.
3. `Qval_eq_sum` identifies `Qval` with `∑ lm, φ(p lm)·φ(coef lm)`, so the `φ`-image of the
   system gives the vanishing (9) for `p = x` viewed in `K`.
4. Heights: `h_K(p) = [K:F]·h_F(x)` (`logHeight_intermediate`), the Siegel bound splits into the
   discriminant term (`discr_term_le`), the row-sum term (`rowsum_le`, using the row height bound
   `sysRow_height_bound`: `Tijdeman` integrality, `norm_Theta_le`, `norm_Delta_le`,
   `ulcm_le_four_pow`, `logHeight_intTuple_le`, `logHeight_monomial_le`), and the final
   arithmetic (`aux_poly_arith`).
-/

namespace Work.BW

set_option maxHeartbeats 2000000

open Complex Height

open scoped NumberField

/-- BW §12–13: under the standing assumptions and the basic hypothesis at `r ≥ 2`, Siegel's
box principle over `ℚ(α')` gives coefficients `p(λ) ∈ K`, not all zero, with `Q(s, α'^s; t) = 0` for
`|s| ≤ S`, `t₀+⋯+t_{r-1} ≤ T` (BW (9)) and `h(p) ≤ 0.85 S D` (BW (12)). -/
theorem aux_poly {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (ι : Fin (r - 1) → Fin n) (hι : IotaOK b k L ι) :
    ∃ p : AuxIdx r (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) → K,
      p ≠ 0 ∧
      (∀ (s : ℤ), |s| ≤ (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℤ) →
        ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
          t0 + ∑ m, t m ≤ pT r (Module.finrank ℚ K) σ →
          Qval φ b k L ι α' (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
            (pDj r (Module.finrank ℚ K) σ) p t0 t s = 0) ∧
      Height.logHeight p ≤
        0.85 * (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ := by
  classical
  obtain ⟨hn2, hα0, hlindep, hgcd, hbk, hmodmax, hXbwle, hce, hclog⟩ := hst
  obtain ⟨hLind, hbspan, hα'ne, hKum, hσpos, hmodα', hLsum, hκprod⟩ := hBH
  have hst' : Standing φ α b k c :=
    ⟨hn2, hα0, hlindep, hgcd, hbk, hmodmax, hXbwle, hce, hclog⟩
  have hBH' : BH φ α b v c r L α' σ :=
    ⟨hLind, hbspan, hα'ne, hKum, hσpos, hmodα', hLsum, hκprod⟩
  set d : ℕ := Module.finrank ℚ K with hd
  set hh : ℕ := ph (hL b d) v with hhh
  set DD : ℝ := pD r d σ with hDD
  set SS : ℕ := pS r d hh with hSS
  set TT : ℕ := pT r d σ with hTT
  set D0 : ℕ := pD0 r d σ with hD0
  set Dj : Fin r → ℕ := pDj r d σ with hDj
  -- `hh ≥ 19`
  have hh19 : 19 ≤ hh := by
    rw [hhh, hd]
    exact ph_ge_nineteen φ α b k c v ⟨hn2, hα0, hlindep, hgcd, hbk, hmodmax, hXbwle, hce, hclog⟩
  -- `σⱼ ≥ 1/d`
  have hσ1 : ∀ j, 1 / (d : ℝ) ≤ σ j := by
    intro j
    have h := hmodα' j
    rw [hmod] at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h
  set F : IntermediateField ℚ K := auxField α' with hF
  haveI : FiniteDimensional ℚ ↥F := inferInstance
  haveI : NumberField ↥F := inferInstance
  -- cardinalities
  have hMu : Fintype.card (AuxIdx r hh D0 Dj) = hh * (D0 + 1) * ∏ j, (Dj j + 1) :=
    card_auxIdx r hh D0 Dj
  obtain ⟨hMe3, hMe_lt⟩ := Mu_ge_Me (K := K) r hh hr hh19 σ hσ1
  have hcard : Fintype.card (AuxEqnIdx r SS TT) < Fintype.card (AuxIdx r hh D0 Dj) := by
    rw [hMu]
    exact hMe_lt
  -- Siegel's box principle over `F = ℚ(α')`
  obtain ⟨x, hxne, hxeq, hxle⟩ := siegel_fintype_ball (F := ↥F) hcard
    (fun (e : AuxEqnIdx r SS TT) (lm : AuxIdx r hh D0 Dj) =>
      (sysRow b k L ι α' hh D0 Dj e lm : ↥F))
  refine ⟨fun lm => ((x lm : ↥F) : K), ?_, ?_, ?_⟩
  · -- the solution is nontrivial
    intro hp
    apply hxne
    funext lm
    have h := congrFun hp lm
    have h1 : (((x lm : 𝓞 ↥F) : ↥F)) = 0 := Subtype.coe_injective h
    exact Subtype.coe_injective h1
  · -- the vanishing of `Q(s, α'^s; t)`
    intro s hs t0 t ht
    have hs' : s ∈ Finset.Icc (-(SS : ℤ)) (SS : ℤ) := by
      rw [Finset.mem_Icc]
      exact abs_le.mp hs
    let e : AuxEqnIdx r SS TT := ⟨⟨s, hs'⟩, ⟨(t0, t), ht⟩⟩
    have he := hxeq e
    have h2 : (∑ lm : AuxIdx r hh D0 Dj,
        φ (((sysRow b k L ι α' hh D0 Dj e lm : ↥F) : K)) *
          φ (((x lm : ↥F) : K))) = 0 := by
      have h3 : (φ.comp (algebraMap ↥F K))
          (∑ lm : AuxIdx r hh D0 Dj,
            (sysRow b k L ι α' hh D0 Dj e lm : ↥F) * ((x lm : ↥F))) = 0 := by
        rw [he, map_zero]
      have hexp : (∑ lm : AuxIdx r hh D0 Dj,
            (φ.comp (algebraMap ↥F K))
              ((sysRow b k L ι α' hh D0 Dj e lm : ↥F) * ((x lm : ↥F)))) =
          ∑ lm, φ (algebraMap ↥F K (sysRow b k L ι α' hh D0 Dj e lm : ↥F)) *
              φ (algebraMap ↥F K ((x lm : ↥F))) := by
        refine Finset.sum_congr rfl (fun lm _ => ?_)
        simp only [RingHom.comp_apply, map_mul]
      rw [map_sum] at h3
      rw [hexp] at h3
      first
        | exact h3
        | simpa only [Subfield.algebraMap_ofSubfield] using h3
        | simpa using h3
    have hq : Qval φ b k L ι α' hh D0 Dj
        (fun lm : AuxIdx r hh D0 Dj => ((x lm : ↥F) : K)) t0 t s
        = ∑ lm : AuxIdx r hh D0 Dj,
            φ (((x lm : ↥F) : K)) *
              φ (((coefF b k L ι α' hh D0 Dj t0 t s lm : auxField α') : K)) :=
      Qval_eq_sum φ α b k L ι α' hh D0 Dj _ t0 t s
    rw [hq]
    have key : (∑ lm : AuxIdx r hh D0 Dj,
        φ (((x lm : ↥F) : K)) *
          φ (((coefF b k L ι α' hh D0 Dj t0 t s lm : auxField α') : K)))
        = ∑ lm : AuxIdx r hh D0 Dj,
            φ (((sysRow b k L ι α' hh D0 Dj e lm : ↥F) : K)) *
              φ (((x lm : ↥F) : K)) := by
      refine Finset.sum_congr rfl (fun lm _ => ?_)
      simp only [sysRow]
      exact mul_comm _ _
    rw [key]
    exact h2
  · -- the height bound
    have h1 : Height.logHeight (fun lm => ((x lm : ↥F) : K)) ≤
        (Module.finrank ↥F K : ℝ) *
            ((1 / 2) * Real.log |((NumberField.discr ↥F : ℤ) : ℝ)|) +
          (Module.finrank ↥F K : ℝ) *
            ((1 / ((Fintype.card (AuxIdx r hh D0 Dj) : ℝ) - Fintype.card (AuxEqnIdx r SS TT))) *
              ∑ e : AuxEqnIdx r SS TT,
                ((1 / 2) * (Module.finrank ℚ ↥F : ℝ) *
                    Real.log (Fintype.card (AuxIdx r hh D0 Dj)) +
                  Height.logHeight (fun lm => (sysRow b k L ι α' hh D0 Dj e lm : ↥F)))) +
          (Module.finrank ↥F K : ℝ) *
            ((Module.finrank ℚ ↥F : ℝ) * Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
              (Fintype.card (AuxIdx r hh D0 Dj) : ℝ))) := by
      rw [logHeight_intermediate F (fun lm => (x lm : ↥F))]
      calc (Module.finrank ↥F K : ℝ) * Height.logHeight (fun lm => (x lm : ↥F))
          ≤ (Module.finrank ↥F K : ℝ) *
              ((1 / 2) * Real.log |((NumberField.discr ↥F : ℤ) : ℝ)| +
                (1 / ((Fintype.card (AuxIdx r hh D0 Dj) : ℝ) -
                    Fintype.card (AuxEqnIdx r SS TT))) *
                  ∑ i : AuxEqnIdx r SS TT,
                    ((1 / 2) * (Module.finrank ℚ ↥F : ℝ) *
                        Real.log (Fintype.card (AuxIdx r hh D0 Dj)) +
                      Height.logHeight (fun lm => (sysRow b k L ι α' hh D0 Dj i lm : ↥F))) +
                (Module.finrank ℚ ↥F : ℝ) * Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
                  (Fintype.card (AuxIdx r hh D0 Dj) : ℝ))) :=
            mul_le_mul_of_nonneg_left hxle (by positivity)
        _ = _ := by ring
    have h2 := discr_term_le_tiny (K := K) φ α b k c hst' v L α' σ hBH' hr
    have h3 := rowsum_le (K := K) φ α b k c hst' hr v L α' σ hBH' ι
    have h4 := aux_poly_arith_final (K := K) hr hh hh19 σ hσ1
    -- the transported ball term: `[K:F]·d_F·log(4 d_F Mu) = d·log(4 d_F Mu) ≤ d·log(4 d Mu)`
    have hfd : (Module.finrank ↥F K : ℝ) * (Module.finrank ℚ ↥F : ℝ) = (d : ℝ) := by
      have h := Module.finrank_mul_finrank ℚ ↥F K
      have h2 : (d : ℕ) = Module.finrank ℚ ↥F * Module.finrank ↥F K := by
        rw [show (d : ℕ) = Module.finrank ℚ K from rfl, ← h]
      rw [h2]
      push_cast
      ring
    have heF1 : (1 : ℝ) ≤ (Module.finrank ↥F K : ℝ) := by
      have h : 1 ≤ Module.finrank ↥F K :=
        Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ↥F) (M := K)).ne'
      exact_mod_cast h
    have hdFpos : (0 : ℝ) < (Module.finrank ℚ ↥F : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := ↥F)
    have hdFle : (Module.finrank ℚ ↥F : ℝ) ≤ (d : ℝ) := by
      calc (Module.finrank ℚ ↥F : ℝ) = (Module.finrank ℚ ↥F : ℝ) * 1 := by ring
        _ ≤ (Module.finrank ℚ ↥F : ℝ) * (Module.finrank ↥F K : ℝ) :=
            mul_le_mul_of_nonneg_left heF1 hdFpos.le
        _ = (d : ℝ) := by rw [mul_comm]; exact hfd
    have hMu1 : (1 : ℝ) ≤ (Fintype.card (AuxIdx r hh D0 Dj) : ℝ) := by
      have hh1 : 1 ≤ hh := le_trans (by norm_num) hh19
      have hne : Nonempty (AuxIdx r hh D0 Dj) :=
        ⟨⟨⟨0, hh1⟩, ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩⟩⟩
      have h : 1 ≤ Fintype.card (AuxIdx r hh D0 Dj) := Fintype.card_pos_iff.mpr hne
      exact_mod_cast h
    have h5 : (Module.finrank ↥F K : ℝ) *
        ((Module.finrank ℚ ↥F : ℝ) * Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
          (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)))
        ≤ (d : ℝ) * Real.log (4 * (d : ℝ) * (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)) := by
      have harg : 4 * (Module.finrank ℚ ↥F : ℝ) * (Fintype.card (AuxIdx r hh D0 Dj) : ℝ) ≤
          4 * (d : ℝ) * (Fintype.card (AuxIdx r hh D0 Dj) : ℝ) := by nlinarith [hdFle, hMu1]
      have hlog := Real.log_le_log (by nlinarith [hdFpos, hMu1]) harg
      calc (Module.finrank ↥F K : ℝ) *
            ((Module.finrank ℚ ↥F : ℝ) * Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
              (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)))
          = ((Module.finrank ↥F K : ℝ) * (Module.finrank ℚ ↥F : ℝ)) *
              Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
                (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)) := by ring
        _ = (d : ℝ) * Real.log (4 * (Module.finrank ℚ ↥F : ℝ) *
              (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)) := by rw [hfd]
        _ ≤ (d : ℝ) * Real.log (4 * (d : ℝ) * (Fintype.card (AuxIdx r hh D0 Dj) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
    simp only [hd, hhh, hSS, hTT, hDD, hD0, hDj] at h1 h2 h3 h4 h5 hMu ⊢
    rw [hMu] at h1 h3 h5
    linarith [h1, h2, h3, h4, h5]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ACBase -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# analytic_core — BW §14–20 (p. 41–59); 10–20k lines, high risk (long, numerically tight)

**Claim.** Assume `p` satisfies (9) and (12), and `log|Λ| ≤ -9·2^rSD` (10). Then some `P` has
`PolyOut`: it is nonzero, has the degree bounds, and vanishes to order `ξT^{(I)}` along `∂*` at
`(s, α'^s)` for `0 ≤ s ≤ 2S^{(I)}`.

**Sub-lemmas.** Split this one further; each step follows the BW section named.
1. **§14 auxiliary functions.**
   * Set `f(z) = Q(z, e^{M₁},…; t)` along `zⱼ = 2^{-v}z log αⱼ`, and `g(z) = Q(z, α'^z; t)`.
   * Prove (13) `log|f(z)| ≤ ln(p) + hT* + 0.204SD/d + 1.008|z|D`.
   * Prove (14) `log|f - g| ≤ ln(p) + hT* + {0.205/d + 1.01|z|/S - 9·2^r}SD`.
   * The key inequality is `|Λz|D ≤ 0.001|z|D`, from (10).
2. **§15 algebraic estimates (product formula over `K`, and over `K' = K(α'^{1/2})` for
   `s/2`).**
   * Prove (15) and (16) `log|f(z)/f(s)| ≤ dhT* + 1.055SD + 1.008(|z|+|s|)D`.
   * Prove (17) and (18), including the 2-adic Kummer term `2h(D₀+1)log|2|_v`.
   * This needs `[K(α'^{1/2}):K] = 2^r`, from `kummer_indep`.
3. **§16 differential Lemma 6.** `∂*^{t'}Q(t'')` lies in the span of `Q(t)` with
   `∑t ≤ T'+T''`. This is pure polynomial algebra over `Δ`, `Π`, `Θ`, and it needs BW §12's
   independence of `(Δ(z+j;k))^l` (Baker's book, Ch. 3 L2).
4. **§17 differential estimates (21) and (22)** for `f_m(l)/f(s)`.
5. **§18 finite Blaschke products.** Prove (23)–(25): elementary complex analysis on `|z| = R`,
   plus Stirling `X! ≥ (X/e)^X√(2πX)` (Mathlib: `Stirling.le_factorial`-type lemmas).
6. **§19 extrapolation.** Induct on `J = 0..r-1`.
   * Use the Cauchy integral `𝒥 - ℐ = f(s)/F(s)` with `F = B(z;S')^{T'+1}` and `R = 7·2S'`.
   * Then pass to half-integers via the lacunary product `B'`.
   * Mathlib has `Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`
     (Cauchy formula) and `circleIntegral` bounds.
7. **§20 Kummer descent.** Use the decomposition (28) and Lemma 7.
   * Iterate `I = [50 log(2rd)]` times with `S^{(I)} = ξ^{-rI}S` and `T^{(I)} = ξ^{rI}T`.
   * Check `aI + b^{-I} ≤ 1` with `a = 0.044/(2.5log 2rd)` and `b = 2ξ^r`.
   * Output `P = Q^{(I)}(·;0)` in the variables `Y^{(I)}`. The points are `(s, α'^s)` again,
     because each step substitutes `Y₀ = ½Y₀^{(1)}` and `Yⱼ² = Yⱼ^{(1)}`.

**Numerics.** For `J ≥ 4` the §19 margin is `-0.05S'D`, and `J = 0..3` must be checked
separately with `ξ ≥ 1 - 0.536/(J+2)`. Encode every numeric step as a separate `norm_num`/`nlinarith`
lemma over the real parameters, **before** doing the analysis.
-/


open MvPolynomial

/-! ### Road map for `analytic_core` (BW §14–20)

What is already formalised in this file (all sorry-free):

* `obstruction_aux`, `mvpoly_eq_zero_of_ptS_vanishing` — the sharp obstruction: a polynomial
  constant in `Y₁,…,Y_r` which vanishes on `deg_{Y₀}P + 2` points of the curve is `0`.
* `Qpoly` — the auxiliary polynomial `Q(Y;t)` of BW §13.
* `Qval_eq_eval_Qpoly` — BW §13: `Qval = eval (ptS (lamP …) s) (Qpoly …)`, i.e. hypothesis
  (9) says exactly that the auxiliary polynomial and all its `t`-twists vanish at the points
  of the small range.
* `Qpoly_vanishing_of_hp9` — the direct corollary (input to the extrapolation §19).

Delegated and proved elsewhere (import them when needed):

* `Submission.Work.BW.Qpoly_degreeOf` — `deg_{Y₀}Qpoly ≤ h(D₀+1)`, `deg_{Y_{j+1}}Qpoly ≤ D_j`.
* `Submission.Work.BW.applyDer_Qpoly_span` — BW §16 (differential Lemma 6): the derivative
  `∂₀^{t₀}∏∂*^{t_m} Q(·;0)` lies in the span of the twists `Q(·;t')` with
  `t₀`-order fixed and `∑t' ≤ ∑t`; the proof is the universal triangular identity
  `x^N = ∑_{k≤N} β_{N,k}Δ(x,k)` with constant rational `β`.
* `Submission.Work.BW.parity_decomposition` — BW §20, step 1: the parity decomposition
  `P = ∑_ε Y^ε σ(R_ε)` with halved `Y_{j+1}`-degrees, which is what the substitution
  `Y_{j+1}² ↦ Y_{j+1}` of the descent consumes.
* `Submission.Work.BW.not_polyOut_of_small_degrees` — the obstruction certificate: no `P`
  satisfies `PolyOut` when `⌊pDj/2^{pI}⌋ = 0` and the `s`-range exceeds `deg_{Y₀}`'s budget.

Still missing for `analytic_core` itself (the analytic core of the paper):

* §14–§18: the auxiliary-function estimates (13)–(22) (`f(z) = Q(z, e^{M}; t)`,
  `g(z) = Q(z, α'^z; t)`), using (10) for `|f - g|`, the product formula, and the
  Blaschke-product/Stirling estimates (23)–(25);
* §19: the extrapolation in `J = 0..r-1`, via the Cauchy integral with
  `F = B(z;S')^{T'+1}`, extending the `s`-range to `2S^{(I)}` and shrinking the
  derivative orders;
* §20: the Kummer/half-integer step: from the vanishing of `Q(s/2, α'^{s/2})` for one choice
  of the `2^r` square roots deduce that each component `R_ε` of the parity decomposition
  vanishes (uses `Work.BW.kummer_indep`, `KummerCond`), then iterate `pI` times.

These are the pieces that remain before `analytic_core` can be assembled from the
hypotheses `hp9`, `hp12`, `h10` above.
-/

namespace Work.BW

/-- Auxiliary: for `P` constant in `Y₁,…`, the polynomial `Q = ∑_κ P.coeff κ · X^{κ 0}`
encodes `P` completely, and its values along `ptS` are those of `P`. -/
lemma obstruction_aux {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : ∀ j : Fin (r + 1), j ≠ 0 → P.degreeOf j = 0) :
    let Q : Polynomial ℂ := ∑ κ ∈ P.support, Polynomial.C (P.coeff κ) * Polynomial.X ^ (κ 0)
    Q.natDegree ≤ P.degreeOf 0 ∧
    (∀ s : ℕ, MvPolynomial.eval (ptS ℓ s) P = Q.eval (s : ℂ)) ∧
    P = Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1))) Q := by
  classical
  intro Q
  have key0 : ∀ κ ∈ P.support, κ 0 ≤ P.degreeOf 0 :=
    fun κ hκ => (MvPolynomial.degreeOf_le_iff (n := (0 : Fin (r+1))) (f := P)
      (d := P.degreeOf 0)).mp le_rfl κ hκ
  have key : ∀ κ ∈ P.support, (∀ j : Fin (r+1), j ≠ 0 → κ j = 0) := by
    intro κ hκ j hj
    have h := (MvPolynomial.degreeOf_le_iff (n := j) (f := P) (d := 0)).mp (le_of_eq (hP j hj))
    exact Nat.le_zero.mp (h κ hκ)
  have hline : ∀ κ ∈ P.support, Finsupp.single (0 : Fin (r+1)) (κ 0) = κ := by
    intro κ hκ
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · rw [Finsupp.single_eq_of_ne (by simpa using hj)]
      exact (key κ hκ j hj).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (by have := key0 κ hκ; omega)]
  · intro s
    rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    rw [Finset.prod_eq_single (0 : Fin (r+1))]
    · simp [ptS]
    · intro b _ hb
      rw [key κ hκ b hb, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [MvPolynomial.as_sum P, map_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one, hline κ hκ]





/-- **Core obstruction.** A polynomial `P ∈ ℂ[Y₀,…,Y_r]` which is constant in `Y₁,…,Y_r`
(i.e. `deg_{Y_j} P = 0` for all `j ≠ 0`) and vanishes at the points `ptS ℓ s` of the curve
`s ↦ (s, e^{sℓ₁}, …)` for `s = 0, …, deg_{Y₀}P + 1` must be identically zero. -/
lemma mvpoly_eq_zero_of_ptS_vanishing {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : ∀ j : Fin (r + 1), j ≠ 0 → P.degreeOf j = 0)
    (hvan : ∀ s : ℕ, s ≤ P.degreeOf 0 + 1 → MvPolynomial.eval (ptS ℓ s) P = 0) : P = 0 := by
  classical
  obtain ⟨hdeg, heval, hPQ⟩ := obstruction_aux ℓ P hP
  set Q : Polynomial ℂ := ∑ κ ∈ P.support, Polynomial.C (P.coeff κ) * Polynomial.X ^ (κ 0) with hQ
  have hQdeg : Q.natDegree ≤ P.degreeOf 0 := by rw [hQ]; exact hdeg
  have hQeval : ∀ s : ℕ, MvPolynomial.eval (ptS ℓ s) P = Q.eval (s : ℂ) := by rw [hQ]; exact heval
  have hQP : P = Polynomial.aeval (MvPolynomial.X (0 : Fin (r + 1))) Q := by rw [hQ]; exact hPQ
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (f := fun i : Fin (P.degreeOf 0 + 2) => ((i : ℕ) : ℂ)) ?_ ?_ ?_
    · intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    · intro i
      rw [← hQeval (i : ℕ)]
      exact hvan (i : ℕ) (by have := i.isLt; omega)
    · rw [Fintype.card_fin]
      have := hQdeg
      omega
  rw [hQP, hQ0]
  simp

noncomputable def Qpoly {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  ∑ lm : AuxIdx r h D0 Dj,
    MvPolynomial.C (φ (p lm) *
        (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
      * Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
      * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ))

lemma eval_prod_X_succ {r : ℕ} (ℓ : Fin r → ℂ) (s : ℕ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptS ℓ s) (∏ j : Fin r, MvPolynomial.X j.succ ^ (lam j))
      = ∏ j : Fin r, (Complex.exp ((s : ℂ) * ℓ j)) ^ (lam j) := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

lemma eval_aeval_Y0 {r : ℕ} (ℓ : Fin r → ℂ) (s : ℕ) (c : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptS ℓ s) (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) q)
      = Polynomial.aeval ((s : ℂ) + c) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add,
      MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ptS, Fin.cons_zero]

/-- Bridge: the value of the auxiliary polynomial `Qpoly` at the point `ptS (lamP …) s`
is exactly `Qval` (for `s ≥ 0`). -/
theorem Qval_eq_eval_Qpoly {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j)) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℕ) :
    Qval φ b k L ι α' h D0 Dj p t0 t (s : ℤ)
      = MvPolynomial.eval (ptS (fun j => lamP φ α v L j) s)
          (Qpoly φ b k L ι α' h D0 Dj p t0 t) := by
  classical
  have hfac : ∀ (lm : AuxIdx r h D0 Dj) (j : Fin r),
      φ (α' j) ^ ((s : ℤ) * ((lm.2.2 j : ℕ) : ℤ))
        = (Complex.exp ((s : ℂ) * lamP φ α v L j)) ^ (lm.2.2 j : ℕ) := by
    intro lm j
    rw [← hexp j,
      ← Complex.exp_int_mul (lamP φ α v L j) ((s : ℤ) * ((lm.2.2 j : ℕ) : ℤ)),
      ← Complex.exp_nat_mul ((s : ℂ) * lamP φ α v L j) (lm.2.2 j)]
    congr 1
    push_cast
    ring
  rw [Qval, Qpoly, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_aeval_Y0, eval_prod_X_succ]
  simp only [Theta]
  rw [Finset.prod_congr rfl (fun j _ => hfac lm j)]
  push_cast
  ring

/-- Consequence of the bridge: BW (9) (`hp9`) says exactly that the auxiliary polynomial
`Qpoly` — and all of its `t`-twists — vanish at the points `ptS (lamP …) s` of the small range. -/
theorem Qpoly_vanishing_of_hp9 {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j)) (S T : ℕ)
    (hp9 : ∀ (s : ℤ), |s| ≤ (S : ℤ) → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
        t0 + ∑ m, t m ≤ T → Qval φ b k L ι α' h D0 Dj p t0 t s = 0) :
    ∀ s : ℕ, (s : ℝ) ≤ (S : ℝ) → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      t0 + ∑ m, t m ≤ T →
      MvPolynomial.eval (ptS (fun j => lamP φ α v L j) s)
        (Qpoly φ b k L ι α' h D0 Dj p t0 t) = 0 := by
  intro s hs t0 t ht
  rw [← Qval_eq_eval_Qpoly φ α b k v L α' ι h D0 Dj p hexp t0 t s]
  refine hp9 (s : ℤ) ?_ t0 t ht
  rw [abs_of_nonneg (Int.natCast_nonneg s)]
  exact_mod_cast hs

end Work.BW

end

/- SOURCE: Submission.Work.BW.DefsAC -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Definitions for the split of `analytic_core` (BW §14–20). Install as
`Submission/Work/BW/DefsAC.lean`, importing `Submission.Work.BW.analytic_core` (for `Qpoly`),
in `namespace Work.BW`. No `sorry`. Section, equation and page numbers are BW's
(Crelle 442, 1993). Throughout, BW's `·` in `7·2S'`, `9·274` etc. is a decimal point. -/

open Complex

/-! ### Parameters as functions of the data (`d = [K:ℚ]`). -/

/-- `d = [K:ℚ]`. -/
noncomputable abbrev dK (K : Type*) [Field K] [NumberField K] : ℕ := Module.finrank ℚ K

/-- `h = [h'(L) + v log 2]`. -/
noncomputable abbrev acH (K : Type*) [Field K] [NumberField K] {n : ℕ} (b : Fin n → ℤ) (v : ℕ) : ℕ :=
  ph (hL b (dK K)) v

/-- `S = 16 r d h` as a real number. -/
noncomputable abbrev acS (K : Type*) [Field K] [NumberField K] {n : ℕ} (r : ℕ) (b : Fin n → ℤ) (v : ℕ) : ℝ :=
  (pS r (dK K) (acH K b v) : ℝ)

/-- `D = 2 r^r (32d)^{r+1} log(2rd) σ₁⋯σ_r`. -/
noncomputable abbrev acD (K : Type*) [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) : ℝ := pD r (dK K) σ

/-- `T = [11.75 r D]` as a real number. -/
noncomputable abbrev acT (K : Type*) [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) : ℝ :=
  (pT r (dK K) σ : ℝ)

/-- `S^{(J)} = ξ^{-rJ} S` (BW p. 58). -/
noncomputable def SJ (K : Type*) [Field K] [NumberField K] {n : ℕ} (r : ℕ) (b : Fin n → ℤ) (v J : ℕ) : ℝ :=
  pxi r ^ (-((r * J : ℕ) : ℤ)) * acS K r b v

/-- `T^{(J)} = ξ^{rJ} T` (BW p. 58). -/
noncomputable def TJ (K : Type*) [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  pxi r ^ (r * J) * acT K σ

/-- BW's bound for the Kummer (2-adic) contribution after `J` descents (p. 58–59):
`2hJ(D₀+1) log 2 ≤ {0·044 J / log(2rd)} S D`. -/
noncomputable def kumJ (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ) (σ : Fin r → ℝ)
    (J : ℕ) : ℝ :=
  0.044 * J / Real.log (2 * r * dK K) * acS K r b v * acD K σ

/-- `ln(p) = log max_λ |p(λ)|` at the embedding `φ` (BW (13)). -/
noncomputable def lnp {K : Type*} [Field K] {ι' : Type*} [Fintype ι'] (φ : K →+* ℂ)
    (p : ι' → K) : ℝ :=
  Real.log (⨆ i, ‖φ (p i)‖)

/-! ### Points and auxiliary functions (BW §14). -/

/-- The point `(z, e^{zℓ₁}, …, e^{zℓ_r})` for complex `z`. -/
noncomputable def ptC {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) : Fin (r + 1) → ℂ :=
  Fin.cons z (fun i => Complex.exp (z * ℓ i))

/-- `z ↦ P(z, e^{zℓ₁}, …)`. With `ℓ = lamP` this is BW's `g`, with `ℓ = ellM` BW's `f`. -/
noncomputable def fAt {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (ptC ℓ z) P

/-- BW §14: `M_j = L_j − b_k^{-1}(∂L_j/∂z_k) L` on the line `z_i = 2^{-v} z log α_i`, divided by
`z`: `log α'_j − (L_{jk}/b_k) 2^{-v} Λ`. -/
noncomputable def ellM {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (j : Fin r) : ℂ :=
  lamP φ α v L j - ((L j k : ℂ) / (b k : ℂ)) * ((2 : ℂ) ^ v)⁻¹ * lam φ α b

/-! ### The descended polynomials (BW §20). -/

/-- `Q^{(J)}` with accumulated parity residue `μ` (`0 ≤ μ_j < 2^J`): the terms of `Q(t)` with
`λ_j ≡ μ_j (mod 2^J)`, with `Y_j^{λ_j}` replaced by `Y_j^{⌊λ_j/2^J⌋}` and `Y₀` by `2^{-J}Y₀`.
Iterating BW's (28) with `X₀ = ½Y₀^{(1)}`, `X_j = Y_j^{(1)}` gives exactly these polynomials:
choosing `ε` at step `J+1` means `μ ↦ μ + 2^J ε`. `Qdesc 0 0 = Qpoly` (node `Qdesc_zero`). -/
noncomputable def Qdesc {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  ∑ lm : AuxIdx r h D0 Dj,
    if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
      MvPolynomial.C (φ (p lm) *
          (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
        * Polynomial.aeval
            (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
            (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
        * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J)
    else 0

/-- `Q^{(J)}_μ(·; t)` with the parameters of `analytic_core` (`h`, `D₀`, `D_j` from `Defs`). -/
noncomputable abbrev QJ {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (v : ℕ) (σ : Fin r → ℝ)
    (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K) (J : ℕ) (μ : Fin r → ℕ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) : MvPolynomial (Fin (r + 1)) ℂ :=
  Qdesc φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t

/-- BW's `g^{(J)}(z; t) = Q^{(J)}(z, α'^z; t)` (determinations of `α'^z` from `lamP`). -/
noncomputable abbrev acg {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (v : ℕ)
    (σ : Fin r → ℝ) (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K)
    (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (z : ℂ) : ℂ :=
  fAt (fun j => lamP φ α v L j) (QJ φ b k L ι v σ p J μ t0 t) z

/-- BW's `f^{(J)}(z; t) = Q^{(J)}(z, e^{zM₁}, …; t)`. -/
noncomputable abbrev acf {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (v : ℕ)
    (σ : Fin r → ℝ) (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K)
    (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (z : ℂ) : ℂ :=
  fAt (ellM φ α b k v L) (QJ φ b k L ι v σ p J μ t0 t) z

/-- BW §17: `f_m(z) = (1/m!) (d/dz)^m f(z)`. -/
noncomputable def taylorC (f : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv m f z / (m.factorial : ℂ)

/-- Vanishing of a `t`-family `Qf` at the points `(s/q, e^{(s/q)ℓ})`, `s ∈ pts`, for all
`t₀ + ⋯ + t_{r-1} ≤ Tt`. -/
def VanSet {r : ℕ} (ℓ : Fin r → ℂ) (Qf : ℕ → (Fin (r - 1) → ℕ) → MvPolynomial (Fin (r + 1)) ℂ)
    (pts : Set ℤ) (q : ℕ) (Tt : ℝ) : Prop :=
  ∀ s ∈ pts, ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ), ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tt →
    fAt ℓ (Qf t0 t) ((s : ℂ) / (q : ℂ)) = 0

/-- `{s ∈ ℤ : |s| ≤ X}`. -/
def ballZ (X : ℝ) : Set ℤ := {s | ((|s| : ℤ) : ℝ) ≤ X}

/-- `{s ∈ ℤ : s odd, |s| ≤ X}`. -/
def oddBallZ (X : ℝ) : Set ℤ := {s | Odd s ∧ ((|s| : ℤ) : ℝ) ≤ X}

/-! ### Blaschke products (BW §18). -/

/-- `β(z; k) = R(z − k)/(R² − kz)`. -/
noncomputable def bfac (R : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  ((R : ℂ) * (z - k)) / ((R : ℂ) ^ 2 - (k : ℂ) * z)

/-- `B(z; X) = ∏_{|k| ≤ X} β(z; k)`. -/
noncomputable def bprod (R : ℝ) (X : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(X : ℤ)) X, bfac R k z

/-- The lacunary product `B'(z; X) = ∏_{|k| ≤ X, k odd} β(z; k)` (`X` even). -/
noncomputable def bprodOdd (R : ℝ) (X : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ (Finset.Icc (-(X : ℤ)) X).filter Odd, bfac R k z

/-! ### The hypotheses of `analytic_core`, bundled. -/

/-- All hypotheses of `analytic_core` (BW §11–13: standing assumptions, `BH` at `r`, `ι`, and a
nonzero `p` with (9), (12), (10)). -/
structure ACHyp {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (σ : Fin r → ℝ) (ι : Fin (r - 1) → Fin n)
    (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K) : Prop where
  hst : Standing φ α b k c
  hr : 2 ≤ r
  hBH : BH φ α b v c r L α' σ
  hι : IotaOK b k L ι
  hp0 : p ≠ 0
  hp9 : ∀ (s : ℤ), |s| ≤ (pS r (dK K) (acH K b v) : ℤ) → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
    t0 + ∑ m, t m ≤ pT r (dK K) σ →
    Qval φ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p t0 t s = 0
  hp12 : Height.logHeight p ≤ 0.85 * acS K r b v * acD K σ
  h10 : Real.log ‖lam φ α b‖ ≤ -(9 * 2 ^ r * acS K r b v * acD K σ)

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qdesc_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qdesc_zero`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- BW §20, `J = 0`: the descended family at level `0` (residue `0`) is H3's `Qpoly`. Reuses: `Qpoly`. -/
theorem Qdesc_zero {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    Qdesc φ b k L ι h D0 Dj p 0 0 t0 t = Qpoly φ b k L ι α' h D0 Dj p t0 t := by
  classical
  simp only [Qdesc, Qpoly]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  rw [if_pos (by intro j; exact Nat.mod_one _)]
  simp only [pow_zero, inv_one, map_one, one_mul, Nat.div_one]

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qval_eq_fAt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qval_eq_fAt`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-! ### Evaluation lemmas for the complex point `ptC`

These are the `ptC` (arbitrary complex `z`) analogues of the `ptS` (natural `s`) evaluation
lemmas `Work.BW.eval_prod_X_succ` and `Work.BW.eval_aeval_Y0` of `ACBase`; they are what lets
us evaluate `Qpoly` at `ptC (lamP …) (s : ℂ)` for an *integer* `s`. -/

open Complex in
/-- Evaluation of `∏_j X_{j+1}^{λ_j}` at the point `ptC ℓ z`. -/
lemma eval_prod_X_succ_ptC {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ z) (∏ j : Fin r, MvPolynomial.X j.succ ^ (lam j))
      = ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ (lam j) := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

open Complex in
/-- Evaluation of `aeval (X₀ + C c) q` at the point `ptC ℓ z`: the `Y₀`-variable becomes `z`. -/
lemma eval_aeval_Y0_ptC {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (c : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ z) (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) q)
      = Polynomial.aeval (z + c) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add,
      MvPolynomial.algebraMap_apply, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ptC, Fin.cons_zero]

/-- BW (9) for all integers `s` (negative ones included): `Q(s, α'^s; t) = Qpoly(t)` evaluated at `(s, e^{s·lamP})`. Integer-`s` version of H3's `Qval_eq_eval_Qpoly`, which it should reuse for `s ≥ 0`. -/
theorem Qval_eq_fAt {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j)) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (s : ℤ) :
    Qval φ b k L ι α' h D0 Dj p t0 t s
      = fAt (fun j => lamP φ α v L j) (Qpoly φ b k L ι α' h D0 Dj p t0 t) (s : ℂ) := by
  classical
  -- Each summand pairs `φ (α'_j) ^ (s λ_j)` against `exp (s · lamP_j) ^ λ_j`; the two agree
  -- for every `s : ℤ` because `exp (lamP_j) = φ (α'_j)` (`hexp`) and `exp` turns integer
  -- multiples into `zpow` (`Complex.exp_int_mul`). This is what makes the argument work for
  -- negative `s` as well; for `s ≥ 0` it specialises to `Qval_eq_eval_Qpoly`.
  have hfac : ∀ (lm : AuxIdx r h D0 Dj) (j : Fin r),
      φ (α' j) ^ (s * ((lm.2.2 j : ℕ) : ℤ))
        = (Complex.exp ((s : ℂ) * lamP φ α v L j)) ^ (lm.2.2 j : ℕ) := by
    intro lm j
    rw [← hexp j, ← Complex.exp_int_mul (lamP φ α v L j) (s * ((lm.2.2 j : ℕ) : ℤ)),
      ← Complex.exp_nat_mul ((s : ℂ) * lamP φ α v L j) (lm.2.2 j : ℕ)]
    congr 1
    push_cast
    ring
  rw [Qval, Qpoly, fAt, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_aeval_Y0_ptC, eval_prod_X_succ_ptC]
  simp only [Theta]
  rw [Finset.prod_congr rfl (fun j _ => hfac lm j)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qpoly_ne_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

/-!
# `Work.BW.Qpoly_ne_zero`

BW §12 last paragraph / §13: `P = Q(·;0) ≠ 0` when `p ≠ 0`, by the linear independence of
`(Δ(z+j;k))^l`, `0 ≤ j ≤ k−1`, `l ≥ 1` (Baker, *Transcendental Number Theory*, Ch. 3, L2)
together with independence of the monomials `Y^λ`.

The file is organised as

* `coeff_prod_X_add_C` — the multinomial expansion of a product of linear factors;
* `vandermonde_general` — the generalized Vandermonde fact;
* `prod_shift_pow_indep` — Baker's independence in shifted-product form;
* `aeval_deltaPoly`, `deltaPoly_aeval_indep` — transport to `deltaPoly`/`aeval` form;
* `Qpoly_ne_zero` — the extraction of the `Y^λ`-coefficients.
-/

namespace Work.BW

open Polynomial

/-! ## Coefficient of a product of linear factors -/

/-- Multinomial expansion: the coefficient of `X ^ (#s - m)` in `∏_{i ∈ s} (X + C (b i))` is the
elementary symmetric function `∑_{t ⊆ s, #t = m} ∏_{i ∈ t} b i`. -/
theorem coeff_prod_X_add_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) {m : ℕ}
    (hm : m ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (b i))).coeff (s.card - m)
      = ∑ t ∈ s.powersetCard m, ∏ i ∈ t, b i := by
  classical
  have hsplit : (∏ i ∈ s, (Polynomial.X + Polynomial.C (b i)))
      = ∑ t ∈ s.powerset, Polynomial.C (∏ i ∈ t, b i) * Polynomial.X ^ (s.card - t.card) := by
    have h1 : (∏ i ∈ s, (Polynomial.X + Polynomial.C (b i)))
        = ∏ i ∈ s, (Polynomial.C (b i) + Polynomial.X) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [← map_prod, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]
  rw [hsplit, Polynomial.finsetSum_coeff]
  have key : ∀ t ∈ s.powerset,
      (Polynomial.C (∏ i ∈ t, b i) * Polynomial.X ^ (s.card - t.card)).coeff (s.card - m)
        = if t.card = m then ∏ i ∈ t, b i else 0 := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have htc : t.card ≤ s.card := Finset.card_le_card hts
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : t.card = m
    · subst h; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl key]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]

/-! ## Generalized Vandermonde -/

/-- Generalized Vandermonde: if `P m` has degree `≤ m` and nonzero `m`-th coefficient, then the
moments `∑_j c j * (P m).eval j` determine `c`; the nodes are `0, 1, …, h-1`. -/
theorem vandermonde_general {h : ℕ} (P : Fin h → Polynomial ℂ)
    (hdeg : ∀ m, (P m).natDegree ≤ m) (hlc : ∀ m, (P m).coeff m ≠ 0)
    (c : Fin h → ℂ) (hvan : ∀ m : Fin h, ∑ j : Fin h, c j * (P m).eval (j : ℂ) = 0) :
    c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0; funext j; exact Fin.elim0 j
  have hinj : Set.InjOn (fun j : Fin h => (j : ℂ)) (Finset.univ : Finset (Fin h)) :=
    fun a _ b _ hab => Fin.ext (Nat.cast_injective hab)
  set Φ : Polynomial ℂ → ℂ := fun Q => ∑ j : Fin h, c j * Q.eval (j : ℂ) with hΦ
  have hΦ_add : ∀ Q Q' : Polynomial ℂ, Φ (Q + Q') = Φ Q + Φ Q' := by
    intro Q Q'
    simp only [hΦ, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
  have hΦ_C : ∀ (a : ℂ) (Q : Polynomial ℂ), Φ (Polynomial.C a * Q) = a * Φ Q := by
    intro a Q
    simp only [hΦ, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hvan' : ∀ m : Fin h, Φ (P m) = 0 := fun m => by rw [hΦ]; exact hvan m
  have decomp : ∀ (m : ℕ) (Q : Polynomial ℂ), Q.natDegree ≤ m →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m - 1 ∧
        Q = Polynomial.C (Q.coeff m) * Polynomial.X ^ m + R := by
    intro m Q hQ
    refine ⟨Q - Polynomial.C (Q.coeff m) * Polynomial.X ^ m, ?_, by ring⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    rcases eq_or_lt_of_le (by omega : m ≤ n) with hnm | hlt
    · subst hnm; rw [if_pos rfl]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n),
        if_neg (by omega : n ≠ m), sub_zero]
  have gen : ∀ m, m < h → ∀ Q : Polynomial ℂ, Q.natDegree ≤ m → Φ Q = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm Q hQ
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        have hP0 : P ⟨0, hm⟩ = Polynomial.C ((P ⟨0, hm⟩).coeff 0) :=
          Polynomial.eq_C_of_natDegree_le_zero (by simpa using hdeg ⟨0, hm⟩)
        have h1 : Φ (1 : Polynomial ℂ) = 0 := by
          have h := hvan' ⟨0, hm⟩
          rw [hP0] at h
          have h2 : Φ (Polynomial.C ((P ⟨0, hm⟩).coeff 0))
              = (P ⟨0, hm⟩).coeff 0 * Φ (1 : Polynomial ℂ) := by
            simpa using hΦ_C ((P ⟨0, hm⟩).coeff 0) (1 : Polynomial ℂ)
          rw [h2] at h
          exact (mul_eq_zero.mp h).resolve_left (hlc ⟨0, hm⟩)
        rw [Polynomial.eq_C_of_natDegree_le_zero hQ]
        have h3 : Φ (Polynomial.C (Q.coeff 0)) = (Q.coeff 0) * Φ (1 : Polynomial ℂ) := by
          simpa using hΦ_C (Q.coeff 0) (1 : Polynomial ℂ)
        rw [h3, h1, mul_zero]
      · obtain ⟨R, hRdeg, hR⟩ := decomp m Q hQ
        have hR0 : Φ R = 0 := ih (m - 1) (by omega) (by omega) R hRdeg
        obtain ⟨R', hR'deg, hR'⟩ := decomp m (P ⟨m, hm⟩) (hdeg ⟨m, hm⟩)
        have hR'0 : Φ R' = 0 := ih (m - 1) (by omega) (by omega) R' hR'deg
        have hXm : Φ (Polynomial.X ^ m) = 0 := by
          have h := hvan' ⟨m, hm⟩
          rw [hR'] at h
          have h2 : Φ (Polynomial.C ((P ⟨m, hm⟩).coeff m) * Polynomial.X ^ m + R')
              = (P ⟨m, hm⟩).coeff m * Φ (Polynomial.X ^ m) + Φ R' := by
            rw [hΦ_add, hΦ_C]
          rw [h2, hR'0, add_zero] at h
          exact (mul_eq_zero.mp h).resolve_left (hlc ⟨m, hm⟩)
        rw [hR, hΦ_add, hΦ_C, hXm, hR0, mul_zero, zero_add]
  funext j₀
  set L := Lagrange.basis (Finset.univ : Finset (Fin h)) (fun j : Fin h => (j : ℂ)) j₀ with hL
  have hLdeg : L.natDegree = h - 1 := by
    rw [hL, Lagrange.natDegree_basis hinj (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hkey : Φ L = c j₀ := by
    rw [hΦ]
    change (∑ j : Fin h, c j * L.eval (j : ℂ)) = c j₀
    rw [Finset.sum_eq_single j₀]
    · rw [hL, Lagrange.eval_basis_self hinj (Finset.mem_univ j₀), mul_one]
    · intro j _ hj
      rw [hL, Lagrange.eval_basis_of_ne (s := Finset.univ) (v := fun i : Fin h => (i : ℂ))
        hj.symm (Finset.mem_univ j), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  have hgen := gen (h - 1) (by omega) L (by rw [hLdeg])
  rw [hkey] at hgen
  exact hgen

/-! ## Baker's independence lemma, product form -/

/-- **Baker's linear independence** (Baker, *Transcendental Number Theory*, Ch. 3, L2), in the
shifted-product form of BW §12: the polynomials `(∏_{i < h} (X + (j + i + 1)))^(l+1)`,
`j < h`, `l ≤ D`, are `ℂ`-linearly independent. -/
lemma rat_smul_C (q : ℚ) (P : Polynomial ℂ) : q • P = Polynomial.C ((q : ℂ)) * P := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  congr 2

lemma aeval_X_add_C (c : ℂ) (q : ℚ) :
    Polynomial.aeval (Polynomial.X + Polynomial.C c) (Polynomial.X + Polynomial.C q)
      = Polynomial.X + Polynomial.C (c + (q : ℂ)) := by
  have hq : (algebraMap ℚ ℂ) q = (q : ℂ) := by exact_mod_cast rfl
  rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_apply, hq,
    Polynomial.C_add]
  ring

/-- **Baker's linear independence** (Baker, *Transcendental Number Theory*, Ch. 3, L2), in the
shifted-product form of BW §12: the polynomials `(∏_{i < h} (X + (j + i + 1)))^(l+1)`,
`j < h`, `l ≤ D`, are `ℂ`-linearly independent. -/
theorem prod_shift_pow_indep {h D : ℕ} (c : Fin h → Fin (D + 1) → ℂ)
    (hc : (∑ j : Fin h, ∑ l : Fin (D + 1), c j l •
        (∏ i ∈ Finset.range h,
          (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ))) ^ ((l : ℕ) + 1)) = 0) :
    c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0; funext j; exact Fin.elim0 j
  set G : Fin h → Polynomial ℂ := fun j =>
    ∏ i ∈ Finset.range h, (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ)) with hG
  set H : Fin (D + 1) → Polynomial ℂ := fun l =>
    ∑ j : Fin h, Polynomial.C (c j l) * (G j) ^ ((l : ℕ) + 1) with hH
  have hGdeg : ∀ j : Fin h, (G j).natDegree ≤ h := by
    intro j
    have hGj : (G j).natDegree ≤ ∑ i ∈ Finset.range h, (1 : ℕ) := by
      rw [hG]
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      exact Finset.sum_le_sum fun i _ => le_of_eq (Polynomial.natDegree_X_add_C _)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hGj
    exact hGj
  have hdeg : ∀ l : Fin (D + 1), (H l).natDegree ≤ h * ((l : ℕ) + 1) := by
    intro l
    rw [hH]
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ)
      (fun j => Polynomial.C (c j l) * (G j) ^ ((l : ℕ) + 1)) ?_
    intro j _
    calc (Polynomial.C (c j l) * (G j) ^ ((l : ℕ) + 1)).natDegree
        ≤ ((G j) ^ ((l : ℕ) + 1)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ ((l : ℕ) + 1) * (G j).natDegree := Polynomial.natDegree_pow_le
      _ ≤ ((l : ℕ) + 1) * h := Nat.mul_le_mul_left _ (hGdeg j)
      _ = h * ((l : ℕ) + 1) := Nat.mul_comm _ _
  have hsum : ∑ l : Fin (D + 1), H l = 0 := by
    rw [hH]
    have hc' := hc
    simp only [Polynomial.smul_eq_C_mul] at hc'
    rw [Finset.sum_comm]
    simp only [hG]
    exact hc'
  have key : ∀ l : Fin (D + 1), (∀ l' : Fin (D + 1), l < l' → H l' = 0) →
      (∀ j : Fin h, c j l = 0) := by
    intro l hgt
    set s : Finset (ℕ × ℕ) := Finset.range h ×ˢ Finset.range ((l : ℕ) + 1) with hs
    set Pm : Fin h → Polynomial ℂ := fun m => ∑ t ∈ s.powersetCard m.val,
      ∏ p ∈ t, (Polynomial.X + Polynomial.C (((p.1 : ℕ) + 1 : ℕ) : ℂ)) with hPm
    have hs_card : s.card = h * ((l : ℕ) + 1) := by
      rw [hs, Finset.card_product, Finset.card_range, Finset.card_range]
    have hGpow : ∀ (j : Fin h) (m : Fin h),
        ((G j) ^ ((l : ℕ) + 1)).coeff (h * ((l : ℕ) + 1) - m.val) = (Pm m).eval (j : ℂ) := by
      intro j m
      have hp : (∏ p ∈ s, (Polynomial.X + Polynomial.C (((j : ℕ) + p.1 + 1 : ℕ) : ℂ)))
          = (G j) ^ ((l : ℕ) + 1) := by
        rw [hG]
        change (∏ p ∈ s, (Polynomial.X + Polynomial.C (((j : ℕ) + p.1 + 1 : ℕ) : ℂ)))
          = (∏ i ∈ Finset.range h,
              (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ))) ^ ((l : ℕ) + 1)
        rw [hs, Finset.prod_product, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [show (∏ y ∈ Finset.range ((l : ℕ) + 1),
              (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ)))
            = (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ)) ^ ((l : ℕ) + 1)
            from by rw [Finset.prod_const, Finset.card_range]]
      have hmle : m.val ≤ s.card := by
        rw [hs_card]
        have h1 : m.val < h := m.isLt
        have h2 : 0 < h := hpos
        nlinarith
      rw [← hp, ← hs_card,
        coeff_prod_X_add_C s (fun p => (((j : ℕ) + p.1 + 1 : ℕ) : ℂ)) hmle,
        hPm, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      ring
    have natDegree_Pm_le : ∀ m : Fin h, (Pm m).natDegree ≤ m.val := by
      intro m
      rw [hPm]
      refine Polynomial.natDegree_sum_le_of_forall_le (s.powersetCard m.val)
        (fun t => ∏ p ∈ t, (Polynomial.X + Polynomial.C (((p.1 : ℕ) + 1 : ℕ) : ℂ))) ?_
      intro t ht
      have htc : t.card = m.val := (Finset.mem_powersetCard.mp ht).2
      calc (∏ p ∈ t, (Polynomial.X + Polynomial.C (((p.1 : ℕ) + 1 : ℕ) : ℂ))).natDegree
          ≤ ∑ p ∈ t, (Polynomial.X + Polynomial.C (((p.1 : ℕ) + 1 : ℕ) : ℂ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = ∑ p ∈ t, (1 : ℕ) := Finset.sum_congr rfl fun p _ => Polynomial.natDegree_X_add_C _
        _ = t.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
        _ = m.val := htc
    have coeff_Pm_ne_zero : ∀ m : Fin h, (Pm m).coeff m.val ≠ 0 := by
      intro m
      rw [hPm, Polynomial.finsetSum_coeff]
      have htc : ∀ t ∈ s.powersetCard m.val,
          (∏ p ∈ t, (Polynomial.X + Polynomial.C (((p.1 : ℕ) + 1 : ℕ) : ℂ))).coeff m.val
            = 1 := by
        intro t ht
        have h2 : t.card = m.val := (Finset.mem_powersetCard.mp ht).2
        have h := coeff_prod_X_add_C t (fun p => (((p.1 : ℕ) + 1 : ℕ) : ℂ)) (Nat.zero_le t.card)
        rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, Nat.sub_zero] at h
        rw [← h2]; exact h
      rw [Finset.sum_congr rfl htc, Finset.sum_const, Finset.card_powersetCard, hs_card,
        nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
      refine Nat.ne_of_gt (Nat.choose_pos ?_)
      nlinarith [m.isLt, hpos]
    have hmain : ∀ m : Fin h, ∑ j : Fin h, c j l * (Pm m).eval (j : ℂ) = 0 := by
      intro m
      have h1 : (∑ l' : Fin (D + 1), (H l').coeff (h * ((l : ℕ) + 1) - m.val))
          = (H l).coeff (h * ((l : ℕ) + 1) - m.val) := by
        refine Finset.sum_eq_single l ?_ ?_
        · intro l' _ hl'
          rcases lt_or_gt_of_ne hl' with hlt' | hgt'
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
            refine lt_of_le_of_lt (hdeg l') ?_
            have hle : (l' : ℕ) + 1 ≤ (l : ℕ) := by
              have h : (l' : ℕ) < (l : ℕ) := hlt'
              omega
            have hA : h * ((l' : ℕ) + 1) ≤ h * (l : ℕ) := Nat.mul_le_mul_left h hle
            have hC : h * ((l : ℕ) + 1) = h * (l : ℕ) + h := by ring
            have hB : m.val < h := m.isLt
            have hm : m.val ≤ h * ((l : ℕ) + 1) := by omega
            omega
          · rw [hgt l' hgt', Polynomial.coeff_zero]
        · intro hmem; exact absurd (Finset.mem_univ l) hmem
      have h2 : (H l).coeff (h * ((l : ℕ) + 1) - m.val) = 0 := by
        have hc0 : (∑ l' : Fin (D + 1), (H l').coeff (h * ((l : ℕ) + 1) - m.val)) = 0 := by
          have h := congrArg (fun Q : Polynomial ℂ => Q.coeff (h * ((l : ℕ) + 1) - m.val)) hsum
          rwa [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h
        rw [← h1]; exact hc0
      rw [← h2, hH, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_C_mul, hGpow j m]
    have hv := vandermonde_general Pm natDegree_Pm_le coeff_Pm_ne_zero (fun j => c j l) hmain
    intro j
    simpa using congrFun hv j
  have keyl : ∀ k : ℕ, ∀ l : Fin (D + 1), D - k ≤ l.val → (∀ j : Fin h, c j l = 0) := by
    intro k
    induction k with
    | zero =>
      intro l hl j
      have hl' : l = Fin.last D := by
        refine Fin.ext ?_
        rw [Fin.val_last]
        have := l.isLt
        omega
      subst hl'
      refine key (Fin.last D) (fun l'' hlt => ?_) j
      exfalso
      rw [Fin.lt_def, Fin.val_last] at hlt
      omega
    | succ k ih =>
      intro l hl j
      by_cases hcase : D - k ≤ l.val
      · exact ih l hcase j
      · refine key l (fun l'' hlt => ?_) j
        rw [hH]
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [ih l'' ?_ j', Polynomial.C_0, zero_mul]
        rw [Fin.lt_def] at hlt
        omega
  funext j l
  exact keyl (D - l.val) l (by omega) j

/-! ## Transport to the `deltaPoly`/`aeval` form -/

lemma aeval_deltaPoly (h j : ℕ) :
    Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ)) (deltaPoly h)
      = Polynomial.C (((h.factorial : ℂ))⁻¹) *
          ∏ i ∈ Finset.range h, (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ)) := by
  rw [deltaPoly, map_smul, map_prod, rat_smul_C]
  congr 1
  · congr 1
    push_cast
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [aeval_X_add_C]
    congr 1
    push_cast
    ring_nf

lemma aeval_deltaPoly_pow (h l j : ℕ) :
    Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ)) (deltaPoly h ^ (l + 1))
      = (((h.factorial : ℂ))⁻¹ ^ (l + 1)) •
          (∏ i ∈ Finset.range h,
            (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ))) ^ (l + 1) := by
  rw [map_pow, aeval_deltaPoly, mul_pow, ← map_pow, ← Polynomial.smul_eq_C_mul]

/-- Baker's independence in the form needed for `Qpoly`: the polynomials
`aeval (X + j) (deltaPoly h ^ (l+1))` are `ℂ`-linearly independent. -/
theorem deltaPoly_aeval_indep {h D : ℕ} (c : Fin h → Fin (D + 1) → ℂ)
    (hc : (∑ j : Fin h, ∑ l : Fin (D + 1), c j l •
        Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
          (deltaPoly h ^ ((l : ℕ) + 1))) = 0) :
    c = 0 := by
  have hc' : (∑ j : Fin h, ∑ l : Fin (D + 1),
      (c j l * ((h.factorial : ℂ))⁻¹ ^ ((l : ℕ) + 1)) •
        (∏ i ∈ Finset.range h,
          (Polynomial.X + Polynomial.C (((j : ℕ) + i + 1 : ℕ) : ℂ))) ^ ((l : ℕ) + 1)) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_deltaPoly_pow, smul_smul]
  have h2 := prod_shift_pow_indep (fun j l => c j l * ((h.factorial : ℂ))⁻¹ ^ ((l : ℕ) + 1)) hc'
  funext j l
  have h3 := congrFun (congrFun h2 j) l
  simp only [Pi.zero_apply] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd h4 (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))))

/-! ## Extraction of the `Y^λ`-coefficients -/

/-- `Δ z 0 = 1`. -/
lemma Delta_zero (z : ℂ) : Delta z 0 = 1 := by
  simp [Delta, deltaPoly]

/-- The evaluation homomorphism `Y₀ ↦ X`, `Y_{i+1} ↦ C (t i)`. -/
noncomputable def evHom {r : ℕ} (t : Fin r → ℂ) :
    MvPolynomial (Fin (r + 1)) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cons Polynomial.X (fun i => Polynomial.C (t i)))

lemma evHom_C {r : ℕ} (t : Fin r → ℂ) (c : ℂ) :
    evHom t (MvPolynomial.C c) = Polynomial.C c := by
  simp [evHom]

lemma evHom_X_zero {r : ℕ} (t : Fin r → ℂ) : evHom t (MvPolynomial.X 0) = Polynomial.X := by
  simp [evHom]

lemma evHom_X_succ {r : ℕ} (t : Fin r → ℂ) (i : Fin r) :
    evHom t (MvPolynomial.X i.succ) = Polynomial.C (t i) := by
  simp [evHom]

lemma evHom_aeval {r : ℕ} (t : Fin r → ℂ) (f : MvPolynomial (Fin (r + 1)) ℂ)
    (q : Polynomial ℚ) : evHom t (Polynomial.aeval f q) = Polynomial.aeval (evHom t f) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, evHom_C,
      MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply]

/-- The evaluation of a single term of `Qpoly` at `t`. -/
lemma evHom_term {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (t : Fin r → ℂ) (j : Fin h) (l : Fin (D0 + 1)) (lam : ∀ i : Fin r, Fin (Dj i + 1)) :
    evHom t (MvPolynomial.C (φ (p (j, l, lam))) *
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((j : ℕ) : ℂ))
        (deltaPoly h ^ ((l : ℕ) + 1)) *
      (∏ i : Fin r, MvPolynomial.X i.succ ^ ((lam i : ℕ))))
    = (φ (p (j, l, lam)) * ∏ i : Fin r, t i ^ ((lam i : ℕ))) •
        Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
          (deltaPoly h ^ ((l : ℕ) + 1)) := by
  have hA : evHom t (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((j : ℕ) : ℂ))
        (deltaPoly h ^ ((l : ℕ) + 1)))
      = Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
          (deltaPoly h ^ ((l : ℕ) + 1)) := by
    rw [evHom_aeval, map_add, evHom_X_zero, evHom_C]
  have hY : evHom t (∏ i : Fin r, MvPolynomial.X i.succ ^ ((lam i : ℕ)))
      = Polynomial.C (∏ i : Fin r, t i ^ ((lam i : ℕ))) := by
    rw [map_prod, map_prod (Polynomial.C)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, evHom_X_succ, ← Polynomial.C_pow]
  rw [map_mul, map_mul, evHom_C, hA, hY]
  rw [show (Polynomial.C (φ (p (j, l, lam))) *
        Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
          (deltaPoly h ^ ((l : ℕ) + 1))) *
        Polynomial.C (∏ i : Fin r, t i ^ ((lam i : ℕ)))
      = (Polynomial.C (φ (p (j, l, lam))) *
          Polynomial.C (∏ i : Fin r, t i ^ ((lam i : ℕ)))) *
          Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
            (deltaPoly h ^ ((l : ℕ) + 1)) from by ring,
    ← map_mul, Polynomial.C_mul']

/-- The monomial index of `∏ i, X i ^ (lam i)`. -/
noncomputable def liftm {r : ℕ} (lam : Fin r → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm lam

lemma liftm_apply {r : ℕ} (lam : Fin r → ℕ) (i : Fin r) : liftm lam i = lam i := by
  rw [liftm, Finsupp.coe_equivFunOnFinite_symm]

lemma liftm_injective {r : ℕ} : Function.Injective (liftm (r := r)) := by
  intro a b hab
  funext i
  rw [← liftm_apply a i, ← liftm_apply b i, hab]

lemma C_mul_prod_X_eq_monomial {r : ℕ} (a : ℂ) (lam : Fin r → ℕ) :
    (MvPolynomial.C a * ∏ i : Fin r, MvPolynomial.X i ^ (lam i))
      = MvPolynomial.monomial (liftm lam) a := by
  have hs : (Finsupp.indicator Finset.univ (fun i (_ : i ∈ Finset.univ) => lam i)) = liftm lam := by
    ext i
    rw [Finsupp.indicator_apply, liftm_apply]
    simp
  rw [MvPolynomial.prod_X_pow, hs, MvPolynomial.C_mul_monomial, mul_one]

lemma coeff_C_mul_prod_X {r : ℕ} (a : ℂ) (lam lam' : Fin r → ℕ) :
    (MvPolynomial.C a * ∏ i : Fin r, MvPolynomial.X i ^ (lam i)).coeff (liftm lam') =
      if lam = lam' then a else 0 := by
  rw [C_mul_prod_X_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : lam = lam'
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun hc => h (liftm_injective hc))]

/-- BW §12 last paragraph / §13: `P = Q(·;0) ≠ 0` when `p ≠ 0`, by the linear independence of `(Δ(z+j;k))^l`, `0 ≤ j ≤ k−1`, `l ≥ 1` (Baker, *Transcendental Number Theory*, Ch. 3, L2) together with independence of the monomials `Y^λ`. -/
theorem Qpoly_ne_zero {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (hp : p ≠ 0) :
    Qpoly φ b k L ι α' h D0 Dj p 0 0 ≠ 0 := by
  intro hQ
  rw [show Qpoly φ b k L ι α' h D0 Dj p 0 0 =
      (∑ lm : AuxIdx r h D0 Dj,
        MvPolynomial.C (φ (p lm)) *
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
            (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)) *
          (∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ)))) from by
    simp only [Qpoly, Polynomial.hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one,
      Pi.zero_apply, Finset.prod_const_one, Delta_zero]] at hQ
  have hiter : (∑ j : Fin h, ∑ l : Fin (D0 + 1), ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
      MvPolynomial.C (φ (p (j, l, lam))) *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((j : ℕ) : ℂ))
          (deltaPoly h ^ ((l : ℕ) + 1)) *
        (∏ i : Fin r, MvPolynomial.X i.succ ^ ((lam i : ℕ)))) = 0 := by
    rw [← hQ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
  have hkey : ∀ t : Fin r → ℂ,
      (∑ j : Fin h, ∑ l : Fin (D0 + 1),
        (∑ lam : (∀ i : Fin r, Fin (Dj i + 1)), φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) •
          Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
            (deltaPoly h ^ ((l : ℕ) + 1))) = 0 := by
    intro t
    have h0 : evHom t (∑ j : Fin h, ∑ l : Fin (D0 + 1), ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
        MvPolynomial.C (φ (p (j, l, lam))) *
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((j : ℕ) : ℂ))
            (deltaPoly h ^ ((l : ℕ) + 1)) *
          (∏ i : Fin r, MvPolynomial.X i.succ ^ ((lam i : ℕ)))) = 0 := by
      rw [hiter, map_zero]
    have h1 : evHom t (∑ j : Fin h, ∑ l : Fin (D0 + 1), ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
        MvPolynomial.C (φ (p (j, l, lam))) *
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C ((j : ℕ) : ℂ))
            (deltaPoly h ^ ((l : ℕ) + 1)) *
          (∏ i : Fin r, MvPolynomial.X i.succ ^ ((lam i : ℕ))))
        = ∑ j : Fin h, ∑ l : Fin (D0 + 1), ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
            (φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) •
              Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
                (deltaPoly h ^ ((l : ℕ) + 1)) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun lam _ => ?_
      exact evHom_term φ b k L h D0 Dj p t j l lam
    rw [show (∑ j : Fin h, ∑ l : Fin (D0 + 1),
          (∑ lam : (∀ i : Fin r, Fin (Dj i + 1)), φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) •
            Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
              (deltaPoly h ^ ((l : ℕ) + 1)))
        = (∑ j : Fin h, ∑ l : Fin (D0 + 1), ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
            (φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) •
              Polynomial.aeval (Polynomial.X + Polynomial.C ((j : ℕ) : ℂ))
                (deltaPoly h ^ ((l : ℕ) + 1))) from by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_smul]]
    rw [← h1]
    exact h0
  have hg : ∀ (j : Fin h) (l : Fin (D0 + 1)),
      (∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
        MvPolynomial.C (φ (p (j, l, lam))) *
          (∏ i : Fin r, MvPolynomial.X i ^ ((lam i : ℕ)))) = 0 := by
    intro j l
    refine MvPolynomial.funext fun t => ?_
    have hc := deltaPoly_aeval_indep
      (fun j l => ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
        φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) (hkey t)
    have hjl : (∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
        φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ))) = 0 := by
      simpa using congrFun (congrFun hc j) l
    rw [show MvPolynomial.eval t (∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
          MvPolynomial.C (φ (p (j, l, lam))) *
            (∏ i : Fin r, MvPolynomial.X i ^ ((lam i : ℕ))))
        = ∑ lam : (∀ i : Fin r, Fin (Dj i + 1)),
            φ (p (j, l, lam)) * ∏ i, t i ^ ((lam i : ℕ)) from by
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_prod, MvPolynomial.eval_pow, MvPolynomial.eval_X]]
    exact hjl
  have hcoeff : ∀ (j : Fin h) (l : Fin (D0 + 1)) (lam : ∀ i : Fin r, Fin (Dj i + 1)),
      φ (p (j, l, lam)) = 0 := by
    intro j l lam
    have hterm : (MvPolynomial.C (φ (p (j, l, lam))) *
        (∏ i : Fin r, MvPolynomial.X i ^ ((lam i : ℕ)))).coeff
          (liftm (fun i => (lam i : ℕ))) = φ (p (j, l, lam)) := by
      rw [coeff_C_mul_prod_X, if_pos rfl]
    have hother : ∀ lam' ∈ (Finset.univ : Finset (∀ i : Fin r, Fin (Dj i + 1))),
        lam' ≠ lam → (MvPolynomial.C (φ (p (j, l, lam'))) *
          (∏ i : Fin r, MvPolynomial.X i ^ ((lam' i : ℕ)))).coeff
            (liftm (fun i => (lam i : ℕ))) = 0 := by
      intro lam' _ hne
      rw [coeff_C_mul_prod_X, if_neg]
      exact fun hc => hne (funext fun i => Fin.ext (congrFun hc i))
    have h := congrArg (fun P : MvPolynomial (Fin r) ℂ =>
      P.coeff (liftm (fun i => (lam i : ℕ)))) (hg j l)
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
      Finset.sum_eq_single lam hother (fun hmem => absurd (Finset.mem_univ lam) hmem)] at h
    rwa [hterm] at h
  refine absurd ?_ hp
  funext lm
  obtain ⟨j, l, lam⟩ := lm
  exact RingHom.injective φ (by rw [Pi.zero_apply, map_zero]; exact hcoeff j l lam)

end Work.BW

end

/- SOURCE: Submission.Work.BW.residue_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the disc residue formula (`Work.BW.residue_disc`)

Let `S : Finset ℂ` be a finite set of "poles", `n : ℂ → ℕ` their multiplicities and `Y : ℂ → ℂ`.

* `rD S n z = ∏ p ∈ S, (z - p) ^ (n p)` — the global polynomial whose zero set is (contained in) `S`.
* `rDp S n p z = ∏ p' ∈ S.erase p, (z - p') ^ (n p')` — the same product with the factor of `p`
  removed.
* `rF Y S n z = Y z / rD S n z` — the meromorphic function whose poles are the points of `S`.
* `rU Y S n p w = Y (p + w) / rDp S n p (p + w)` — the local analytic function at `p`.
* `rC Y S n p i = iteratedDeriv i (rU Y S n p) 0 / i!` — the Taylor coefficients of `rU` at `0`.
* `rPrin a p N z = ∑_{i < N} a i * (z - p) ^ (i - N)` — the principal part at `p` cut at order `N`.
* `rRes a N = a (N-1)` if `0 < N` and `0` otherwise — the residue coefficient.
-/

namespace Work.BW

open Complex

/-- Global product `∏ p ∈ S, (z - p) ^ (n p)`. -/
noncomputable def rD (S : Finset ℂ) (n : ℂ → ℕ) : ℂ → ℂ :=
  fun z => ∏ p ∈ S, (z - p) ^ (n p)

/-- Product over all poles except `p`. -/
noncomputable def rDp (S : Finset ℂ) (n : ℂ → ℕ) (p : ℂ) : ℂ → ℂ :=
  fun z => ∏ p' ∈ S.erase p, (z - p') ^ (n p')

/-- The meromorphic function `Y / ∏ p ∈ S, (z-p)^(n p)`. -/
noncomputable def rF (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) : ℂ → ℂ :=
  fun z => Y z / rD S n z

/-- The function `Y / ∏_{p' ≠ p} (z - p') ^ (n p')`; analytic near `p`. -/
noncomputable def rU (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (p : ℂ) : ℂ → ℂ :=
  fun w => Y (p + w) / rDp S n p (p + w)

/-- Taylor coefficients of `rU Y S n p` at `0`. -/
noncomputable def rC (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (p : ℂ) (i : ℕ) : ℂ :=
  iteratedDeriv i (rU Y S n p) 0 / ((i.factorial : ℕ) : ℂ)

/-- Principal part of the pole at `p` of order `N`, with coefficients `a`. -/
noncomputable def rPrin (a : ℕ → ℂ) (p : ℂ) (N : ℕ) : ℂ → ℂ :=
  fun z => ∑ i ∈ Finset.range N, a i * (z - p) ^ ((i : ℤ) - (N : ℤ))

/-- The residue coefficient: `a (N-1)` for `0 < N`, and `0` otherwise. -/
noncomputable def rRes (a : ℕ → ℂ) (N : ℕ) : ℂ := if 0 < N then a (N - 1) else 0

end Work.BW

namespace Work.BW

open Complex

/-- `rF` with all principal parts subtracted. Analytic on the disc away from `S`. -/
noncomputable def rG (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) : ℂ → ℂ :=
  fun z => rF Y S n z - ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z

/-- The "regular part" at `p`: the local analytic remainder `H p (z - p)` minus the principal
parts of the other poles (which are analytic near `p`). -/
noncomputable def rNice (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (H : ℂ → ℂ → ℂ) (p : ℂ) : ℂ → ℂ :=
  fun z => H p (z - p) - ∑ p' ∈ S.erase p, rPrin (rC Y S n p') p' (n p') z

/-- The function obtained from `rF` by subtracting all principal parts and then correcting the
values at the poles so that it becomes analytic on the disc. -/
noncomputable def rPhi (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (H : ℂ → ℂ → ℂ) : ℂ → ℂ :=
  fun z => rG Y S n z + ∑ p ∈ S, (if z = p then rNice Y S n H p z - rG Y S n p else 0)

/-- The local expansion hypothesis at a point `p`, for a family `H` of local remainders. -/
def rIsExpansion (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (H : ℂ → ℂ → ℂ) (p : ℂ) : Prop :=
  AnalyticAt ℂ (H p) 0 ∧
    (∀ w, rU Y S n p w = (∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ i) + w ^ (n p) * H p w) ∧
    (∀ w ≠ 0, rF Y S n (p + w) = rPrin (rC Y S n p) p (n p) (p + w) + H p w)

end Work.BW

end

/- SOURCE: Submission.Work.BW.residue_disc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The residue formula on a disc

We prove `Work.BW.residue_disc` together with the auxiliary lemmas it needs.
-/

namespace Work.BW

open Complex Metric

open scoped Topology

/-- Membership transfer along an equality. -/
lemma mem_of_eq_mem {S : Finset ℂ} {z p : ℂ} (h : z = p) (hp : p ∈ S) : z ∈ (S : Set ℂ) := by
  rw [h]; exact hp

/-- `rD S n` does not vanish off `S`. -/
lemma rD_ne_zero {S : Finset ℂ} {n : ℂ → ℕ} {z : ℂ} (hz : ∀ p ∈ S, z ≠ p) : rD S n z ≠ 0 := by
  rw [rD, Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (sub_ne_zero.mpr (hz p hp))

/-- `rD S n` is entire. -/
lemma differentiableAt_rD (S : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) :
    DifferentiableAt ℂ (rD S n) z := by
  unfold rD
  exact DifferentiableAt.fun_finsetProd fun p _ => (differentiableAt_id.sub_const p).pow (n p)

/-- `rF Y S n` is differentiable off `S`, for `Y` entire. -/
lemma differentiableAt_rF {Y : ℂ → ℂ} (hY : Differentiable ℂ Y) {S : Finset ℂ} {n : ℂ → ℕ}
    {z : ℂ} (hz : ∀ p ∈ S, z ≠ p) : DifferentiableAt ℂ (rF Y S n) z := by
  have h1 : DifferentiableAt ℂ Y z := hY.differentiableAt
  have h2 : DifferentiableAt ℂ (rD S n) z := differentiableAt_rD S n z
  have h3 : rD S n z ≠ 0 := rD_ne_zero hz
  have h4 : DifferentiableAt ℂ (Y / rD S n) z := h1.div h2 h3
  have hFr : rF Y S n = Y / rD S n := by
    funext w
    rw [rF, Pi.div_apply]
  rw [hFr]
  exact h4

/-- `rPrin a p N` is differentiable away from `p`. -/
lemma differentiableAt_rPrin (a : ℕ → ℂ) (p : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ p) :
    DifferentiableAt ℂ (rPrin a p N) z := by
  unfold rPrin
  exact DifferentiableAt.fun_sum fun i _ =>
    (differentiableAt_const (c := a i)).mul
      ((differentiableAt_id.sub_const p).zpow (Or.inl (sub_ne_zero.mpr hz)))

/-- Where `Y = W * rD`, the function `W` agrees with `rF Y S n`. -/
lemma rF_eq_of {W Y : ℂ → ℂ} {S : Finset ℂ} {n : ℂ → ℕ} {z : ℂ} (hz : z ∉ (S : Set ℂ))
    (h : Y z = W z * rD S n z) : rF Y S n z = W z := by
  have hne : rD S n z ≠ 0 :=
    rD_ne_zero fun p hp => by intro hzp; exact hz (mem_of_eq_mem hzp hp)
  rw [rF, h, mul_div_cancel_right₀ _ hne]

/-- A point of a sphere does not lie in the enclosed ball. -/
lemma ne_of_mem_sphere_of_mem_ball {c w z : ℂ} {ρ : ℝ} (_hρ : 0 < ρ)
    (hw : w ∈ Metric.ball c ρ) (hz : z ∈ Metric.sphere c ρ) : z ≠ w := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_eq_norm] at hw
  intro h
  rw [h] at hz
  linarith

/-- Integral of a principal part over a circle: only the `(z - w)⁻¹` term survives. -/
theorem circleIntegral_zpow_sum (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ)
    (hw : w ∈ Metric.ball c ρ) (N : ℕ) (a : ℕ → ℂ) :
    (∮ z in C(c, ρ), ∑ i ∈ Finset.range N, a i * (z - w) ^ ((i : ℤ) - (N : ℤ)))
      = 2 * (Real.pi : ℂ) * Complex.I * (if 0 < N then a (N - 1) else 0) := by
  have hInt : ∀ i ∈ Finset.range N,
      CircleIntegrable (fun z : ℂ => a i * (z - w) ^ ((i : ℤ) - (N : ℤ))) c ρ := by
    intro i _
    refine ContinuousOn.circleIntegrable hρ.le ?_
    have hz : ContinuousOn (fun z : ℂ => (z - w) ^ ((i : ℤ) - (N : ℤ)))
        (Metric.sphere c ρ) :=
      ((continuousOn_id' (Metric.sphere c ρ)).sub continuousOn_const).zpow₀ ((i : ℤ) - (N : ℤ))
        (fun z hz' => Or.inl (sub_ne_zero.mpr (ne_of_mem_sphere_of_mem_ball hρ hw hz')))
    exact continuousOn_const.mul hz
  rw [circleIntegral.integral_fun_sum hInt]
  have hterm : ∀ i : ℕ, (∮ z in C(c, ρ), a i * (z - w) ^ ((i : ℤ) - (N : ℤ)))
      = (if (i : ℤ) - (N : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I * a i else 0) := by
    intro i
    by_cases h : (i : ℤ) - (N : ℤ) = -1
    · have h1 : (∮ z in C(c, ρ), (z - w) ^ ((i : ℤ) - (N : ℤ)))
          = 2 * (Real.pi : ℂ) * Complex.I := by
        rw [h]
        simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := c) (w := w) (R := ρ) hw
      rw [if_pos h, circleIntegral.integral_const_mul, h1]
      ring
    · have h1 : (∮ z in C(c, ρ), (z - w) ^ ((i : ℤ) - (N : ℤ))) = 0 :=
        circleIntegral.integral_sub_zpow_of_ne h c w ρ
      rw [if_neg h, circleIntegral.integral_const_mul, h1, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hc : ((N - 1 : ℕ) : ℤ) - (N : ℤ) = -1 := by omega
    have hs : (∑ i ∈ Finset.range N,
          (if (i : ℤ) - (N : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I * a i else 0))
        = (if ((N - 1 : ℕ) : ℤ) - (N : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I * a (N - 1) else 0) :=
      Finset.sum_eq_single (N - 1)
        (fun i hi hne => by
          rw [if_neg]
          intro h2
          have hi' : i < N := Finset.mem_range.mp hi
          exact hne (by omega))
        (fun hmem => absurd (Finset.mem_range.mpr (Nat.sub_lt hN Nat.one_pos)) hmem)
    rw [hs, if_pos hc, if_pos hN]

/-- Away from a finite set, a point has a neighbourhood avoiding it. -/
lemma eventually_ne_finset {T : Finset ℂ} {z : ℂ} (hz : z ∉ T) :
    ∀ᶠ w in 𝓝 z, ∀ q ∈ T, w ≠ q := by
  have hopen : IsOpen (((T : Finset ℂ) : Set ℂ))ᶜ :=
    (Set.Finite.isClosed (Finset.finite_toSet T)).isOpen_compl
  filter_upwards [hopen.mem_nhds (by simpa using hz)] with w hw
  simp only [Set.mem_compl_iff, Finset.mem_coe] at hw
  exact fun q hq hwq => hw (by rw [hwq]; exact hq)

/-- `rPrin a q N` is analytic away from `q`. -/
lemma analyticAt_rPrin (a : ℕ → ℂ) (q : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ q) :
    AnalyticAt ℂ (rPrin a q N) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact differentiableAt_rPrin a q N hw

/-- A finite sum of principal parts is analytic off the corresponding poles. -/
lemma analyticAt_finset_sum_rPrin (T : Finset ℂ) (a : ℂ → ℕ → ℂ) (N : ℂ → ℕ) {z : ℂ}
    (hz : z ∉ T) : AnalyticAt ℂ (fun w => ∑ q ∈ T, rPrin (a q) q (N q) w) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_finset hz] with w hw
  exact DifferentiableAt.fun_sum fun q hq => differentiableAt_rPrin (a q) q (N q) (hw q hq)

/-- The regular part `rNice` is analytic at the pole it is built from. -/
theorem analyticAt_rNice (Y : ℂ → ℂ) (S : Finset ℂ) (n : ℂ → ℕ) (H : ℂ → ℂ → ℂ) (p : ℂ)
    (hH : AnalyticAt ℂ (H p) 0) (hp : p ∈ S) : AnalyticAt ℂ (rNice Y S n H p) p := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => H p (z - p)) p := by
    simpa using hH.comp_sub p
  have h2 : AnalyticAt ℂ (fun z : ℂ => ∑ q ∈ S.erase p, rPrin (rC Y S n q) q (n q) z) p :=
    analyticAt_finset_sum_rPrin (S.erase p) (fun q => rC Y S n q) (fun q => n q)
      (Finset.notMem_erase p S)
  have h3 : AnalyticAt ℂ (rNice Y S n H p) p := by
    have h4 : rNice Y S n H p = (fun z : ℂ => H p (z - p))
        - fun z : ℂ => ∑ q ∈ S.erase p, rPrin (rC Y S n q) q (n q) z := by
      funext w
      rw [rNice, Pi.sub_apply]
    rw [h4]
    exact h1.sub h2
  exact h3

/-- Away from the pole `p`, the function `rG` coincides with `rNice p`. -/
lemma rG_eq_rNice {Y : ℂ → ℂ} {S : Finset ℂ} {n : ℂ → ℕ} {H : ℂ → ℂ → ℂ} {p : ℂ}
    (hp : p ∈ S) (hH : rIsExpansion Y S n H p) {w : ℂ} (hw : w ≠ p) :
    rG Y S n w = rNice Y S n H p w := by
  have hexp : rF Y S n w = rPrin (rC Y S n p) p (n p) w + H p (w - p) := by
    have h := hH.2.2 (w - p) (sub_ne_zero.mpr hw)
    have hzw : p + (w - p) = w := by ring
    simpa [hzw] using h
  have hsplit : (∑ q ∈ S, rPrin (rC Y S n q) q (n q) w)
      = rPrin (rC Y S n p) p (n p) w
        + ∑ q ∈ S.erase p, rPrin (rC Y S n q) q (n q) w := by
    rw [← Finset.sum_erase_add S (fun q => rPrin (rC Y S n q) q (n q) w) hp, add_comm]
  have hG : rG Y S n w = rF Y S n w - ∑ q ∈ S, rPrin (rC Y S n q) q (n q) w := rfl
  have hN : rNice Y S n H p w = H p (w - p)
      - ∑ q ∈ S.erase p, rPrin (rC Y S n q) q (n q) w := rfl
  rw [hG, hsplit, hexp, hN]
  ring

/-- Local expansion of `Y / ∏ (z - p')^(n p')` at the poles `p ∈ S`. -/
theorem exists_expansion_local (Y : ℂ → ℂ) (hY : Differentiable ℂ Y) (S : Finset ℂ)
    (n : ℂ → ℕ) : ∃ H : ℂ → ℂ → ℂ, ∀ p ∈ S, rIsExpansion Y S n H p := by
  classical
  have key : ∀ p : ℂ, ∃ F : ℂ → ℂ, p ∈ S →
      AnalyticAt ℂ F 0 ∧
      (∀ w, rU Y S n p w
        = (∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ i) + w ^ (n p) * F w) ∧
      (∀ w ≠ 0, rF Y S n (p + w) = rPrin (rC Y S n p) p (n p) (p + w) + F w) := by
    intro p
    have hU : AnalyticAt ℂ (rU Y S n p) 0 := by
      have hYan : AnalyticAt ℂ (fun w : ℂ => Y (p + w)) 0 :=
        (hY.comp ((differentiable_const p).add differentiable_id)).analyticAt 0
      have hDan : AnalyticAt ℂ (fun w : ℂ => rDp S n p (p + w)) 0 := by
        rw [analyticAt_iff_eventually_differentiableAt]
        exact Filter.Eventually.of_forall fun z => by
          unfold rDp
          exact DifferentiableAt.fun_finsetProd fun q _ =>
            (((differentiableAt_const (c := p)).add differentiableAt_id).sub_const q).pow (n q)
      have hne : rDp S n p (p + 0) ≠ 0 := by
        rw [add_zero, rDp, Finset.prod_ne_zero_iff]
        intro q hq
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hq)))
      have hdiv : AnalyticAt ℂ ((fun w : ℂ => Y (p + w))
          / fun w : ℂ => rDp S n p (p + w)) 0 := hYan.div hDan hne
      have hU' : rU Y S n p
          = (fun w : ℂ => Y (p + w)) / fun w : ℂ => rDp S n p (p + w) := by
        funext w
        rw [rU, Pi.div_apply]
      rw [hU']
      exact hdiv
    obtain ⟨F, hF, hFid⟩ := hU.exists_eq_sum_add_pow_mul (n p)
    have hnum : ∀ w : ℂ,
        (∑ i ∈ Finset.range (n p), (w ^ i / ↑i.factorial) • iteratedDeriv i (rU Y S n p) 0)
          = ∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ i := by
      intro w
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rC]
      simp only [smul_eq_mul]
      ring
    refine ⟨F, fun hp => ⟨hF, ?_, ?_⟩⟩
    · intro w
      rw [hFid w, hnum w, smul_eq_mul]
    · intro w hw
      have hD : rD S n (p + w) = rDp S n p (p + w) * w ^ (n p) := by
        rw [rD, rDp, ← Finset.prod_erase_mul S (fun q => (p + w - q) ^ (n q)) hp,
          add_sub_cancel_left]
      have hsum : (∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ i) / w ^ (n p)
          = ∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ ((i : ℤ) - ((n p : ℕ) : ℤ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hz : w ^ ((i : ℤ) - ((n p : ℕ) : ℤ)) = w ^ i / w ^ (n p) := by
          rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast]
        rw [← mul_div_assoc', ← hz]
      have hrem : (w ^ (n p) * F w) / w ^ (n p) = F w := by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
      calc rF Y S n (p + w)
          = (Y (p + w) / rDp S n p (p + w)) / w ^ (n p) := by rw [rF, hD, ← div_div]
        _ = rU Y S n p w / w ^ (n p) := by rw [rU]
        _ = ((∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ i) + w ^ (n p) * F w)
              / w ^ (n p) := by rw [hFid w, hnum w, smul_eq_mul]
        _ = (∑ i ∈ Finset.range (n p), rC Y S n p i * w ^ ((i : ℤ) - ((n p : ℕ) : ℤ)))
              + F w := by rw [add_div, hsum, hrem]
        _ = rPrin (rC Y S n p) p (n p) (p + w) + F w := by
              rw [rPrin]
              simp only [add_sub_cancel_left]
  choose H hH using key
  exact ⟨H, hH⟩

/-- The corrected function `rPhi` is differentiable everywhere. -/
theorem differentiableAt_rPhi (Y : ℂ → ℂ) (hY : Differentiable ℂ Y) (S : Finset ℂ)
    (n : ℂ → ℕ) (H : ℂ → ℂ → ℂ) (hH : ∀ p ∈ S, rIsExpansion Y S n H p) (z : ℂ) :
    DifferentiableAt ℂ (rPhi Y S n H) z := by
  classical
  by_cases hzS : z ∈ S
  · have hev : rPhi Y S n H =ᶠ[𝓝 z] rNice Y S n H z := by
      refine (eventually_ne_finset (Finset.notMem_erase z S)).mono fun w hw => ?_
      rcases eq_or_ne w z with hwz | hwz
      · rw [hwz]
        have hz0 : (∑ p ∈ S, (if z = p then rNice Y S n H p z - rG Y S n p else 0))
            = rNice Y S n H z z - rG Y S n z := by
          rw [Finset.sum_eq_single z (fun p hp hpz => if_neg (Ne.symm hpz))
            (fun hz' => absurd hzS hz')]
          simp
        have hG0 : rPhi Y S n H z = rG Y S n z
            + ∑ p ∈ S, (if z = p then rNice Y S n H p z - rG Y S n p else 0) := rfl
        rw [hG0, hz0]
        ring
      · have hwS : w ∉ (S : Set ℂ) := by
          intro hwmem
          rw [← Finset.insert_erase hzS] at hwmem
          rcases Finset.mem_insert.mp hwmem with h | h
          · exact hwz h
          · exact hw w h rfl
        have h1 : rPhi Y S n H w = rG Y S n w := by
          have hz0 : (∑ p ∈ S, (if w = p then rNice Y S n H p w - rG Y S n p else 0)) = 0 :=
            Finset.sum_eq_zero fun p hp => if_neg (fun h => hwS (by rw [h]; exact hp))
          rw [show rPhi Y S n H w
                = rG Y S n w
                  + ∑ p ∈ S, (if w = p then rNice Y S n H p w - rG Y S n p else 0)
                from rfl, hz0, add_zero]
        rw [h1, rG_eq_rNice hzS (hH z hzS) hwz]
    exact (analyticAt_rNice Y S n H z (hH z hzS).1 hzS).differentiableAt.congr_of_eventuallyEq hev
  · have hev : rPhi Y S n H =ᶠ[𝓝 z] rG Y S n := by
      refine (eventually_ne_finset hzS).mono fun w hw => ?_
      have hwS : w ∉ (S : Set ℂ) := fun hmem => hw w hmem rfl
      have hz0 : (∑ p ∈ S, (if w = p then rNice Y S n H p w - rG Y S n p else 0)) = 0 :=
        Finset.sum_eq_zero fun p hp => if_neg (fun h => hwS (by rw [h]; exact hp))
      rw [show rPhi Y S n H w
            = rG Y S n w + ∑ p ∈ S, (if w = p then rNice Y S n H p w - rG Y S n p else 0)
            from rfl, hz0, add_zero]
    have hG : DifferentiableAt ℂ (rG Y S n) z := by
      have h1 : DifferentiableAt ℂ (rF Y S n) z :=
        differentiableAt_rF hY fun p hp => by intro h; exact hzS (by rw [h]; exact hp)
      have h2 : DifferentiableAt ℂ (fun w => ∑ p ∈ S, rPrin (rC Y S n p) p (n p) w) z :=
        DifferentiableAt.fun_sum fun p hp =>
          differentiableAt_rPrin (rC Y S n p) p (n p) (by intro h; exact hzS (by rw [h]; exact hp))
      have hG' : rG Y S n = fun w => rF Y S n w
          - ∑ p ∈ S, rPrin (rC Y S n p) p (n p) w := rfl
      rw [hG']
      exact h1.sub h2
    exact hG.congr_of_eventuallyEq hev

/-- Residue formula on a disc. Let `Y : ℂ → ℂ` be entire and let `W` agree off the finite set
`S ⊆ ball 0 R` with `Y z / ∏_{p ∈ S} (z - p) ^ (n p)` (the value of `W` at the poles themselves is
irrelevant). Then the integral of `W` over the big circle `C(0,R)` equals the sum of its integrals
over the small circles `C(p, ρ p)` around the poles, provided the small discs have positive radii,
lie in `ball 0 R`, and are separated from the other poles (`ρ p < ‖p - p'‖`). -/
theorem residue_disc (W Y : ℂ → ℂ) (R : ℝ) (S : Finset ℂ) (n : ℂ → ℕ) (ρ : ℂ → ℝ)
    (hR : 0 < R) (hS : ∀ p ∈ S, p ∈ Metric.ball 0 R) (hρ0 : ∀ p ∈ S, 0 < ρ p)
    (hρR : ∀ p ∈ S, Metric.closedBall p (ρ p) ⊆ Metric.ball 0 R)
    (hsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → ρ p < ‖p - p'‖)
    (hY : Differentiable ℂ Y)
    (hYeq : ∀ z ∈ Metric.closedBall 0 R, z ∉ (S : Set ℂ) →
      Y z = W z * (∏ p ∈ S, (z - p) ^ (n p))) :
    (∮ z in C(0, R), W z) = ∑ p ∈ S, ∮ z in C(p, ρ p), W z := by
  classical
  obtain ⟨H, hH⟩ := exists_expansion_local Y hY S n
  have hPhidiff : ∀ z : ℂ, DifferentiableAt ℂ (rPhi Y S n H) z :=
    fun z => differentiableAt_rPhi Y hY S n H hH z
  -- The pointwise splitting `rF = rPhi + principal parts` away from `S`.
  have hsplit : ∀ {z : ℂ}, z ∉ (S : Set ℂ) →
      rF Y S n z = rPhi Y S n H z + ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z := by
    intro z hz
    have h1 : rPhi Y S n H z = rG Y S n z := by
      have hzero : (∑ p ∈ S, (if z = p then rNice Y S n H p z - rG Y S n p else 0)) = 0 :=
        Finset.sum_eq_zero fun p hp => if_neg (by intro h; exact hz (mem_of_eq_mem h hp))
      change rG Y S n z + ∑ p ∈ S, (if z = p then rNice Y S n H p z - rG Y S n p else 0)
        = rG Y S n z
      rw [hzero, add_zero]
    have h2 : rG Y S n z = rF Y S n z - ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z := rfl
    rw [h1, h2]
    ring
  -- ### the big circle
  have hsphereBig : ∀ z ∈ Metric.sphere (0 : ℂ) R, z ∉ (S : Set ℂ) := by
    intro z hz hzS
    have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using hz
    have hpn : ‖z‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hS z hzS
    linarith
  have hW_big : (∮ z in C(0, R), W z) = ∮ z in C(0, R), rF Y S n z := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    exact (rF_eq_of (hz := hsphereBig z hz)
      (by simpa [rD] using hYeq z (Metric.sphere_subset_closedBall hz) (hsphereBig z hz))).symm
  have hsplitBig : (∮ z in C(0, R), rF Y S n z)
      = ∮ z in C(0, R), (rPhi Y S n H z + ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z) :=
    circleIntegral.integral_congr hR.le fun z hz => hsplit (hsphereBig z hz)
  have hIntPrinBig : ∀ p ∈ S, CircleIntegrable (rPrin (rC Y S n p) p (n p)) (0 : ℂ) R := by
    intro p hp
    refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
    have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using hz
    have hpn : ‖p‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hS p hp
    have hzp : z ≠ p := by
      intro h
      rw [h] at hzn
      linarith
    exact (differentiableAt_rPrin (rC Y S n p) p (n p) hzp).continuousAt.continuousWithinAt
  have hIntPhiBig : CircleIntegrable (rPhi Y S n H) (0 : ℂ) R :=
    ContinuousOn.circleIntegrable hR.le fun z _ => (hPhidiff z).continuousAt.continuousWithinAt
  have hIntSumBig : CircleIntegrable (fun z => ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z)
      (0 : ℂ) R :=
    ContinuousOn.circleIntegrable hR.le fun z hz =>
      (DifferentiableAt.fun_sum fun p hp =>
        differentiableAt_rPrin (rC Y S n p) p (n p) (fun h => hsphereBig z hz (mem_of_eq_mem h hp))
        ).continuousAt.continuousWithinAt
  have hAddBig := circleIntegral.integral_add hIntPhiBig hIntSumBig
  have hZeroBig : (∮ z in C(0, R), rPhi Y S n H z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
      (fun z _ => (hPhidiff z).continuousAt.continuousWithinAt) (fun z _ => hPhidiff z)
  have hSumBig := circleIntegral.integral_fun_sum hIntPrinBig
  have hPrinBig : ∀ p ∈ S, (∮ z in C(0, R), rPrin (rC Y S n p) p (n p) z)
      = 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) := by
    intro p hp
    have h := circleIntegral_zpow_sum (0 : ℂ) R hR p (hS p hp) (n p) (rC Y S n p)
    simpa [rPrin, rRes] using h
  have hBigFinal : (∮ z in C(0, R), rF Y S n z)
      = ∑ p ∈ S, 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) := by
    calc (∮ z in C(0, R), rF Y S n z)
        = ∮ z in C(0, R), (rPhi Y S n H z
            + ∑ p ∈ S, rPrin (rC Y S n p) p (n p) z) := hsplitBig
      _ = (∮ z in C(0, R), rPhi Y S n H z)
            + ∮ z in C(0, R), (∑ p ∈ S, rPrin (rC Y S n p) p (n p) z) := hAddBig
      _ = 0 + ∑ p ∈ S, ∮ z in C(0, R), rPrin (rC Y S n p) p (n p) z := by
            rw [hZeroBig, hSumBig]
      _ = ∑ p ∈ S, 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) := by
            rw [zero_add]
            exact Finset.sum_congr rfl hPrinBig
  -- ### the small circles
  have hsmall : ∀ p ∈ S,
      (∮ z in C(p, ρ p), rF Y S n z) = 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) ∧
      (∮ z in C(p, ρ p), W z) = ∮ z in C(p, ρ p), rF Y S n z := by
    intro p hp
    have hρp : 0 < ρ p := hρ0 p hp
    have hsphereSm : ∀ z ∈ Metric.sphere p (ρ p), z ∉ (S : Set ℂ) := by
      intro z hz hzS
      have hzρ : ‖z - p‖ = ρ p := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rcases eq_or_ne z p with hzpeq | hzpne
      · rw [hzpeq, sub_self, norm_zero] at hzρ
        exact absurd hzρ.symm (ne_of_gt hρp)
      · have hne : p ≠ z := fun h => hzpne h.symm
        have hlt := hsep p hp z hzS hne
        rw [norm_sub_rev, hzρ] at hlt
        exact lt_irrefl (ρ p) hlt
    have hneBall : ∀ {z : ℂ}, z ∈ Metric.closedBall p (ρ p) →
        ∀ {q : ℂ}, q ∈ S → q ≠ p → z ≠ q := by
      intro z hz q hq hqp h
      have hzd : dist z p ≤ ρ p := by simpa [Metric.mem_closedBall] using hz
      have hpq : ρ p < dist p q := by
        simpa [dist_eq_norm] using hsep p hp q hq (fun h' => hqp h'.symm)
      have h1 : dist p q ≤ dist p z + dist z q := dist_triangle p z q
      have h2 : dist z q = 0 := by rw [h, dist_self]
      have h3 : dist p z = dist z p := dist_comm p z
      linarith
    have hIntPrinSm : ∀ q ∈ S, CircleIntegrable (rPrin (rC Y S n q) q (n q)) p (ρ p) := by
      intro q hq
      refine ContinuousOn.circleIntegrable hρp.le fun z hz => ?_
      have hzq : z ≠ q := by intro h; exact hsphereSm z hz (mem_of_eq_mem h hq)
      exact (differentiableAt_rPrin (rC Y S n q) q (n q) hzq).continuousAt.continuousWithinAt
    have hIntPhiSm : CircleIntegrable (rPhi Y S n H) p (ρ p) :=
      ContinuousOn.circleIntegrable hρp.le fun z _ => (hPhidiff z).continuousAt.continuousWithinAt
    have hIntSumSm : CircleIntegrable (fun z => ∑ q ∈ S, rPrin (rC Y S n q) q (n q) z) p (ρ p) :=
      ContinuousOn.circleIntegrable hρp.le fun z hz =>
        (DifferentiableAt.fun_sum fun q hq =>
          differentiableAt_rPrin (rC Y S n q) q (n q)
            (by intro h; exact hsphereSm z hz (mem_of_eq_mem h hq))).continuousAt.continuousWithinAt
    have hSplitSm : (∮ z in C(p, ρ p), rF Y S n z)
        = ∮ z in C(p, ρ p), (rPhi Y S n H z + ∑ q ∈ S, rPrin (rC Y S n q) q (n q) z) :=
      circleIntegral.integral_congr hρp.le fun z hz => hsplit (hsphereSm z hz)
    have hAddSm := circleIntegral.integral_add hIntPhiSm hIntSumSm
    have hZeroSm : (∮ z in C(p, ρ p), rPhi Y S n H z) = 0 :=
      circleIntegral_eq_zero_of_differentiable_on_off_countable hρp.le Set.countable_empty
        (fun z _ => (hPhidiff z).continuousAt.continuousWithinAt) (fun z _ => hPhidiff z)
    have hSumSm := circleIntegral.integral_fun_sum hIntPrinSm
    have hPrinSm : ∀ q ∈ S, (∮ z in C(p, ρ p), rPrin (rC Y S n q) q (n q) z)
        = (if q = p then 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) else 0) := by
      intro q hq
      by_cases hqp : q = p
      · rw [hqp, if_pos rfl]
        have h := circleIntegral_zpow_sum p (ρ p) hρp p
          (Metric.mem_ball.mpr (by simpa using hρp)) (n p) (rC Y S n p)
        simpa [rPrin, rRes] using h
      · rw [if_neg hqp]
        apply circleIntegral_eq_zero_of_differentiable_on_off_countable hρp.le Set.countable_empty
        · intro z hz
          have hzq : z ≠ q := hneBall hz hq hqp
          exact (differentiableAt_rPrin (rC Y S n q) q (n q) hzq).continuousAt.continuousWithinAt
        · intro z hz
          have hzq : z ≠ q := hneBall (Metric.ball_subset_closedBall hz.1) hq hqp
          exact differentiableAt_rPrin (rC Y S n q) q (n q) hzq
    refine ⟨?_, ?_⟩
    · calc (∮ z in C(p, ρ p), rF Y S n z)
          = ∮ z in C(p, ρ p), (rPhi Y S n H z
              + ∑ q ∈ S, rPrin (rC Y S n q) q (n q) z) := hSplitSm
        _ = (∮ z in C(p, ρ p), rPhi Y S n H z)
              + ∮ z in C(p, ρ p), (∑ q ∈ S, rPrin (rC Y S n q) q (n q) z) := hAddSm
        _ = 0 + ∑ q ∈ S, ∮ z in C(p, ρ p), rPrin (rC Y S n q) q (n q) z := by
              rw [hZeroSm, hSumSm]
        _ = 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) := by
              rw [zero_add]
              calc ∑ q ∈ S, (∮ z in C(p, ρ p), rPrin (rC Y S n q) q (n q) z)
                  = ∑ q ∈ S, (if q = p then 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p)
                      else 0) := Finset.sum_congr rfl hPrinSm
                _ = 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) :=
                    Finset.sum_ite_eq_of_mem' S p
                      (fun _ => 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p)) hp
    · refine circleIntegral.integral_congr hρp.le fun z hz => ?_
      have hzS := hsphereSm z hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) R :=
        Metric.ball_subset_closedBall (hρR p hp (Metric.sphere_subset_closedBall hz))
      exact (rF_eq_of (hz := hzS) (by simpa [rD] using hYeq z hzb hzS)).symm
  -- ### conclusion
  calc (∮ z in C(0, R), W z)
      = ∮ z in C(0, R), rF Y S n z := hW_big
    _ = ∑ p ∈ S, 2 * (Real.pi : ℂ) * I * rRes (rC Y S n p) (n p) := hBigFinal
    _ = ∑ p ∈ S, ∮ z in C(p, ρ p), W z := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact ((hsmall p hp).2.trans (hsmall p hp).1).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.analyticAt_taylor_sub -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Taylor expansion at a point of `ℂ`: if `f` is analytic at `p` then its Taylor polynomial of
order `n` approximates `f` up to `(z - p) ^ n` times a function analytic at `p`. (Shift the Mathlib
lemma `AnalyticAt.exists_eq_sum_add_pow_mul`, which is the same statement at `0`, along `z ↦ z - p`.) -/
theorem analyticAt_taylor_sub {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) (n : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ ∀ z : ℂ,
      f z = (∑ i ∈ Finset.range n, (z - p) ^ i / (i.factorial : ℂ) * iteratedDeriv i f p) +
        (z - p) ^ n * F z := by
  -- Shift `f` to the origin: `w ↦ f (p + w)` is analytic at `0`.
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ f (p + w)) 0 := by
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ p + w) 0 := by fun_prop
    have h2 := AnalyticAt.comp (g := f) (f := fun w : ℂ ↦ p + w) (x := 0)
      (by simpa using hf) h1
    simpa [Function.comp_def] using h2
  -- Mathlib's Taylor theorem at the origin for `g`.
  obtain ⟨F₀, hF₀a, hF₀⟩ := hg.exists_eq_sum_add_pow_mul n
  refine ⟨fun z : ℂ ↦ F₀ (z - p), ?_, ?_⟩
  · -- `z ↦ F₀ (z - p)` is analytic at `p`.
    have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z - p) p := by fun_prop
    have h2 := AnalyticAt.comp (g := F₀) (f := fun z : ℂ ↦ z - p) (x := p)
      (by simpa using hF₀a) hshift
    simpa [Function.comp_def] using h2
  · intro z
    have hz := hF₀ (z - p)
    -- The iterated derivatives of the shifted function are those of `f` at `p`.
    have hder : ∀ i, iteratedDeriv i (fun w : ℂ ↦ f (p + w)) 0 = iteratedDeriv i f p :=
      fun i => by
        simpa using congrFun (iteratedDeriv_comp_const_add (𝕜 := ℂ) (F := ℂ) i f p) 0
    simp only [hder] at hz
    have h1 : p + (z - p) = z := by ring
    rw [h1] at hz
    simpa [smul_eq_mul] using hz

end Work.BW

end

/- SOURCE: Submission.Work.BW.bfac_prod_algebra -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Blaschke-factor algebra: for `0 < R`, `0 < η`, a finite set `Z` of integers with
`|l| + η < R` for `l ∈ Z`, and `z ∈ ℂ` with `‖z‖ ≤ R` and `z ∉ Z`, all denominators `R² - l z` are
nonzero, the product `∏_{l∈Z} β(z;l)^{T+1}` of Blaschke factors `β(z;l) = R(z-l)/(R²-lz)` is
nonzero, and `∏_{l∈Z}(z-l)^{T+1} = (∏_{l∈Z}((R²-lz)/R)^{T+1}) · ∏_{l∈Z}β(z;l)^{T+1}`.

(Per factor: `β(z;l)·((R²-lz)/R) = z-l`; multiply over `l ∈ Z` with `Finset.prod_mul_distrib`.
For the denominator: `|l| < R` from `hZ` and `hη`, so `|l·z| ≤ |l|·‖z‖ < R²`.) -/
theorem bfac_prod_algebra (R η : ℝ) (hR : 0 < R) (hη : 0 < η) (Z : Finset ℤ)
    (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) + η < R) (Tp : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R)
    (hzZ : ∀ l ∈ Z, z ≠ (l : ℂ)) :
    (∀ l ∈ Z, (R : ℂ) ^ 2 - (l : ℂ) * z ≠ 0) ∧
      (∏ l ∈ Z, Work.BW.bfac R l z ^ (Tp + 1)) ≠ 0 ∧
      ∏ l ∈ Z, (z - (l : ℂ)) ^ (Tp + 1) =
        (∏ l ∈ Z, (((R : ℂ) ^ 2 - (l : ℂ) * z) / (R : ℂ)) ^ (Tp + 1)) *
          ∏ l ∈ Z, Work.BW.bfac R l z ^ (Tp + 1) := by
  -- `|l| < R` for `l ∈ Z`, from `|l| + η < R` and `η > 0`.
  have habs_lt : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R := by
    intro l hl
    have := hZ l hl
    linarith
  -- The denominators `R² - l z` never vanish: `‖l z‖ = |l| · ‖z‖ < R · R = R²`.
  have hden : ∀ l ∈ Z, (R : ℂ) ^ 2 - (l : ℂ) * z ≠ 0 := by
    intro l hl
    have hlR : ((|l| : ℤ) : ℝ) < R := habs_lt l hl
    intro h
    have h2 : (R : ℂ) ^ 2 = (l : ℂ) * z := sub_eq_zero.mp h
    have hnorm : ‖(R : ℂ) ^ 2‖ = ‖(l : ℂ) * z‖ := by rw [h2]
    have hRnorm : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR]
    have hlnorm : ‖(l : ℂ)‖ = ((|l| : ℤ) : ℝ) := by
      rw [Complex.norm_intCast, Int.cast_abs]
    rw [norm_pow, norm_mul, hRnorm, hlnorm] at hnorm
    have hlt2 : ((|l| : ℤ) : ℝ) * ‖z‖ < R * R := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · rw [← h0, mul_zero]; positivity
      · calc ((|l| : ℤ) : ℝ) * ‖z‖ < R * ‖z‖ := mul_lt_mul_of_pos_right hlR hpos
          _ ≤ R * R := mul_le_mul_of_nonneg_left hz hR.le
    nlinarith [hnorm, hlt2]
  -- Each Blaschke factor is nonzero.
  have hbfac : ∀ l ∈ Z, Work.BW.bfac R l z ≠ 0 := by
    intro l hl
    rw [Work.BW.bfac]
    exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr (hzZ l hl)))
      (hden l hl)
  -- The per-factor identity `((R²-l z)/R) · β(z;l) = z - l`.
  have hper : ∀ l ∈ Z,
      (((R : ℂ) ^ 2 - (l : ℂ) * z) / (R : ℂ)) * Work.BW.bfac R l z = z - (l : ℂ) := by
    intro l hl
    have hd := hden l hl
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [Work.BW.bfac]
    field_simp [hRne]
  refine ⟨hden, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact pow_ne_zero _ (hbfac l hl)
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro l hl
    rw [← mul_pow, hper l hl]

end Work.BW

end

/- SOURCE: Submission.Work.BW.cauchy_blaschke27 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Complex

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `cauchy_blaschke27`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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
lemma bw27_norm_intCast_complex (l : ℤ) : ‖(l : ℂ)‖ = ((|l| : ℤ) : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs]

/-- integer points are at distance at least one. -/
lemma bw27_one_le_norm_sub_intCast {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ ‖(a : ℂ) - (b : ℂ)‖ := by
  have h1 : ((|a - b| : ℤ) : ℝ) ≥ 1 := by
    have := Int.one_le_abs (z := a - b) (sub_ne_zero.mpr h)
    exact_mod_cast this
  rwa [← Int.cast_sub, bw27_norm_intCast_complex]

lemma bw27_differentiableAt_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  have h1 : (fun w : ℂ => ∏ i ∈ s, f i w) = (∏ i ∈ s, f i) := by
    funext w; rw [Finset.prod_apply]
  rw [h1]
  exact DifferentiableAt.finsetProd h

lemma bw27_circleIntegrable_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (h : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
  have h1 : (fun z : ℂ => ∑ i ∈ s, f i z) = (∑ i ∈ s, f i) := by
    funext w; rw [Finset.sum_apply]
  rw [h1]
  exact CircleIntegrable.sum s h


/-- BW (27): for entire `f`, `F(z) = ∏_{l∈Z} β(z;l)^{T'+1}`, `|s| < R`, `s` outside the discs `|z−l| ≤ η` (`η < ½`, all inside `|z| < R`): `𝒥 − ℐ = f(s)/F(s)` with `𝒥 = (2πi)^{-1}∮_{|z|=R} f/((z−s)F)` and `ℐ = Σ_l Σ_{m ≤ T'} f_m(l)(2πi)^{-1}∮_{C_l} (z−l)^m/((z−s)F)`. Residue formula plus Taylor expansion of `f` at `l` to order `T'`. Mathlib: `circleIntegral`, Cauchy integral formula. -/
theorem cauchy_blaschke27 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R η : ℝ) (hη : 0 < η)
    (hη' : η < 1 / 2) (Z : Finset ℤ) (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) + η < R) (Tp : ℕ) (s : ℂ)
    (hsR : ‖s‖ < R) (hsZ : ∀ l ∈ Z, η < ‖s - l‖) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, R), f z / ((z - s) * ∏ l ∈ Z, bfac R l z ^ (Tp + 1))) -
      ∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
        ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1))) =
      f s / ∏ l ∈ Z, bfac R l s ^ (Tp + 1) := by
  classical
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg s) hsR
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hlt : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R := fun l hl => by have := hZ l hl; linarith
  have hη2 : η < 1 := by linarith
  -- ### definitions
  set F : ℂ → ℂ := fun z => ∏ l ∈ Z, bfac R l z ^ (Tp + 1) with hFdef
  set Pz : ℂ → ℂ := fun z => ∏ l ∈ Z, (((R : ℂ) ^ 2 - (l : ℂ) * z) / (R : ℂ)) ^ (Tp + 1) with hPdef
  set Y : ℂ → ℂ := fun z => f z * Pz z with hYdef
  set W : ℂ → ℂ := fun z => f z / ((z - s) * F z) with hWdef
  -- ### geometry
  have hgeom : ∀ z : ℂ, ‖z‖ ≤ R → ∀ l ∈ Z, (R : ℂ) ^ 2 - (l : ℂ) * z ≠ 0 := by
    intro z hz l hl hzero
    have hl' := hlt l hl
    have h2 : (l : ℂ) * z = (R : ℂ) ^ 2 := (sub_eq_zero.mp hzero).symm
    have h1 : ‖(l : ℂ) * z‖ = R ^ 2 := by
      rw [h2, norm_pow, Complex.norm_of_nonneg hR.le]
    have h3 : ‖(l : ℂ) * z‖ < R ^ 2 := by
      rw [norm_mul, bw27_norm_intCast_complex]
      calc ((|l| : ℤ) : ℝ) * ‖z‖ ≤ ((|l| : ℤ) : ℝ) * R :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ < R * R := by nlinarith
        _ = R ^ 2 := by ring
    linarith
  have hFne : ∀ z : ℂ, ‖z‖ ≤ R → (∀ l ∈ Z, z ≠ (l : ℂ)) → F z ≠ 0 := by
    intro z hz hzZ
    have h := (bfac_prod_algebra R η hR hη Z hZ Tp z hz hzZ).2.1
    simpa [hFdef] using h
  have halg : ∀ z : ℂ, ‖z‖ ≤ R → (∀ l ∈ Z, z ≠ (l : ℂ)) →
      (∏ l ∈ Z, (z - (l : ℂ)) ^ (Tp + 1)) = Pz z * F z := by
    intro z hz hzZ
    have h := (bfac_prod_algebra R η hR hη Z hZ Tp z hz hzZ).2.2
    simpa [hPdef, hFdef] using h
  -- ### differentiability
  have hProd_diff : ∀ z : ℂ, (∀ l ∈ Z, (R : ℂ) ^ 2 - (l : ℂ) * z ≠ 0) →
      DifferentiableAt ℂ (fun w : ℂ => ∏ l ∈ Z, bfac R l w ^ (Tp + 1)) z := by
    intro z hz
    refine bw27_differentiableAt_prod_finset Z (fun l hl => ?_)
    have hb : (fun w : ℂ => bfac R l w ^ (Tp + 1)) =
        fun w : ℂ => (((R : ℂ) * (w - (l : ℂ))) / ((R : ℂ) ^ 2 - (l : ℂ) * w)) ^ (Tp + 1) := by
      funext w; rw [bfac]
    rw [hb]
    exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (R : ℂ) * (w - (l : ℂ))) z).div
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (R : ℂ) ^ 2 - (l : ℂ) * w) z)
      (hz l hl)).pow _
  have hF_diff : ∀ z : ℂ, (∀ l ∈ Z, (R : ℂ) ^ 2 - (l : ℂ) * z ≠ 0) → DifferentiableAt ℂ F z := by
    intro z hz
    rw [hFdef]
    exact hProd_diff z hz
  have hPz_diff_expl : Differentiable ℂ (fun z : ℂ =>
      ∏ l ∈ Z, (((R : ℂ) ^ 2 - (l : ℂ) * z) / (R : ℂ)) ^ (Tp + 1)) := by
    intro z
    refine bw27_differentiableAt_prod_finset Z (fun l hl => ?_)
    refine DifferentiableAt.pow ?_ _
    refine DifferentiableAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · exact hRne
  have hP_diff : Differentiable ℂ Pz := by
    rw [hPdef]; exact hPz_diff_expl
  have hY_diff : Differentiable ℂ Y := by
    rw [hYdef]
    exact hf.mul hP_diff
  -- ### residue formula setup
  set Zc : Finset ℂ := Z.image (fun l : ℤ => (l : ℂ)) with hZcdef
  set S : Finset ℂ := insert s Zc with hSdef
  set nn : ℂ → ℕ := fun p => if p = s then 1 else Tp + 1 with hnndef
  set ρs : ℝ := min η ((R - ‖s‖) / 2) with hρsdef
  set ρ : ℂ → ℝ := fun p => if p = s then ρs else η with hρdef
  have hsZc : s ∉ Zc := by
    intro hs
    rw [hZcdef, Finset.mem_image] at hs
    obtain ⟨l, hl, hls⟩ := hs
    have hle := hsZ l hl
    rw [hls] at hle
    simp at hle
    linarith
  have hρs_pos : 0 < ρs := by
    rw [hρsdef]; exact lt_min hη (by linarith)
  have hρs_le_eta : ρs ≤ η := by rw [hρsdef]; exact min_le_left _ _
  have hρs_le_half : ρs ≤ (R - ‖s‖) / 2 := by rw [hρsdef]; exact min_le_right _ _
  have hρ_s : ρ s = ρs := by simp [hρdef]
  have hρ_of_ne : ∀ p : ℂ, p ≠ s → ρ p = η := fun p hp => by simp [hρdef, hp]
  have hnn_s : nn s = 1 := by simp [hnndef]
  have hnn_of_ne : ∀ p : ℂ, p ≠ s → nn p = Tp + 1 := fun p hp => by simp [hnndef, hp]
  have hmem_Zc : ∀ {p : ℂ}, p ∈ Zc ↔ ∃ l ∈ Z, (l : ℂ) = p := by
    intro p; rw [hZcdef, Finset.mem_image]
  have hS_ball : ∀ p ∈ S, p ∈ Metric.ball 0 R := by
    intro p hp
    rw [hSdef, Finset.mem_insert] at hp
    rcases hp with hps | hpZc
    · rw [hps, Metric.mem_ball, dist_zero_right]; exact hsR
    · obtain ⟨l, hl, rfl⟩ := (hmem_Zc.mp hpZc)
      rw [Metric.mem_ball, dist_zero_right, bw27_norm_intCast_complex]
      exact hlt l hl
  have hρ0 : ∀ p ∈ S, 0 < ρ p := by
    intro p hp
    rw [hSdef, Finset.mem_insert] at hp
    rcases hp with hps | hpZc
    · rw [hps, hρ_s]; exact hρs_pos
    · obtain ⟨l, hl, rfl⟩ := (hmem_Zc.mp hpZc)
      have hls : (l : ℂ) ≠ s := fun h => hsZc (by rw [← h]; exact hmem_Zc.mpr ⟨l, hl, rfl⟩)
      rw [hρ_of_ne _ hls]; exact hη
  have hρR : ∀ p ∈ S, Metric.closedBall p (ρ p) ⊆ Metric.ball 0 R := by
    intro p hp z hz
    rw [hSdef, Finset.mem_insert] at hp
    rcases hp with hps | hpZc
    · have hzs : ‖z - s‖ ≤ ρs := by
        rw [hps, hρ_s] at hz
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
        _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ ρs + ‖s‖ := by linarith
        _ ≤ (R - ‖s‖) / 2 + ‖s‖ := by linarith
        _ < R := by linarith
    · obtain ⟨l, hl, rfl⟩ := (hmem_Zc.mp hpZc)
      have hls : (l : ℂ) ≠ s := fun h => hsZc (by rw [← h]; exact hmem_Zc.mpr ⟨l, hl, rfl⟩)
      have hz' : ‖z - (l : ℂ)‖ ≤ η := by
        have h1 : ρ (l : ℂ) = η := hρ_of_ne _ hls
        rw [h1] at hz
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - (l : ℂ)) + (l : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (l : ℂ)‖ + ‖(l : ℂ)‖ := norm_add_le _ _
        _ ≤ η + ((|l| : ℤ) : ℝ) := by rw [bw27_norm_intCast_complex]; linarith
        _ < R := by linarith [hZ l hl]
  have hsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → ρ p < ‖p - p'‖ := by
    intro p hp p' hp' hne
    rw [hSdef, Finset.mem_insert] at hp hp'
    rcases hp with hps | hpZc
    · rw [hps, hρ_s]
      rcases hp' with hp's | hp'Zc
      · exact absurd (hps.trans hp's.symm) hne
      · obtain ⟨l, hl, rfl⟩ := (hmem_Zc.mp hp'Zc)
        exact lt_of_le_of_lt hρs_le_eta (hsZ l hl)
    · obtain ⟨l, hl, rfl⟩ := (hmem_Zc.mp hpZc)
      have hls : (l : ℂ) ≠ s := fun h => hsZc (by rw [← h]; exact hmem_Zc.mpr ⟨l, hl, rfl⟩)
      rw [hρ_of_ne _ hls]
      rcases hp' with hp's | hp'Zc
      · rw [hp's, norm_sub_rev]
        exact hsZ l hl
      · obtain ⟨l', hl', rfl⟩ := (hmem_Zc.mp hp'Zc)
        have hll' : l ≠ l' := fun h => hne (by rw [h])
        exact lt_of_lt_of_le hη2 (bw27_one_le_norm_sub_intCast hll')
  have hprod : ∀ z : ℂ, z ≠ s → (∀ l ∈ Z, z ≠ (l : ℂ)) →
      (∏ p ∈ S, (z - p) ^ (nn p)) = (z - s) * (∏ l ∈ Z, (z - (l : ℂ)) ^ (Tp + 1)) := by
    intro z hzs hzZ
    rw [hSdef, Finset.prod_insert hsZc, hnn_s, pow_one]
    congr 1
    rw [hZcdef, Finset.prod_image Int.cast_injective.injOn]
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [hnn_of_ne _ (fun h => hsZc (by rw [← h]; exact hmem_Zc.mpr ⟨l, hl, rfl⟩))]
  have hYeq : ∀ z ∈ Metric.closedBall 0 R, z ∉ (S : Set ℂ) →
      Y z = W z * (∏ p ∈ S, (z - p) ^ (nn p)) := by
    intro z hz hzS
    have hzs : z ≠ s := fun h => hzS (by rw [h]; exact Finset.mem_insert_self s Zc)
    have hzZc : z ∉ Zc := fun h => hzS (Finset.mem_insert_of_mem h)
    have hzZ : ∀ l ∈ Z, z ≠ (l : ℂ) := fun l hl h => hzZc (hmem_Zc.mpr ⟨l, hl, h.symm⟩)
    have hzR : ‖z‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      simpa using hz
    have hFz : F z ≠ 0 := hFne z hzR hzZ
    have halgz : (∏ l ∈ Z, (z - (l : ℂ)) ^ (Tp + 1)) = Pz z * F z := halg z hzR hzZ
    rw [hprod z hzs hzZ, hWdef, hYdef, halgz]
    have hden : (z - s) * F z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hzs) hFz
    field_simp
  have hres : (∮ z in C(0, R), W z) = ∑ p ∈ S, ∮ z in C(p, ρ p), W z :=
    residue_disc W Y R S nn ρ hR hS_ball hρ0 hρR hsep hY_diff hYeq
  have hsum : ∑ p ∈ S, ∮ z in C(p, ρ p), W z
      = (∮ z in C(s, ρs), W z) + ∑ l ∈ Z, ∮ z in C((l : ℂ), η), W z := by
    rw [hSdef, Finset.sum_insert hsZc, hρ_s, hZcdef, Finset.sum_image Int.cast_injective.injOn]
    congr 1
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hρ_of_ne _ (fun h => hsZc (by rw [← h]; exact hmem_Zc.mpr ⟨l, hl, rfl⟩))]
  -- ### the pole at `s`
  have hFne_ball_s : ∀ z : ℂ, ‖z - s‖ ≤ ρs → F z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      have h : ‖z‖ < R := by
        calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
          _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ ρs + ‖s‖ := by linarith
          _ ≤ (R - ‖s‖) / 2 + ‖s‖ := by linarith
          _ < R := by linarith
      exact h.le
    refine hFne z hzR (fun l hl hzl => ?_)
    have h2 : ‖s - (l : ℂ)‖ ≤ ρs := by rw [← hzl, norm_sub_rev]; exact hz
    linarith [hsZ l hl, hρs_le_eta]
  have hsint : (∮ z in C(s, ρs), W z) = 2 * Real.pi * Complex.I * (f s / F s) := by
    have hcongr : (∮ z in C(s, ρs), W z) = ∮ z in C(s, ρs), (f z / F z) / (z - s) := by
      refine circleIntegral.integral_congr hρs_pos.le (fun z hz => ?_)
      have h1 : ‖z - s‖ = ρs := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hFz : F z ≠ 0 := hFne_ball_s z (le_of_eq h1)
      have hzs : z ≠ s := by intro h; rw [h, sub_self, norm_zero] at h1; linarith [hρs_pos]
      rw [hWdef]
      field_simp
    rw [hcongr]
    have hFcont : ContinuousOn F (Metric.closedBall s ρs) := by
      intro z hz
      have h1 : ‖z - s‖ ≤ ρs := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hzR : ‖z‖ ≤ R := by
        have h : ‖z‖ < R := by
          calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
            _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
            _ ≤ ρs + ‖s‖ := by linarith
            _ ≤ (R - ‖s‖) / 2 + ‖s‖ := by linarith
            _ < R := by linarith
        exact h.le
      exact ((hF_diff z (fun l hl => hgeom z hzR l hl)).continuousAt).continuousWithinAt
    refine Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      Set.countable_empty ?_ ?_ ?_
    · simpa [Metric.mem_ball, dist_eq_norm] using hρs_pos
    · exact hf.continuous.continuousOn.div hFcont (fun z hz => hFne_ball_s z (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
    · intro z hz
      have h1 : ‖z - s‖ < ρs := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzR : ‖z‖ ≤ R := by
        have h : ‖z‖ < R := by
          calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
            _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
            _ ≤ ρs + ‖s‖ := by linarith
            _ ≤ (R - ‖s‖) / 2 + ‖s‖ := by linarith
            _ < R := by linarith
        exact h.le
      exact (hf z).div (hF_diff z (fun l hl => hgeom z hzR l hl)) (hFne_ball_s z h1.le)
  -- ### the poles at the integers: Taylor expansion of `f`
  have hperl : ∀ l ∈ Z, (∮ z in C((l : ℂ), η), W z)
      = ∑ m ∈ Finset.range (Tp + 1),
          taylorC f m l * ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z) := by
    intro l hl
    obtain ⟨Ft, hFt_an, hFt_eq⟩ := analyticAt_taylor_sub (hf.analyticAt (l : ℂ)) (Tp + 1)
    set Poly : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (Tp + 1),
      (z - (l : ℂ)) ^ i / (i.factorial : ℂ) * iteratedDeriv i f (l : ℂ) with hPolydef
    set Wl : ℂ → ℂ := fun z => ∏ l' ∈ Z.erase l, (z - (l' : ℂ)) ^ (Tp + 1) with hWldef
    set ψ : ℂ → ℂ := fun z => Ft z * Pz z / ((z - s) * Wl z) with hψdef
    have sphere_norm : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → ‖z‖ < R := by
      intro z hz
      calc ‖z‖ = ‖(z - (l : ℂ)) + (l : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (l : ℂ)‖ + ‖(l : ℂ)‖ := norm_add_le _ _
        _ = η + ((|l| : ℤ) : ℝ) := by rw [hz, bw27_norm_intCast_complex]
        _ < R := by linarith [hZ l hl]
    have sphere_ne_Z : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → ∀ l' ∈ Z, z ≠ (l' : ℂ) := by
      intro z hz l' hl' hzl'
      have h3 : ‖(l : ℂ) - (l' : ℂ)‖ = η := by rw [← hzl', norm_sub_rev]; exact hz
      rcases eq_or_ne l' l with rfl | hne
      · rw [sub_self, norm_zero] at h3; linarith [hη]
      · have h2 : (1 : ℝ) ≤ ‖(l : ℂ) - (l' : ℂ)‖ := bw27_one_le_norm_sub_intCast (Ne.symm hne)
        linarith [hη2]
    have sphere_ne_s : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → z ≠ s := by
      intro z hz hzs
      have h2 := hsZ l hl
      have h3 : ‖s - (l : ℂ)‖ = η := by rw [← hzs]; exact hz
      linarith
    have sphere_F_ne : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → F z ≠ 0 := fun z hz =>
      hFne z (le_of_lt (sphere_norm z hz)) (sphere_ne_Z z hz)
    have sphere_Wl_ne : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → Wl z ≠ 0 := by
      intro z hz
      rw [hWldef]
      refine Finset.prod_ne_zero_iff.mpr (fun l' hl' => pow_ne_zero _ (sub_ne_zero.mpr ?_))
      exact sphere_ne_Z z hz l' (Finset.mem_of_mem_erase hl')
    have hFt_eq' : ∀ w : ℂ, w ≠ (l : ℂ) →
        Ft w = (f w - Poly w) / (w - (l : ℂ)) ^ (Tp + 1) := by
      intro w hw
      have h3 : f w = Poly w + (w - (l : ℂ)) ^ (Tp + 1) * Ft w := by
        rw [hPolydef]; exact hFt_eq w
      have h4 : (w - (l : ℂ)) ^ (Tp + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
      rw [h3, add_sub_cancel_left, mul_comm ((w - (l : ℂ)) ^ (Tp + 1)) (Ft w)]
      exact (mul_div_cancel_right₀ (Ft w) h4).symm
    have hFt_diff : ∀ z : ℂ, DifferentiableAt ℂ Ft z := by
      intro z
      by_cases hz : z = (l : ℂ)
      · rw [hz]; exact hFt_an.differentiableAt
      · have hGt : DifferentiableAt ℂ
            (fun w : ℂ => (f w - Poly w) / (w - (l : ℂ)) ^ (Tp + 1)) z := by
          refine DifferentiableAt.div ?_ ?_ (pow_ne_zero _ (sub_ne_zero.mpr hz))
          · refine (hf z).sub ?_
            rw [hPolydef]; fun_prop
          · fun_prop
        refine hGt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds
          (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hz)] with w hw
        exact hFt_eq' w (by simpa using hw)
    have hψ_diff : ∀ z : ℂ, z ≠ s → (∀ l' ∈ Z.erase l, z ≠ (l' : ℂ)) →
        DifferentiableAt ℂ ψ z := by
      intro z hzs hzl'
      rw [hψdef]
      refine DifferentiableAt.div ?_ ?_ ?_
      · exact (hFt_diff z).mul (hP_diff z)
      · refine DifferentiableAt.mul (differentiableAt_id.sub_const s) ?_
        rw [hWldef]
        exact bw27_differentiableAt_prod_finset (Z.erase l)
          (fun l' hl' => (differentiableAt_id.sub_const _).pow _)
      · refine mul_ne_zero (sub_ne_zero.mpr hzs) ?_
        rw [hWldef]
        exact Finset.prod_ne_zero_iff.mpr (fun l' hl' =>
          pow_ne_zero _ (sub_ne_zero.mpr (hzl' l' hl')))
    have key : ∀ z : ℂ, ‖z - (l : ℂ)‖ = η → W z =
        (∑ m ∈ Finset.range (Tp + 1),
          taylorC f m l * ((z - (l : ℂ)) ^ m / ((z - s) * F z))) + ψ z := by
      intro z hz
      have hzR := sphere_norm z hz
      have hzZ := sphere_ne_Z z hz
      have hzs := sphere_ne_s z hz
      have hFz := sphere_F_ne z hz
      have hPz_ne : Pz z ≠ 0 := by
        rw [hPdef]
        refine Finset.prod_ne_zero_iff.mpr (fun l' hl' => pow_ne_zero _ ?_)
        exact div_ne_zero (hgeom z hzR.le l' hl') hRne
      have hWl_ne := sphere_Wl_ne z hz
      have hV : (∏ l' ∈ Z, (z - (l' : ℂ)) ^ (Tp + 1)) = (z - (l : ℂ)) ^ (Tp + 1) * Wl z := by
        rw [hWldef]
        exact (Finset.mul_prod_erase Z (fun l' => (z - (l' : ℂ)) ^ (Tp + 1)) hl).symm
      have halgz := halg z hzR.le hzZ
      have hFs : F z = (z - (l : ℂ)) ^ (Tp + 1) * Wl z / Pz z := by
        have h4 : Pz z * F z = (z - (l : ℂ)) ^ (Tp + 1) * Wl z := by rw [← halgz, hV]
        have h5 : F z * Pz z = (z - (l : ℂ)) ^ (Tp + 1) * Wl z := by rw [mul_comm]; exact h4
        rw [← h5]
        exact (mul_div_cancel_right₀ (F z) hPz_ne).symm
      have h1 : f z = Poly z + (z - (l : ℂ)) ^ (Tp + 1) * Ft z := by
        rw [hPolydef]; exact hFt_eq z
      have h2 : Poly z = ∑ i ∈ Finset.range (Tp + 1), taylorC f i l * (z - (l : ℂ)) ^ i := by
        rw [hPolydef]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [taylorC]
        ring
      have hzl : z ≠ (l : ℂ) := by intro h; rw [h, sub_self, norm_zero] at hz; linarith [hη]
      have h3 : (z - (l : ℂ)) ^ (Tp + 1) * Ft z / ((z - s) * F z) = ψ z := by
        rw [hψdef, hFs]
        have h1' : (z - (l : ℂ)) ^ (Tp + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzl)
        have h2' : (z - s) ≠ 0 := sub_ne_zero.mpr hzs
        field_simp
      calc W z = f z / ((z - s) * F z) := rfl
        _ = (Poly z + (z - (l : ℂ)) ^ (Tp + 1) * Ft z) / ((z - s) * F z) := by rw [h1]
        _ = Poly z / ((z - s) * F z) + (z - (l : ℂ)) ^ (Tp + 1) * Ft z / ((z - s) * F z) := by
              rw [add_div]
        _ = (∑ i ∈ Finset.range (Tp + 1), taylorC f i l * (z - (l : ℂ)) ^ i) /
              ((z - s) * F z) + ψ z := by rw [h2, h3]
        _ = (∑ i ∈ Finset.range (Tp + 1),
              taylorC f i l * ((z - (l : ℂ)) ^ i / ((z - s) * F z))) + ψ z := by
              congr 1
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl (fun i hi => by rw [mul_div_assoc])
    have ball_ne_s : ∀ z : ℂ, ‖z - (l : ℂ)‖ ≤ η → z ≠ s := by
      intro z hz hzs
      have h2 := hsZ l hl
      have h3 : ‖s - (l : ℂ)‖ ≤ η := by rw [← hzs]; exact hz
      linarith
    have ball_ne_Z : ∀ z : ℂ, ‖z - (l : ℂ)‖ ≤ η → ∀ l' ∈ Z.erase l, z ≠ (l' : ℂ) := by
      intro z hz l' hl' hzl'
      have hne : l ≠ l' := (Finset.ne_of_mem_erase hl').symm
      have h2 : (1 : ℝ) ≤ ‖(l : ℂ) - (l' : ℂ)‖ := bw27_one_le_norm_sub_intCast hne
      have h3 : ‖(l : ℂ) - (l' : ℂ)‖ ≤ η := by rw [← hzl', norm_sub_rev]; exact hz
      linarith [hη2]
    have hψ_zero : (∮ z in C((l : ℂ), η), ψ z) = 0 := by
      refine circleIntegral_eq_zero_of_differentiable_on_off_countable hη.le Set.countable_empty
        ?_ ?_
      · intro z hz
        have h1 : ‖z - (l : ℂ)‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        exact ((hψ_diff z (ball_ne_s z h1) (ball_ne_Z z h1)).continuousAt).continuousWithinAt
      · intro z hz
        have h1 : ‖z - (l : ℂ)‖ ≤ η := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.ball_subset_closedBall hz.1
        exact hψ_diff z (ball_ne_s z h1) (ball_ne_Z z h1)
    have hcont_term : ∀ m : ℕ, CircleIntegrable
        (fun z => taylorC f m l * ((z - (l : ℂ)) ^ m / ((z - s) * F z))) ((l : ℂ)) η := by
      intro m
      refine ContinuousOn.circleIntegrable hη.le (ContinuousOn.mul continuousOn_const ?_)
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine ContinuousOn.mul (by fun_prop) (fun z hz => ?_)
        have h1 : ‖z - (l : ℂ)‖ = η := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        exact ((hF_diff z (fun l' hl' => hgeom z (sphere_norm z h1).le l' hl')).continuousAt
          ).continuousWithinAt
      · intro z hz
        have h1 : ‖z - (l : ℂ)‖ = η := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        exact mul_ne_zero (sub_ne_zero.mpr (sphere_ne_s z h1)) (sphere_F_ne z h1)
    have hsum_int : (∮ z in C((l : ℂ), η),
          (∑ m ∈ Finset.range (Tp + 1), taylorC f m l * ((z - (l : ℂ)) ^ m / ((z - s) * F z))))
        = ∑ m ∈ Finset.range (Tp + 1),
            taylorC f m l * ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z) := by
      rw [circleIntegral.integral_fun_sum (fun m _ => hcont_term m)]
      exact Finset.sum_congr rfl (fun m _ => circleIntegral.integral_const_mul _ _ _ _)
    have hψ_int : CircleIntegrable ψ ((l : ℂ)) η := by
      refine ContinuousOn.circleIntegrable hη.le (fun z hz => ?_)
      have h1 : ‖z - (l : ℂ)‖ = η := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      exact ((hψ_diff z (sphere_ne_s z h1)
        (fun l' hl' => sphere_ne_Z z h1 l' (Finset.mem_of_mem_erase hl'))).continuousAt
        ).continuousWithinAt
    calc (∮ z in C((l : ℂ), η), W z)
        = ∮ z in C((l : ℂ), η), ((∑ m ∈ Finset.range (Tp + 1),
              taylorC f m l * ((z - (l : ℂ)) ^ m / ((z - s) * F z))) + ψ z) := by
            refine circleIntegral.integral_congr hη.le (fun z hz => ?_)
            have h1 : ‖z - (l : ℂ)‖ = η := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
            exact key z h1
      _ = (∮ z in C((l : ℂ), η), (∑ m ∈ Finset.range (Tp + 1),
              taylorC f m l * ((z - (l : ℂ)) ^ m / ((z - s) * F z)))) +
            (∮ z in C((l : ℂ), η), ψ z) :=
            circleIntegral.integral_add
              (bw27_circleIntegrable_sum_finset _ (fun m _ => hcont_term m)) hψ_int
      _ = (∑ m ∈ Finset.range (Tp + 1),
            taylorC f m l * ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z)) + 0 := by
            rw [hsum_int, hψ_zero]
      _ = ∑ m ∈ Finset.range (Tp + 1),
            taylorC f m l * ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z) := by
            rw [add_zero]
  -- ### assembly
  have hA : (∮ z in C(0, R), W z) =
      (2 * Real.pi * Complex.I) * (f s / F s) +
        (∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
          ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z)) := by
    rw [hres, hsum, hsint]
    congr 1
    exact Finset.sum_congr rfl (fun l hl => hperl l hl)
  have h2πi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfin : (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, R), W z) -
      ∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((l : ℂ), η),
          (z - (l : ℂ)) ^ m / ((z - s) * F z))
      = f s / F s := by
    rw [hA]
    have hfac : (∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((l : ℂ), η),
          (z - (l : ℂ)) ^ m / ((z - s) * F z)))
        = (2 * Real.pi * Complex.I)⁻¹ *
          (∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
            ∮ z in C((l : ℂ), η), (z - (l : ℂ)) ^ m / ((z - s) * F z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m hm => by ring)
    rw [hfac, mul_add, ← mul_assoc, inv_mul_cancel₀ h2πi, one_mul]
    ring
  rw [hWdef, hFdef] at hfin
  exact hfin

end Work.BW

end

/- SOURCE: Submission.Work.BW.jsum_integrand_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pointwise estimate on a circle for a residue integrand (BW §19 (27)): if `|z − l| = η ≤ 1`,
`κ ≤ |s − l|`, `η < κ`, `F s ≠ 0` and `‖F s‖ ≤ ‖F z‖ e^Y`, then
`‖(z−l)^m / ((z−s) F z)‖ ≤ e^Y / ((κ−η)‖F s‖)`. -/
lemma jsum_integrand_bound (F : ℂ → ℂ) (Y η κ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hκη : η < κ)
    (s z l : ℂ) (m : ℕ) (hz : ‖z - l‖ = η) (hsl : κ ≤ ‖s - l‖) (hFs : F s ≠ 0)
    (hY : ‖F s‖ ≤ ‖F z‖ * Real.exp Y) :
    ‖(z - l) ^ m / ((z - s) * F z)‖ ≤ Real.exp Y / ((κ - η) * ‖F s‖) := by
  have hκpos : 0 < κ - η := sub_pos.mpr hκη
  have hFspos : 0 < ‖F s‖ := norm_pos_iff.mpr hFs
  -- `F z ≠ 0` because otherwise `‖F s‖ ≤ 0`.
  have hFz_ne : F z ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hY
    exact absurd hY (not_le.mpr hFspos)
  have hFzpos : 0 < ‖F z‖ := norm_pos_iff.mpr hFz_ne
  -- Distance estimate: `‖s - l‖ ≤ ‖s - z‖ + ‖z - l‖`, hence `κ - η ≤ ‖z - s‖`.
  have hzs : κ - η ≤ ‖z - s‖ := by
    have h1 : ‖s - l‖ ≤ ‖z - s‖ + η := by
      have h := norm_add_le (s - z) (z - l)
      rw [show (s - z) + (z - l) = s - l by ring] at h
      rw [hz, norm_sub_rev s z] at h
      exact h
    linarith
  have hA : 0 < ‖z - s‖ * ‖F z‖ := mul_pos (lt_of_lt_of_le hκpos hzs) hFzpos
  have hB : 0 < (κ - η) * ‖F s‖ := mul_pos hκpos hFspos
  have hηm : η ^ m ≤ 1 := pow_le_one₀ hη.le hη1
  -- Compute the norm of the integrand.
  have hN : ‖(z - l) ^ m / ((z - s) * F z)‖ = η ^ m / (‖z - s‖ * ‖F z‖) := by
    rw [norm_div, norm_mul, norm_pow, hz]
  rw [hN]
  -- Cross-multiplied form of the target inequality.
  have h1 : η ^ m * (κ - η) ≤ ‖z - s‖ := by
    have := mul_le_mul_of_nonneg_right hηm hκpos.le
    rw [one_mul] at this
    linarith
  have h2 : η ^ m * (κ - η) * ‖F s‖ ≤ ‖z - s‖ * ‖F s‖ :=
    mul_le_mul_of_nonneg_right h1 hFspos.le
  have h3 : ‖z - s‖ * ‖F s‖ ≤ ‖z - s‖ * (‖F z‖ * Real.exp Y) :=
    mul_le_mul_of_nonneg_left hY (norm_nonneg _)
  have h4 : ‖z - s‖ * (‖F z‖ * Real.exp Y) = Real.exp Y * (‖z - s‖ * ‖F z‖) := by ring
  have hgoal : η ^ m * ((κ - η) * ‖F s‖) ≤ Real.exp Y * (‖z - s‖ * ‖F z‖) := by
    have := le_trans (le_trans h2 h3) (le_of_eq h4)
    nlinarith [this]
  rw [div_le_iff₀ hA, div_mul_eq_mul_div, le_div_iff₀ hB]
  exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.jsum_sum_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Double triangle inequality: a sum over `Z × {0,…,Tp}` whose summands all have norm at most `c`
has norm at most `|Z|(Tp+1)c`. -/
lemma jsum_sum_bound (Z : Finset ℤ) (Tp : ℕ) (b : ℤ → ℕ → ℂ) (c : ℝ)
    (hb : ∀ l ∈ Z, ∀ m ∈ Finset.range (Tp + 1), ‖b l m‖ ≤ c) :
    ‖∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), b l m‖ ≤ (Z.card : ℝ) * (Tp + 1) * c := by
  calc ‖∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), b l m‖
      ≤ ∑ l ∈ Z, ‖∑ m ∈ Finset.range (Tp + 1), b l m‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), ‖b l m‖ := by
        apply Finset.sum_le_sum
        intro l hl
        exact norm_sum_le _ _
    _ ≤ ∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), c := by
        apply Finset.sum_le_sum
        intro l hl
        apply Finset.sum_le_sum
        intro m hm
        exact hb l hl m hm
    _ = (Z.card : ℝ) * (Tp + 1) * c := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          nsmul_eq_mul]
        push_cast
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.jsum_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- BW §19 (27), residue-sum side: with `F(z) = ∏_{l' ∈ Z} β(z;l')^{T'+1}` and `f_m(l)` the Taylor coefficients of `f` at `l` (BW's (21)/(22) bound them by `‖f s‖ e^V`), the sum of residue integrals over the circles `C_l = {|z - l| = η}` is bounded by `|Z|(T'+1) η/(κ-η) e^{V+Y} ‖f s‖/‖F(s)‖`, using `|z - s| ≥ κ - η` on `C_l` (from `|s - l| ≥ κ`) and `‖F(s)‖ ≤ ‖F(z)‖ e^Y` on `C_l`. -/
lemma jsum_bound (f : ℂ → ℂ) (R η κ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hκη : η < κ)
    (Z : Finset ℤ) (Tp : ℕ) (s : ℂ) (V Y : ℝ)
    (hsZ : ∀ l ∈ Z, κ ≤ ‖s - l‖)
    (hV : ∀ l ∈ Z, ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ ‖f s‖ * Real.exp V)
    (hY : ∀ l ∈ Z, ∀ z : ℂ, ‖z - l‖ = η →
      ‖∏ l' ∈ Z, bfac R l' s ^ (Tp + 1)‖ ≤ ‖∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)‖ * Real.exp Y)
    (hFs : (∏ l ∈ Z, bfac R l s ^ (Tp + 1)) ≠ 0) :
    ‖∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
        ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)))‖
      ≤ ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y)) *
          (‖f s‖ / ‖(∏ l ∈ Z, bfac R l s ^ (Tp + 1))‖) := by
  have hterm : ∀ l ∈ Z, ∀ m ∈ Finset.range (Tp + 1),
      ‖taylorC f m l * ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)))‖
        ≤ η / (κ - η) * Real.exp (V + Y) * (‖f s‖ / ‖∏ l ∈ Z, bfac R l s ^ (Tp + 1)‖) := by
    intro l hl m hm
    have hmTp : m ≤ Tp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have htv := hV l hl m hmTp
    have hcirc : ‖(2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1))‖
        ≤ η * (Real.exp Y / ((κ - η) * ‖∏ l' ∈ Z, bfac R l' s ^ (Tp + 1)‖)) := by
      have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        (f := fun z => (z - (l:ℂ)) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)))
        (c := (l : ℂ)) (R := η)
        (C := Real.exp Y / ((κ - η) * ‖∏ l' ∈ Z, bfac R l' s ^ (Tp + 1)‖)) hη.le ?_
      · simpa only [smul_eq_mul] using h
      · intro z hz
        rw [mem_sphere_iff_norm] at hz
        exact jsum_integrand_bound (fun z => ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)) Y η κ hη hη1 hκη
          s z (l : ℂ) m hz (hsZ l hl) hFs (hY l hl z hz)
    calc ‖taylorC f m l * ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)))‖
        = ‖taylorC f m l‖ * ‖(2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1))‖ :=
          norm_mul _ _
      _ ≤ (‖f s‖ * Real.exp V) *
            (η * (Real.exp Y / ((κ - η) * ‖∏ l' ∈ Z, bfac R l' s ^ (Tp + 1)‖))) :=
          mul_le_mul htv hcirc (norm_nonneg _) (by positivity)
      _ = η / (κ - η) * Real.exp (V + Y) * (‖f s‖ / ‖∏ l ∈ Z, bfac R l s ^ (Tp + 1)‖) := by
          rw [Real.exp_add]
          have hne : κ - η ≠ 0 := ne_of_gt (sub_pos.mpr hκη)
          have hFne : ‖∏ l ∈ Z, bfac R l s ^ (Tp + 1)‖ ≠ 0 :=
            ne_of_gt (norm_pos_iff.mpr hFs)
          field_simp
  have hsum := jsum_sum_bound Z Tp
      (fun l m => taylorC f m l * ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1))))
      (η / (κ - η) * Real.exp (V + Y) * (‖f s‖ / ‖∏ l ∈ Z, bfac R l s ^ (Tp + 1)‖)) hterm
  refine hsum.trans (le_of_eq ?_)
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `extrap_core`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-! ## Auxiliary facts about the Blaschke product `F` of BW (27) -/

/-- `F(z) = ∏_{l ∈ Z} β(z;l)^{T'+1}`, the denominator of the integrand of BW (27).
Defined so that the proof can write `Fprod R Z Tp z` for the literal product. -/
noncomputable def Fprod (R : ℝ) (Z : Finset ℤ) (Tp : ℕ) (z : ℂ) : ℂ :=
  ∏ l ∈ Z, bfac R l z ^ (Tp + 1)

/-- BW §18: the Blaschke factor has modulus one on the circle `|z| = R`, for `|l| < R`. -/
lemma norm_bfac_eq_one {R : ℝ} {l : ℤ} {z : ℂ} (hR : 0 < R)
    (hl : ((|l| : ℤ) : ℝ) < R) (hz : ‖z‖ = R) : ‖bfac R l z‖ = 1 := by
  have h3 : ‖((l:ℝ):ℂ)‖ = ((|l|:ℤ):ℝ) := by
    rw [show ‖((l:ℝ):ℂ)‖ = |(l:ℝ)| from by simp, Int.cast_abs]
  have hzl : z - (l:ℂ) ≠ 0 := by
    intro h
    have hz1 : z = (l:ℂ) := sub_eq_zero.mp h
    have h4 : ‖z‖ = ‖((l:ℝ):ℂ)‖ := by rw [hz1, Complex.ofReal_intCast]
    have h5 : ((|l|:ℤ):ℝ) = R := by rw [← h3, ← h4, hz]
    rw [h5] at hl
    exact lt_irrefl _ hl
  have hzlpos : (0:ℝ) < ‖z - (l:ℂ)‖ := norm_pos_iff.mpr hzl
  have hnum : ‖(R:ℂ) * (z - (l:ℂ))‖ = R * ‖z - (l:ℂ)‖ := by
    rw [norm_mul]; congr 1; simp [hR.le]
  have hkey : (R:ℂ)^2 - (l:ℂ) * z = z * (starRingEnd ℂ) (z - (l:ℂ)) := by
    have hzz : z * (starRingEnd ℂ) z = (R:ℂ)^2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, Complex.ofReal_pow]
    rw [map_sub, mul_sub, hzz]
    rw [show (l:ℂ) = ((l:ℝ):ℂ) from (Complex.ofReal_intCast l).symm, Complex.conj_ofReal,
      mul_comm ((l:ℝ):ℂ) z]
  have hden : ‖(R:ℂ)^2 - (l:ℂ) * z‖ = R * ‖z - (l:ℂ)‖ := by
    rw [hkey, norm_mul, Complex.norm_conj, hz]
  rw [bfac, norm_div, hnum, hden]
  exact div_self (by positivity)

/-- `‖F(z)‖ = 1` on the circle `|z| = R`. -/
lemma norm_Fprod_eq_one {R : ℝ} {Z : Finset ℤ} {Tp : ℕ} {z : ℂ} (hR : 0 < R)
    (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R) (hz : ‖z‖ = R) : ‖Fprod R Z Tp z‖ = 1 := by
  rw [Fprod, norm_prod]
  exact Finset.prod_eq_one fun l hl => by
    rw [norm_pow, norm_bfac_eq_one hR (hZ l hl) hz, one_pow]

/-- A single Blaschke factor does not vanish at `s` when `|l| < R`, `‖s‖ < R` and `s ≠ l`. -/
lemma bfac_ne_zero {R : ℝ} {l : ℤ} {s : ℂ} (hR : 0 < R)
    (hl : ((|l| : ℤ) : ℝ) < R) (hs : ‖s‖ < R) (hsl : s ≠ (l : ℂ)) :
    bfac R l s ≠ 0 := by
  have hden : (R : ℂ) ^ 2 - (l : ℂ) * s ≠ 0 := by
    intro h
    have h2 : (R:ℂ)^2 = (l:ℂ) * s := sub_eq_zero.mp h
    have hnorm : ‖(R:ℂ)^2‖ = ‖(l:ℂ) * s‖ := by rw [h2]
    have hRnorm : ‖(R:ℂ)‖ = R := by simp [abs_of_pos hR]
    have hlnorm : ‖(l:ℂ)‖ = ((|l|:ℤ):ℝ) := by rw [Complex.norm_intCast, Int.cast_abs]
    rw [norm_pow, norm_mul, hRnorm, hlnorm] at hnorm
    have hlt : ((|l|:ℤ):ℝ) * ‖s‖ < R * R := by
      rcases eq_or_lt_of_le (norm_nonneg s) with h0 | hpos
      · rw [← h0, mul_zero]; positivity
      · calc ((|l|:ℤ):ℝ) * ‖s‖ < R * ‖s‖ := mul_lt_mul_of_pos_right hl hpos
          _ ≤ R * R := mul_le_mul_of_nonneg_left hs.le hR.le
    nlinarith [hnorm, hlt]
  have hnum : (R : ℂ) * (s - (l : ℂ)) ≠ 0 := by
    refine mul_ne_zero (by simp [hR.ne']) (sub_ne_zero.mpr hsl)
  rw [bfac]
  exact div_ne_zero hnum hden

/-- `F(s) ≠ 0` under the hypotheses of BW §18 on the position of `s` and `Z`. -/
lemma Fprod_ne_zero {R : ℝ} {Z : Finset ℤ} {Tp : ℕ} {s : ℂ} (hR : 0 < R)
    (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R) (hs : ‖s‖ < R) (hsl : ∀ l ∈ Z, s ≠ (l : ℂ)) :
    Fprod R Z Tp s ≠ 0 := by
  rw [Fprod, Finset.prod_ne_zero_iff]
  intro l hl
  exact pow_ne_zero _ (bfac_ne_zero hR (hZ l hl) hs (hsl l hl))

/-- BW §19, `𝓙`-side: the outer circle integral of (27) is bounded by `(R/δ)·‖f s‖·e^U`. -/
lemma norm_outer_le {f : ℂ → ℂ} {R δ U : ℝ} {Z : Finset ℤ} {Tp : ℕ} {s : ℂ}
    (hR : 0 < R) (hδ : 0 < δ) (hsR : ‖s‖ + δ ≤ R)
    (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ‖f s‖ * Real.exp U) :
    ‖(2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, R), f z / ((z - s) * ∏ l ∈ Z, bfac R l z ^ (Tp + 1)))‖
      ≤ R * (‖f s‖ * Real.exp U / δ) := by
  have hsph : ∀ z ∈ Metric.sphere (0:ℂ) R,
      ‖f z / ((z - s) * ∏ l ∈ Z, bfac R l z ^ (Tp + 1))‖ ≤ ‖f s‖ * Real.exp U / δ := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hFz : ‖∏ l ∈ Z, bfac R l z ^ (Tp + 1)‖ = 1 := by
      rw [← Fprod]; exact norm_Fprod_eq_one hR hZ hz
    have hzs : δ ≤ ‖z - s‖ := by
      have h1 : ‖z‖ - ‖s‖ ≤ ‖z - s‖ := by
        have := norm_sub_norm_le z s; rw [hz] at this; linarith
      linarith
    rw [norm_div, norm_mul, hFz, mul_one]
    exact div_le_div₀ (by positivity) (hU z hz) hδ hzs
  have hthis := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => f z / ((z - s) * ∏ l ∈ Z, bfac R l z ^ (Tp + 1)))
    (c := 0) (R := R) (C := ‖f s‖ * Real.exp U / δ) hR.le hsph
  rwa [smul_eq_mul] at hthis

/-- `‖f s / F(s)‖ ≥ ‖f s‖ e^W` from `‖F(s)‖ ≤ e^{-W}`. -/
lemma exp_W_mul_le {f : ℂ → ℂ} {s : ℂ} {W : ℝ} {Fs : ℂ} (hFs : 0 < ‖Fs‖)
    (hW : ‖Fs‖ ≤ Real.exp (-W)) :
    ‖f s‖ * Real.exp W ≤ ‖f s / Fs‖ := by
  have hW' : Real.exp W ≤ ‖Fs‖⁻¹ := by
    have h1 : Real.exp W = (Real.exp (-W))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h1]
    exact inv_anti₀ hFs hW
  rw [norm_div]
  calc ‖f s‖ * Real.exp W ≤ ‖f s‖ * ‖Fs‖⁻¹ := mul_le_mul_of_nonneg_left hW' (norm_nonneg _)
    _ = ‖f s‖ / ‖Fs‖ := by rw [div_eq_mul_inv]

/-- `|Z|(T'+1)·η/(κ-η)·e^{V+Y} < 1/2` from BW's second extrapolation condition. -/
lemma expVY_lt_half {Z : Finset ℤ} {Tp : ℕ} {κ η V Y : ℝ} (hη : 0 < η) (hκη : η < κ)
    (h2 : Real.log ((Z.card : ℝ) * (Tp + 1)) + Real.log (η / (κ - η)) + V + Y
      < -Real.log 2) :
    (Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y) < 1 / 2 := by
  have hηκ : 0 < η / (κ - η) := div_pos hη (by linarith)
  rcases Nat.eq_zero_or_pos Z.card with hc | hc
  · rw [hc]; norm_num
  · have hcard : (0:ℝ) < (Z.card : ℝ) := by exact_mod_cast hc
    have hA : (0:ℝ) < (Z.card : ℝ) * (Tp + 1) := by positivity
    have hC : (0:ℝ) < Real.exp (V + Y) := Real.exp_pos _
    have hmain : (0:ℝ) < (Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y) := by
      positivity
    have hlog : Real.log ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y))
        < Real.log (1 / 2) := by
      have hsplit : Real.log ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y))
          = Real.log ((Z.card : ℝ) * (Tp + 1)) + Real.log (η / (κ - η)) + (V + Y) := by
        rw [Real.log_mul (mul_ne_zero hA.ne' hηκ.ne') hC.ne', Real.log_mul hA.ne' hηκ.ne',
          Real.log_exp]
      rw [hsplit, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hmain, Real.exp_log (by norm_num : (0:ℝ) < 1 / 2)] at hexp

/-- `(R/δ)·e^U < e^W/2` from BW's first extrapolation condition. -/
lemma expU_lt_half {R δ U W : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (h1 : Real.log (R / δ) + U - W < -Real.log 2) :
    (R / δ) * Real.exp U < (1 / 2) * Real.exp W := by
  have hRδ : 0 < R / δ := div_pos hR hδ
  have hlog : Real.log (R / δ) + U - W < Real.log (1 / 2) := by
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    linarith
  have hexp : Real.exp (Real.log (R / δ) + U - W) < Real.exp (Real.log (1 / 2)) :=
    Real.exp_lt_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hRδ,
    Real.exp_log (by norm_num : (0:ℝ) < 1 / 2)] at hexp
  rw [div_lt_iff₀ (Real.exp_pos W)] at hexp
  linarith [hexp]

/-- The extrapolation contradiction of BW §19 in abstract form: with `U` bounding `f` on `|z| = R` (from (16)/(18)), `V` bounding the `f_m(l)` (from (21)/(22)), `|F(s)| ≤ e^{-W}` (from (23)) and `|F(s)| ≤ |F(z)|e^Y` on the `C_l` (from (24)/(25)), the two conditions give `|𝒥|, |ℐ| < ½|f(s)/F(s)|`, contradicting (27) unless `f(s) = 0`. Uses `cauchy_blaschke27`, `bprod_circle`. -/
theorem extrap_core (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R η κ δ : ℝ) (hη : 0 < η)
    (hη' : η < 1 / 2) (Z : Finset ℤ) (hZ : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) + η < R) (Tp : ℕ) (s : ℂ)
    (hδ : 0 < δ) (hsR : ‖s‖ + δ ≤ R) (hκ : η < κ) (hsZ : ∀ l ∈ Z, κ ≤ ‖s - l‖)
    (U V W Y : ℝ)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ‖f s‖ * Real.exp U)
    (hV : ∀ l ∈ Z, ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ ‖f s‖ * Real.exp V)
    (hW : ‖∏ l ∈ Z, bfac R l s ^ (Tp + 1)‖ ≤ Real.exp (-W))
    (hY : ∀ l ∈ Z, ∀ z : ℂ, ‖z - l‖ = η →
      ‖∏ l' ∈ Z, bfac R l' s ^ (Tp + 1)‖ ≤ ‖∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)‖ * Real.exp Y)
    (h1 : Real.log (R / δ) + U - W < -Real.log 2)
    (h2 : Real.log ((Z.card : ℝ) * (Tp + 1)) + Real.log (η / (κ - η)) + V + Y < -Real.log 2) :
    f s = 0 := by
  have hR : 0 < R := by linarith [norm_nonneg s, hsR, hδ]
  have hsRlt : ‖s‖ < R := by linarith
  have hZR : ∀ l ∈ Z, ((|l| : ℤ) : ℝ) < R := fun l hl => by have := hZ l hl; linarith
  have hκη : 0 < κ - η := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hsl : ∀ l ∈ Z, s ≠ (l : ℂ) := fun l hl h => by
    have h1 : ‖s - (l:ℂ)‖ = 0 := by rw [h, sub_self, norm_zero]
    have h2 := hsZ l hl
    rw [h1] at h2
    linarith
  have hFsne : Fprod R Z Tp s ≠ 0 := Fprod_ne_zero hR hZR hsRlt hsl
  have hFspos : 0 < ‖Fprod R Z Tp s‖ := norm_pos_iff.mpr hFsne
  have hFsne' : (∏ l ∈ Z, bfac R l s ^ (Tp + 1)) ≠ 0 := hFsne
  have hWpro : ‖Fprod R Z Tp s‖ ≤ Real.exp (-W) := hW
  by_cases hfs : f s = 0
  · exact hfs
  · exfalso
    have hfspos : 0 < ‖f s‖ := norm_pos_iff.mpr hfs
    set IA : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0, R), f z / ((z - s) * ∏ l ∈ Z, bfac R l z ^ (Tp + 1))) with hIA
    set BJ : ℂ := ∑ l ∈ Z, ∑ m ∈ Finset.range (Tp + 1), taylorC f m l *
      ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((l : ℂ), η), (z - l) ^ m / ((z - s) * ∏ l' ∈ Z, bfac R l' z ^ (Tp + 1)))
      with hJB
    have hI : ‖IA‖ < (1/2) * ‖f s / Fprod R Z Tp s‖ := by
      have hle : ‖IA‖ ≤ R * (‖f s‖ * Real.exp U / δ) := by
        rw [hIA]
        exact norm_outer_le hR hδ hsR hZR hU
      have hexp1 : (R / δ) * Real.exp U < (1/2) * Real.exp W := expU_lt_half hR hδ h1
      have hc : ‖f s‖ * Real.exp W ≤ ‖f s / Fprod R Z Tp s‖ :=
        exp_W_mul_le hFspos hWpro
      have hb : R * (‖f s‖ * Real.exp U / δ) = ‖f s‖ * ((R / δ) * Real.exp U) := by
        field_simp
      have hnum : R * (‖f s‖ * Real.exp U / δ) < (1/2) * ‖f s / Fprod R Z Tp s‖ := by
        rw [hb]
        calc ‖f s‖ * ((R / δ) * Real.exp U) < ‖f s‖ * ((1/2) * Real.exp W) :=
              mul_lt_mul_of_pos_left hexp1 hfspos
          _ = (1/2) * (‖f s‖ * Real.exp W) := by ring
          _ ≤ (1/2) * ‖f s / Fprod R Z Tp s‖ := mul_le_mul_of_nonneg_left hc (by norm_num)
      exact lt_of_le_of_lt hle hnum
    have hJ : ‖BJ‖ < (1/2) * ‖f s / Fprod R Z Tp s‖ := by
      have hle : ‖BJ‖ ≤ ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y)) *
          (‖f s‖ / ‖Fprod R Z Tp s‖) := by
        rw [hJB]
        simpa only [Fprod] using
          (jsum_bound f R η κ hη hη1 hκ Z Tp s V Y hsZ hV hY hFsne')
      have hA : (Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y) < 1/2 :=
        expVY_lt_half hη hκ h2
      have hx : (0:ℝ) < ‖f s / Fprod R Z Tp s‖ := by
        rw [norm_div]; positivity
      calc ‖BJ‖ ≤ ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y)) *
              (‖f s‖ / ‖Fprod R Z Tp s‖) := hle
        _ = ((Z.card : ℝ) * (Tp + 1) * (η / (κ - η)) * Real.exp (V + Y)) *
              ‖f s / Fprod R Z Tp s‖ := by rw [norm_div]
        _ < (1/2) * ‖f s / Fprod R Z Tp s‖ := mul_lt_mul_of_pos_right hA hx
    have h27 := cauchy_blaschke27 f hf R η hη hη' Z hZ Tp s hsRlt (fun l hl => by
      have := hsZ l hl; linarith)
    have hcontra : ‖f s / Fprod R Z Tp s‖ < ‖f s / Fprod R Z Tp s‖ := by
      have hx : ‖f s / Fprod R Z Tp s‖ = ‖IA - BJ‖ := by
        have h0 : f s / Fprod R Z Tp s = f s / ∏ l ∈ Z, bfac R l s ^ (Tp + 1) := by rw [Fprod]
        rw [h0, ← h27, hIA, hJB]
      calc ‖f s / Fprod R Z Tp s‖ = ‖IA - BJ‖ := hx
        _ ≤ ‖IA‖ + ‖BJ‖ := norm_sub_le IA BJ
        _ < (1/2) * ‖f s / Fprod R Z Tp s‖ + (1/2) * ‖f s / Fprod R Z Tp s‖ := add_lt_add hI hJ
        _ = ‖f s / Fprod R Z Tp s‖ := by ring
    exact (lt_irrefl _) hcontra

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary definitions and evaluation algebra for BW (14) (`est14`). This module carries the
definitions (`estCoeff`, `estTorus`, `estSig`, ...) shared with the delegated pieces of the proof,
together with the purely formal rewriting of `f^{(J)}(z) - g^{(J)}(z)` as a sum of `g`-terms
times `(e^{δ_λ} - 1)`. -/

namespace Work.BW

open MvPolynomial

/-! ============ TEMPORARY placeholders (dev only; in the real file these are imports) ============ -/



/-! ### Evaluation algebra for `Q^{(J)}` (BW §14) -/

lemma eval_aeval_ptC {r : ℕ} (a c z : ℂ) (ℓ : Fin r → ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ z)
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) q) =
      Polynomial.aeval (a * z + c) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n b =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add, map_mul,
      MvPolynomial.algebraMap_apply, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ptC, Fin.cons_zero]

lemma ptC_succ {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (j : Fin r) :
    ptC ℓ z j.succ = Complex.exp (z * ℓ j) := by
  simp [ptC]

lemma eval_Qdesc {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ℓ : Fin r → ℂ) (z : ℂ) :
    MvPolynomial.eval (ptC ℓ z) (Qdesc φ b k L ι h D0 Dj p J μ t0 t) =
      ∑ lm : AuxIdx r h D0 Dj,
        (if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
          (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
              (ulcm h : ℂ) ^ t0) *
            Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
              (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) *
            ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0) := by
  rw [Qdesc, map_sum]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j
  · rw [if_pos hc, if_pos hc]
    simp only [map_mul, eval_C, eval_aeval_ptC, map_prod, map_pow, eval_X, ptC_succ]
  · rw [if_neg hc, if_neg hc, map_zero]

abbrev estCond {r : ℕ} (J : ℕ) (μ : Fin r → ℕ) {h D0 : ℕ} {Dj : Fin r → ℕ}
    (lm : AuxIdx r h D0 Dj) : Prop :=
  ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j

/-- The `λ`-dependent coefficient of the summand: `φ(p(λ))·Π(t)·u(h)^{t₀}·Θ(2^{-J}z+λ_{-1})`. -/
noncomputable def estCoeff {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (z : ℂ) (lm : AuxIdx r h D0 Dj) : ℂ :=
  (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
      (ulcm h : ℂ) ^ t0) *
    Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))

/-- The torus part `∏_j (e^{zℓ_j})^{λ_j/2^J}` of the summand. -/
noncomputable def estTorus {r : ℕ} (J : ℕ) (ℓ : Fin r → ℂ) (z : ℂ) (lam : Fin r → ℕ) : ℂ :=
  ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ (lam j / 2 ^ J)

/-- One summand of `f^{(J)}` (or of `g^{(J)}`, for the two choices of `ℓ`). -/
noncomputable def estGT {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ℓ : Fin r → ℂ) (z : ℂ) (lm : AuxIdx r h D0 Dj) : ℂ :=
  estCoeff φ b k L ι h D0 Dj p J t0 t z lm *
    estTorus J ℓ z (fun i => (lm.2.2 i : ℕ))

section Sums

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
  {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
  {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
  {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
  (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)

lemma acg_eq_sum (z : ℂ) :
    acg φ α b k L ι v σ p J μ t0 t z =
      ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if estCond J μ lm then
          estGT φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t
            (fun j => lamP φ α v L j) z lm
        else 0) := by
  classical
  rw [acg, QJ, fAt, eval_Qdesc]
  rfl

lemma acf_eq_sum (z : ℂ) :
    acf φ α b k L ι v σ p J μ t0 t z =
      ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if estCond J μ lm then
          estGT φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t
            (fun j => ellM φ α b k v L j) z lm
        else 0) := by
  classical
  rw [acf, QJ, fAt, eval_Qdesc]
  rfl

end Sums

lemma prod_exp_sub {r : ℕ} (a b : Fin r → ℂ) (n : Fin r → ℕ) :
    (∏ j, Complex.exp (a j) ^ (n j)) - (∏ j, Complex.exp (b j) ^ (n j)) =
      (∏ j, Complex.exp (b j) ^ (n j)) *
        (Complex.exp (∑ j, ((n j : ℂ) * (a j - b j))) - 1) := by
  have h1 : ∀ j : Fin r, Complex.exp (a j) ^ (n j) = Complex.exp ((n j : ℂ) * a j) :=
    fun j => (Complex.exp_nat_mul (a j) (n j)).symm
  have h2 : ∀ j : Fin r, Complex.exp (b j) ^ (n j) = Complex.exp ((n j : ℂ) * b j) :=
    fun j => (Complex.exp_nat_mul (b j) (n j)).symm
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_congr rfl (fun j _ => h2 j)]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  have hsum : (∑ j, (n j : ℂ) * b j) + (∑ j, (n j : ℂ) * (a j - b j))
      = ∑ j, (n j : ℂ) * a j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBC : Complex.exp (∑ j, (n j : ℂ) * a j)
      = Complex.exp (∑ j, (n j : ℂ) * b j) * Complex.exp (∑ j, (n j : ℂ) * (a j - b j)) := by
    rw [← Complex.exp_add, hsum]
  rw [hBC]
  ring

/-- The exponent by which the `f`-term differs from the `g`-term in one summand. -/
noncomputable def estSig {K : Type*} [Field K] {n r : ℕ} {h D0 : ℕ} {Dj : Fin r → ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (v : ℕ)
    (L : Fin r → Fin n → ℤ) (J : ℕ) (z : ℂ) (lm : AuxIdx r h D0 Dj) : ℂ :=
  ∑ j : Fin r,
    (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * (z * (ellM φ α b k v L j - lamP φ α v L j))

section Diff

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
  {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
  {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
  {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
  (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)

/-- `f^{(J)}(z) - g^{(J)}(z)` as a sum of `g`-terms times `(e^{δ_{λ}} - 1)`. -/
lemma acf_sub_acg_eq_sum (z : ℂ) :
    acf φ α b k L ι v σ p J μ t0 t z - acg φ α b k L ι v σ p J μ t0 t z =
      ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if estCond J μ lm then
          estCoeff φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t z lm *
            estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ)) *
            (Complex.exp (estSig φ α b k v L J z lm) - 1)
        else 0) := by
  classical
  rw [acf_eq_sum, acg_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : estCond J μ lm
  · rw [if_pos hc, if_pos hc, if_pos hc]
    simp only [estGT]
    rw [← mul_sub]
    have hT := prod_exp_sub (a := fun j => z * ellM φ α b k v L j)
      (b := fun j => z * lamP φ α v L j) (n := fun j => (lm.2.2 j : ℕ) / 2 ^ J)
    simp only [estTorus] at hT ⊢
    rw [hT]
    have hsum : (∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)
          * (z * ellM φ α b k v L j - z * lamP φ α v L j))
        = ∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)
          * (z * (ellM φ α b k v L j - lamP φ α v L j)) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    simp only [estSig]
    rw [hsum]
    ring
  · rw [if_neg hc, if_neg hc, if_neg hc]
    ring

end Diff

end Work.BW

end

/- SOURCE: Submission.Work.BW.sigma_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `sigma_ge`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- `σ_j ≥ h'(α'_j) ≥ 1/d` (BH and the definition of `hmod`); used for `D_j ≤ D/r` and the lower bound on `D`. -/
theorem sigma_ge {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (j : Fin r) : 1 / (dK K : ℝ) ≤ σ j := by
  -- `BH` gives `hmod (α'_j) (lamP …) ≤ σ_j`, and `hmod β ℓ = max (h(β)/d) (max (‖ℓ‖/d) (1/d))
  -- ≥ 1/d`.
  obtain ⟨-, -, -, -, -, hσ, -⟩ := H.hBH
  have h1 : 1 / (dK K : ℝ) ≤ hmod (α' j) (lamP φ α v L j) := by
    rw [hmod]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact le_trans h1 (hσ j)

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_D_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_D_lower`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- Lower bound for `D` from `σ_j ≥ 1/d`: `D ≥ 2 r^r 32^{r+1} d log(2rd)` (`≥ 363408` at `r = 2`, `d = 1`); also `D_j ≤ D/r`. -/
theorem num_D_lower {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    2 * (r : ℝ) ^ r * 32 ^ (r + 1) * d * Real.log (2 * r * d) ≤ pD r d σ ∧
      ∀ j, (pDj r d σ j : ℝ) ≤ pD r d σ / r :=
  ⟨pD_low hr hd σ hσ, fun j => pDj_le_r hr hd σ hσ j⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_arith_standing -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

namespace Work.BW

/-- Expansion of `X(n,d) = log C(n,d) − n log d − log(n+d)` into a sum of logarithms,
valid for `n, d ≥ 1`. -/
lemma Xbw_expansion (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Xbw n d = Real.log 18 + Real.log ((n + 1).factorial : ℝ)
      + ((n : ℝ) + 1) * Real.log (n : ℝ)
      + ((n : ℝ) + 2) * Real.log 32 + 2 * Real.log (d : ℝ)
      + Real.log (Real.log (2 * (n : ℝ) * (d : ℝ))) - Real.log ((n : ℝ) + (d : ℝ)) := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hn0 : (0:ℝ) < (n:ℝ) := lt_of_lt_of_le one_pos hn1
  have hd0 : (0:ℝ) < (d:ℝ) := lt_of_lt_of_le one_pos hd1
  have hL0 : (0:ℝ) < Real.log (2 * (n:ℝ) * (d:ℝ)) := by
    apply Real.log_pos; nlinarith
  rw [Xbw, BakerWustholz.C,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num : (32:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0)]
  push_cast
  ring

theorem bw_arith_standing (n d : ℕ) (H : ℝ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hH : Xbw n d ≤ H) :
    Real.exp 1 ≤ (60 * (d : ℝ) * Real.log (6 * (d : ℝ))) ^ n * (n.factorial : ℝ) ∧
    Real.log ((60 * (d : ℝ) * Real.log (6 * (d : ℝ))) ^ n * (n.factorial : ℝ)) < n * H := by
  have hn1 : 1 ≤ n := by omega
  have hN1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
  have hN2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hNpos : (0:ℝ) < (n:ℝ) := by linarith
  have hNnn : (0:ℝ) ≤ (n:ℝ) := le_of_lt hNpos
  have hD1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hDpos : (0:ℝ) < (d:ℝ) := by linarith
  have hlog6 : 0 < Real.log (6 * (d:ℝ)) := Real.log_pos (by nlinarith)
  have hlog2nd : 0 < Real.log (2 * (n:ℝ) * (d:ℝ)) := Real.log_pos (by nlinarith)
  have hlog6_1 : (1:ℝ) ≤ Real.log (6 * (d:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by nlinarith : (0:ℝ) < 6 * (d:ℝ))]
    linarith [Real.exp_one_lt_three, hD1]
  have hlogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hN1
  have hF1 : (1:ℝ) ≤ (n.factorial:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hlogF : 0 ≤ Real.log ((n.factorial:ℝ)) := Real.log_nonneg hF1
  have hG1 : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (n+1)))
  have hlogG : 0 ≤ Real.log (((n+1).factorial:ℝ)) := Real.log_nonneg hG1
  refine ⟨?_, ?_⟩
  · -- first conjunct
    have hc1 : (1:ℝ) ≤ 60 * (d:ℝ) * Real.log (6*(d:ℝ)) := by nlinarith
    have h60 : (60:ℝ) ≤ 60 * (d:ℝ) * Real.log (6*(d:ℝ)) := by nlinarith
    have hpow : (60:ℝ) ≤ (60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n := by
      have h1 : (60 * (d:ℝ) * Real.log (6*(d:ℝ)))^1 ≤ (60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n :=
        pow_le_pow_right₀ hc1 hn1
      rw [pow_one] at h1
      exact le_trans h60 h1
    have hge : (60:ℝ) ≤ (60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n * (n.factorial:ℝ) := by
      have h := mul_le_mul hpow hF1 (by norm_num : (0:ℝ) ≤ 1)
        (le_trans (by norm_num : (0:ℝ) ≤ 60) hpow)
      calc (60:ℝ) = 60 * 1 := by ring
        _ ≤ _ := h
    linarith [Real.exp_one_lt_three, hge]
  · -- second conjunct
    have hX := Xbw_expansion n d hn1 hd
    have hLHS : Real.log ((60 * (d:ℝ) * Real.log (6 * (d:ℝ)))^n * (n.factorial:ℝ))
        = (n:ℝ) * (Real.log 60 + Real.log (d:ℝ) + Real.log (Real.log (6*(d:ℝ))))
          + Real.log ((n.factorial:ℝ)) := by
      have h1 : Real.log ((60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n * (n.factorial:ℝ))
          = Real.log ((60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n) + Real.log ((n.factorial:ℝ)) :=
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n))
      have h2 : Real.log ((60 * (d:ℝ) * Real.log (6*(d:ℝ)))^n)
          = (n:ℝ) * Real.log (60 * (d:ℝ) * Real.log (6*(d:ℝ))) := Real.log_pow _ _
      have h3 : Real.log (60 * (d:ℝ) * Real.log (6*(d:ℝ)))
          = Real.log (60 * (d:ℝ)) + Real.log (Real.log (6*(d:ℝ))) :=
        Real.log_mul (by positivity) (ne_of_gt hlog6)
      have h4 : Real.log (60 * (d:ℝ)) = Real.log 60 + Real.log (d:ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hDpos)
      rw [h1, h2, h3, h4]
    have hkey : Real.log ((60 * (d:ℝ) * Real.log (6 * (d:ℝ)))^n * (n.factorial:ℝ))
        < (n:ℝ) * Xbw n d := by
      rw [hLHS, hX]
      -- numeric combination
      have h1 : -3*(n:ℝ) ≤ (n:ℝ) * (Real.log 18 - Real.log 60) := by
        have h1830 : -(3:ℝ) ≤ Real.log 18 - Real.log 60 := by
          have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < 60/18 by norm_num)
          have hdv : Real.log (60/18) = Real.log 60 - Real.log 18 :=
            Real.log_div (by norm_num) (by norm_num)
          linarith [hle, hdv]
        have := mul_le_mul_of_nonneg_left h1830 hNnn
        linarith [this]
      have h2 : 0 ≤ (n:ℝ) * Real.log ((n+1).factorial:ℝ) - Real.log ((n.factorial:ℝ)) := by
        have hsplit : Real.log ((n+1).factorial:ℝ)
            = Real.log ((n:ℝ)+1) + Real.log ((n.factorial:ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Real.log_mul (by positivity) (by positivity)]
        have hlogn1 : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
        nlinarith [hsplit, hlogn1, hlogF, hN1, hNnn]
      have h3 : 0 ≤ (n:ℝ) * (((n:ℝ)+1) * Real.log (n:ℝ)) := by
        have : 0 ≤ ((n:ℝ)+1) * Real.log (n:ℝ) := mul_nonneg (by linarith) hlogN
        exact mul_nonneg hNnn this
      have h4 : 3 * ((n:ℝ) * ((n:ℝ)+2)) ≤ (n:ℝ) * (((n:ℝ)+2) * Real.log 32) := by
        have h32 : (3:ℝ) ≤ Real.log 32 := by
          have h := Real.log_two_gt_d9
          rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
          push_cast
          linarith
        have hstep : ((n:ℝ)+2) * 3 ≤ ((n:ℝ)+2) * Real.log 32 :=
          mul_le_mul_of_nonneg_left h32 (by linarith)
        calc 3 * ((n:ℝ) * ((n:ℝ)+2)) = (n:ℝ) * (((n:ℝ)+2) * 3) := by ring
          _ ≤ (n:ℝ) * (((n:ℝ)+2) * Real.log 32) := mul_le_mul_of_nonneg_left hstep hNnn
      have h5 : -((n:ℝ)*(n:ℝ)) ≤ (n:ℝ) * (Real.log (d:ℝ) - Real.log ((n:ℝ)+(d:ℝ))) := by
        have harg : 0 < ((n:ℝ)+(d:ℝ))/(d:ℝ) := by positivity
        have hle := Real.log_le_sub_one_of_pos harg
        have hdiv : Real.log (((n:ℝ)+(d:ℝ))/(d:ℝ))
            = Real.log ((n:ℝ)+(d:ℝ)) - Real.log (d:ℝ) :=
          Real.log_div (by linarith) (ne_of_gt hDpos)
        have hratio : ((n:ℝ)+(d:ℝ))/(d:ℝ) - 1 ≤ (n:ℝ) := by
          rw [div_sub_one (ne_of_gt hDpos), div_le_iff₀ hDpos]
          nlinarith
        have hb : Real.log ((n:ℝ)+(d:ℝ)) - Real.log (d:ℝ) ≤ (n:ℝ) := by
          rw [← hdiv]; linarith
        have hc : -(n:ℝ) ≤ Real.log (d:ℝ) - Real.log ((n:ℝ)+(d:ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_left hc hNnn
        nlinarith [this]
      have h6 : -2 ≤ (n:ℝ) * (Real.log (Real.log (2*(n:ℝ)*(d:ℝ)))
            - Real.log (Real.log (6*(d:ℝ)))) := by
        rcases le_or_gt n 2 with hn2 | hn3
        · have hn_eq : n = 2 := by omega
          subst hn_eq
          have h42 : (6:ℝ) * (d:ℝ) ≤ (4 * (d:ℝ))^2 := by nlinarith
          have hy : 0 < Real.log (6*(d:ℝ)) := hlog6
          have hx4 : 0 < Real.log (4*(d:ℝ)) := Real.log_pos (by nlinarith)
          have hx : Real.log (6*(d:ℝ)) ≤ 2 * Real.log (4*(d:ℝ)) := by
            have h := Real.log_le_log (show (0:ℝ) < 6*(d:ℝ) by nlinarith) h42
            rw [show (4*(d:ℝ))^2 = (4*(d:ℝ))^(2:ℕ) from rfl, Real.log_pow] at h
            push_cast at h
            linarith [h]
          have hhalf : (1/2:ℝ) ≤ Real.log (4*(d:ℝ)) / Real.log (6*(d:ℝ)) := by
            rw [le_div_iff₀ hy]; linarith [hx]
          have hdiff : Real.log (Real.log (4*(d:ℝ))) - Real.log (Real.log (6*(d:ℝ)))
              = Real.log (Real.log (4*(d:ℝ)) / Real.log (6*(d:ℝ))) := by
            rw [Real.log_div (ne_of_gt hx4) (ne_of_gt hy)]
          have hloghalf : Real.log ((1:ℝ)/2) = -Real.log 2 := by
            rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
          have hfin : -(1:ℝ) ≤ Real.log (Real.log (4*(d:ℝ))) - Real.log (Real.log (6*(d:ℝ))) := by
            rw [hdiff]
            have h1 : Real.log ((1:ℝ)/2) ≤ Real.log (Real.log (4*(d:ℝ)) / Real.log (6*(d:ℝ))) :=
              Real.log_le_log (by norm_num) hhalf
            rw [hloghalf] at h1
            have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            linarith
          norm_num
          linarith [hfin]
        · have hn3R : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
          have hge : 6*(d:ℝ) ≤ 2*(n:ℝ)*(d:ℝ) := by nlinarith
          have hmono : Real.log (Real.log (6*(d:ℝ))) ≤ Real.log (Real.log (2*(n:ℝ)*(d:ℝ))) :=
            Real.log_le_log hlog6 (Real.log_le_log (by nlinarith) hge)
          nlinarith [hmono, hNnn]
      have h7 : (0:ℝ) < 2*((n:ℝ)*(n:ℝ)) + 3*(n:ℝ) - 2 := by nlinarith
      nlinarith [h1, h2, h3, h4, h5, h6, h7]
    calc Real.log ((60 * (d:ℝ) * Real.log (6 * (d:ℝ)))^n * (n.factorial:ℝ))
        < (n:ℝ) * Xbw n d := hkey
      _ ≤ (n:ℝ) * H := mul_le_mul_of_nonneg_left hH hNnn

end Work.BW

end

/- SOURCE: Submission.Work.BW.acH_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `acH_lower`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-! ### Numerical lemmas

Write `C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)` and
`X(n,d) = log C(n,d) − n log d − log(n+d)` (`Work.BW.Xbw`).  Expanding the logarithm
(`Xbw_expansion`) gives, for `n, d ≥ 1`,

`X(n,d) = log 18 + log((n+1)!) + (n+1) log n + (n+2) log 32 + 2 log d + log log(2nd) − log(n+d)`.
Since `n + d ≤ 2nd` and `log log(2nd) ≥ 0` this yields the basic lower bound
`X(n,d) ≥ log 9 + log((n+1)!) + n log n + (n+2) log 32`, from which `X(n,d) ≥ 19` and `X(n,d) ≥ 5n`
follow by elementary estimates on `log 2, log 6, log 9, log 32` (using `e < 2.72`).  The minimum is
`X(2,1) ≈ 19.85`, so the constant `19` is nearly sharp; the constant `5n` has slack `≈ 9.85`.
-/

/-- `Real.exp k ≤ M` from `2.72 ^ k ≤ M` (using `Real.exp 1 < 2.7182818286 < 2.72`). -/
private lemma bwLocal322_expNat_le_of_pow_le {k : ℕ} {M : ℝ} (h : (2.72 : ℝ) ^ k ≤ M) :
    Real.exp (k : ℝ) ≤ M := by
  calc Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [Real.exp_one_pow]
    _ ≤ (2.72 : ℝ) ^ k :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1))
          (by linarith [Real.exp_one_lt_d9]) k
    _ ≤ M := h

/-- `K ≤ log M` from `Real.exp K ≤ M`. -/
private lemma bwLocal322_le_log_of_exp_le {K M : ℝ} (hM : 0 < M) (h : Real.exp K ≤ M) :
    K ≤ Real.log M :=
  (Real.le_log_iff_exp_le hM).mpr h

/-- `k ≤ log M` from `2.72 ^ k ≤ M`. -/
private lemma bwLocal322_log_ge_of_pow_le {k : ℕ} {M : ℝ} (hM : 0 < M) (h : (2.72 : ℝ) ^ k ≤ M) :
    (k : ℝ) ≤ Real.log M :=
  bwLocal322_le_log_of_exp_le hM (bwLocal322_expNat_le_of_pow_le h)

private lemma bwLocal322_log9_ge_two : (2 : ℝ) ≤ Real.log 9 :=
  bwLocal322_log_ge_of_pow_le (k := 2) (M := 9) (by norm_num) (by norm_num)

private lemma bwLocal322_log6_ge_one : (1 : ℝ) ≤ Real.log 6 := by
  simpa using bwLocal322_log_ge_of_pow_le (k := 1) (M := 6) (by norm_num) (by norm_num)

private lemma bwLocal322_log32_ge_three : (3 : ℝ) ≤ Real.log 32 :=
  bwLocal322_log_ge_of_pow_le (k := 3) (M := 32) (by norm_num) (by norm_num)

private lemma bwLocal322_exp5_le_160 : Real.exp (5 : ℝ) ≤ 160 :=
  bwLocal322_expNat_le_of_pow_le (k := 5) (M := 160) (by norm_num)

/-- `19 ≤ log 9 + log 6 + 2 log 2 + 4 log 32`, since `9·6·4·32^4 = 226492416 > e^{19}`. -/
private lemma bwLocal322_log_19_sum :
    (19 : ℝ) ≤ Real.log 9 + Real.log 6 + 2 * Real.log 2 + 4 * Real.log 32 := by
  have hexp : Real.exp (19 : ℝ) ≤ 226492416 :=
    bwLocal322_expNat_le_of_pow_le (k := 19) (M := 226492416) (by norm_num)
  have hlog : (19 : ℝ) ≤ Real.log 226492416 := bwLocal322_le_log_of_exp_le (by norm_num) hexp
  have e1 : Real.log (9 * 6 : ℝ) = Real.log 9 + Real.log 6 :=
    Real.log_mul (by norm_num) (by norm_num)
  have e2 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := Real.log_pow 2 2
  have e3 : Real.log ((32 : ℝ) ^ 4) = 4 * Real.log 32 := Real.log_pow 32 4
  have e4 : Real.log (9 * 6 : ℝ) + Real.log ((2 : ℝ) ^ 2) + Real.log ((32 : ℝ) ^ 4)
      = Real.log 226492416 := by
    have hA : (9 * 6 : ℝ) * 2 ^ 2 * 32 ^ 4 = 226492416 := by norm_num
    rw [show Real.log (9 * 6 : ℝ) + Real.log ((2 : ℝ) ^ 2) + Real.log ((32 : ℝ) ^ 4)
          = Real.log (((9 * 6 : ℝ) * 2 ^ 2) * 32 ^ 4) by
        rw [← Real.log_mul (by norm_num) (by norm_num),
            ← Real.log_mul (by norm_num) (by norm_num)]]
    rw [hA]
  linarith

/-- `X(n,d) ≥ log 9 + log((n+1)!) + n log n + (n+2) log 32` for `n ≥ 2`, `d ≥ 1`. -/
private lemma bwLocal322_Xbw_lower_main {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    Real.log 9 + Real.log ((n + 1).factorial : ℝ) + (n : ℝ) * Real.log (n : ℝ)
      + ((n : ℝ) + 2) * Real.log 32 ≤ Xbw n d := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hlogd : (0 : ℝ) ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hloglog : (0 : ℝ) ≤ Real.log (Real.log (2 * (n : ℝ) * (d : ℝ))) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
    linarith [Real.exp_one_lt_three]
  have hnd : Real.log ((n : ℝ) + (d : ℝ))
      ≤ Real.log 2 + Real.log (n : ℝ) + Real.log (d : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) + (d : ℝ) := by linarith
    have h2 : (n : ℝ) + (d : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
    calc Real.log ((n : ℝ) + (d : ℝ)) ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
          Real.log_le_log h1 h2
      _ = Real.log 2 + Real.log (n : ℝ) + Real.log (d : ℝ) := by
            rw [Real.log_mul (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hnne)
                  (ne_of_gt hdpos),
                Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnne]
  have h18 : Real.log 18 = Real.log 9 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hmul : ((n : ℝ) + 1) * Real.log (n : ℝ)
      = (n : ℝ) * Real.log (n : ℝ) + Real.log (n : ℝ) := by ring
  rw [Xbw_expansion n d hn1 hd, h18, hmul]
  linarith [hnd, hlogd, hloglog]

/-- `X(n,d) ≥ 19` for `n ≥ 2`, `d ≥ 1`. -/
private lemma bwLocal322_Xbw_ge_19 {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) : (19 : ℝ) ≤ Xbw n d := by
  have hmain := bwLocal322_Xbw_lower_main hn hd
  have hfac : Real.log 6 ≤ Real.log ((n + 1).factorial : ℝ) := by
    apply Real.log_le_log (by norm_num)
    have h := Nat.factorial_le (m := 3) (n := n + 1) (by omega)
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3] at h
    exact_mod_cast h
  have hlog2n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hml : 2 * Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul h2n hlog2n h0 (by linarith)
  have hml3 : 4 * Real.log 32 ≤ ((n : ℝ) + 2) * Real.log 32 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    exact mul_le_mul_of_nonneg_right h4 (Real.log_nonneg (by norm_num))
  linarith [hmain, hfac, hml, hml3, bwLocal322_log_19_sum]

/-- `X(n,d) ≥ 5n` for `2 ≤ n ≤ 4`, `d ≥ 1`. -/
private lemma bwLocal322_Xbw_ge_5n_small {n d : ℕ} (hn : 2 ≤ n) (hn4 : n ≤ 4) (hd : 1 ≤ d) :
    (5 : ℝ) * n ≤ Xbw n d := by
  have hmain := bwLocal322_Xbw_lower_main hn hd
  have hn1 : 1 ≤ n := by omega
  have hnN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hnN4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
  have hlogn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg hnN
  have hnfer : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hnN0 hlogn
  have hfac : (1 : ℝ) ≤ Real.log ((n + 1).factorial : ℝ) := by
    have h6 : Real.log 6 ≤ Real.log ((n + 1).factorial : ℝ) := by
      apply Real.log_le_log (by norm_num)
      have h := Nat.factorial_le (m := 3) (n := n + 1) (by omega)
      have h3 : (3 : ℕ).factorial = 6 := by decide
      rw [h3] at h
      exact_mod_cast h
    linarith [bwLocal322_log6_ge_one]
  have h32n : ((n : ℝ) + 2) * 3 ≤ ((n : ℝ) + 2) * Real.log 32 :=
    mul_le_mul_of_nonneg_left bwLocal322_log32_ge_three (by linarith)
  linarith [hmain, bwLocal322_log9_ge_two, hfac, hnfer, h32n, hnN4, hnN]

/-- `X(n,d) ≥ 5n` for `n ≥ 5`, `d ≥ 1`. -/
private lemma bwLocal322_Xbw_ge_5n_large {n d : ℕ} (hn : 5 ≤ n) (hd : 1 ≤ d) :
    (5 : ℝ) * n ≤ Xbw n d := by
  have hn2 : 2 ≤ n := by omega
  have hmain := bwLocal322_Xbw_lower_main hn2 hd
  have h5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnN : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hnne : (n : ℝ) ≠ 0 := by linarith
  have hlog32n : (5 : ℝ) ≤ Real.log (32 * (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h160 : (160 : ℝ) ≤ 32 * (n : ℝ) := by linarith
    linarith [bwLocal322_exp5_le_160]
  have hnl : (5 : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log (32 * (n : ℝ)) := by
    rw [mul_comm (5 : ℝ) (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hlog32n hnN
  have hsplit : (n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 2) * Real.log 32
      = (n : ℝ) * Real.log (32 * (n : ℝ)) + 2 * Real.log 32 := by
    rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) hnne]
    ring
  have hfac : (1 : ℝ) ≤ Real.log ((n + 1).factorial : ℝ) := by
    have h6 : Real.log 6 ≤ Real.log ((n + 1).factorial : ℝ) := by
      apply Real.log_le_log (by norm_num)
      have h := Nat.factorial_le (m := 3) (n := n + 1) (by omega)
      have h3 : (3 : ℕ).factorial = 6 := by decide
      rw [h3] at h
      exact_mod_cast h
    linarith [bwLocal322_log6_ge_one]
  have h9 : (1 : ℝ) ≤ Real.log 9 := le_trans (by norm_num) bwLocal322_log9_ge_two
  have h32 : (1 : ℝ) ≤ Real.log 32 := le_trans (by norm_num) bwLocal322_log32_ge_three
  linarith [hmain, hnl, hsplit, hfac, h9, h32]

/-- `X(n,d) ≥ 5n` for `n ≥ 2`, `d ≥ 1`. -/
private lemma bwLocal322_Xbw_ge_5n {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) : (5 : ℝ) * n ≤ Xbw n d := by
  by_cases h5 : 5 ≤ n
  · exact bwLocal322_Xbw_ge_5n_large h5 hd
  · exact bwLocal322_Xbw_ge_5n_small hn (by omega) hd

/-- `1 ≤ dK K = [K : ℚ]`. -/
private lemma bwLocal322_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
  have : 0 < dK K := hpos
  omega

/-- BW §13 and §17: `h ≥ 19` (from `h'(L) ≥ X(2,1) = log C(2,1) − log 3 > 19`) and `h ≥ (2n+1)(1+log n) ≥ 5n` (from `h'(L) ≥ X(n,d)` of §5 and `k! ≥ k^k e^{-k+1}`). Checked numerically: `⌊X(n,d)⌋ ≥ max(19, 5n)` with equality at `n = 2, d = 1`. -/
theorem acH_lower {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) :
    19 ≤ acH K b v ∧ 5 * n ≤ acH K b v := by
  obtain ⟨hn2, -, -, -, -, -, hXbw, -, -⟩ := H.hst
  have hd1 : 1 ≤ dK K := bwLocal322_one_le_dK K
  have h19 : (19 : ℝ) ≤ hL b (dK K) := le_trans (bwLocal322_Xbw_ge_19 hn2 hd1) hXbw
  have h5n : (5 : ℝ) * n ≤ hL b (dK K) := le_trans (bwLocal322_Xbw_ge_5n hn2 hd1) hXbw
  have hv : (0 : ℝ) ≤ (v : ℝ) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  constructor
  · show 19 ≤ ⌊hL b (dK K) + (v : ℝ) * Real.log 2⌋₊
    exact Nat.le_floor (by push_cast; linarith)
  · show 5 * n ≤ ⌊hL b (dK K) + (v : ℝ) * Real.log 2⌋₊
    refine Nat.le_floor ?_
    push_cast
    linarith

end Work.BW

end
