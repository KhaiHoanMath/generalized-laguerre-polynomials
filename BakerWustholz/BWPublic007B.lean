/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic007A
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.log_prod_Delta_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# BW §12: the `Π`-factor estimate, logarithmic form

`Delta z k = (z+1)⋯(z+k)/k!` is BW's `Δ(z;k)`. The §12 product estimate is

  `∏_i |Δ(x_i; t_i)| ≤ e^{T'} (1 + (∑_i |x_i|)/T')^{T'}`,  `T' = ∑_i t_i`,

which gives the logarithmic form stated below. Each factor is bounded by
`(e (1 + |x_i|/t_i))^{t_i}` (from `k! ≥ k^k e^{-k}`), and then weighted AM–GM finishes.
-/

namespace Work.BW

/-- Weighted AM–GM consequence used in the §12 `Π`-factor estimate: for nonnegative `x` and
natural weights `t` with `T = ∑ i, t i > 0`,
`∏_i (1 + x_i / t_i)^{t_i} ≤ (1 + (∑_i x_i)/T)^T`.
Zero weights are harmless: with the Lean convention `x/0 = 0` the corresponding factor is
`1^0 = 1` and contributes nothing to either side. -/
lemma prod_one_add_div_pow_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hT : 0 < ∑ i, t i) :
    ∏ i, (1 + x i / (t i : ℝ)) ^ (t i) ≤
      (1 + (∑ i, x i) / ((∑ i, t i : ℕ) : ℝ)) ^ (∑ i, t i) := by
  have hKpos : (0 : ℝ) < ((∑ i, t i : ℕ) : ℝ) := by exact_mod_cast hT
  have hfac : ∀ i, 0 ≤ 1 + x i / (t i : ℝ) := by
    intro i
    have h1 : 0 ≤ x i / (t i : ℝ) := div_nonneg (hx i) (Nat.cast_nonneg _)
    linarith
  have ham := geom_mean_nat_le_arith_mean Finset.univ t (fun i => 1 + x i / (t i : ℝ))
    (fun i _ => hfac i) hT
  have hnum_nn : 0 ≤ ∑ i, (t i : ℝ) * (1 + x i / (t i : ℝ)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hfac i)
  have hnum : (∑ i, (t i : ℝ) * (1 + x i / (t i : ℝ))) ≤ ((∑ i, t i : ℕ) : ℝ) + ∑ i, x i := by
    calc (∑ i, (t i : ℝ) * (1 + x i / (t i : ℝ)))
        ≤ ∑ i, ((t i : ℝ) + x i) :=
          Finset.sum_le_sum (fun i _ => mul_one_add_div_le (t i) (x i) (hx i))
      _ = ((∑ i, t i : ℕ) : ℝ) + ∑ i, x i := by
          rw [Finset.sum_add_distrib]; push_cast; rfl
  calc ∏ i, (1 + x i / (t i : ℝ)) ^ (t i)
      ≤ ((∑ i, (t i : ℝ) * (1 + x i / (t i : ℝ))) / ((∑ i, t i : ℕ) : ℝ)) ^ (∑ i, t i) := ham
    _ ≤ ((((∑ i, t i : ℕ) : ℝ) + ∑ i, x i) / ((∑ i, t i : ℕ) : ℝ)) ^ (∑ i, t i) := by
        apply pow_le_pow_left₀
        · exact div_nonneg hnum_nn hKpos.le
        · exact div_le_div_of_nonneg_right hnum hKpos.le
    _ = (1 + (∑ i, x i) / ((∑ i, t i : ℕ) : ℝ)) ^ (∑ i, t i) := by
        rw [add_div, div_self hKpos.ne']

/-- Distributing the constant `e = Real.exp 1` out of a power-product: for `y : ι → ℝ` and
`t : ι → ℕ`, `∏_i (e · y_i)^{t_i} = e^{∑_i t_i} · ∏_i y_i^{t_i}`. Used to pull the per-factor
exponential bound `|Δ(z;k)| ≤ (e(1+|z|/k))^k` out of a product. -/
lemma prod_exp_one_mul_pow {ι : Type*} [Fintype ι] (y : ι → ℝ) (t : ι → ℕ) :
    ∏ i, (Real.exp 1 * y i) ^ (t i) =
      Real.exp (∑ i, (t i : ℝ)) * ∏ i, y i ^ (t i) := by
  have h1 : ∏ i, Real.exp 1 ^ (t i) = Real.exp (∑ i, (t i : ℝ)) := by
    calc ∏ i, Real.exp 1 ^ (t i)
        = ∏ i, Real.exp ((t i : ℕ) : ℝ) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [← Real.exp_nat_mul]
          simp
      _ = Real.exp (∑ i, (t i : ℝ)) := by simp only [← Real.exp_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, h1]

/-- The right-hand side of the §12 `Π`-factor estimate is nonnegative: for `T, S ≥ 0`,
`0 ≤ T * (1 + log (1 + S/T))`. For `T = 0` this is `0 = 0`; for `T > 0` we have `S/T ≥ 0`, hence
`log (1 + S/T) ≥ 0`. -/
lemma mul_one_add_log_one_add_div_nonneg (T S : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) :
    0 ≤ T * (1 + Real.log (1 + S / T)) := by
  rcases eq_or_lt_of_le hT with h | h
  · subst h; simp
  · apply mul_nonneg h.le
    have h1 : (1 : ℝ) ≤ 1 + S / T := by
      have : 0 ≤ S / T := div_nonneg hS h.le
      linarith
    have := Real.log_nonneg h1
    linarith

/-- BW §12: the `Π`-factor estimate. For complex `x_i` and naturals `t_i` with `T' = ∑ t_i`, `|∏_i Δ(x_i; t_i)| ≤ e^{T'}(1 + (∑|x_i|)/T')^{T'}`; logarithmic form as below. Per factor use `|Δ(x;t)| ≤ (e(1+|x|/t))^t` (`k! ≥ k^k e^{-k+1}`) and weighted AM-GM. -/
theorem log_prod_Delta_le {ι : Type*} [Fintype ι] (x : ι → ℂ) (t : ι → ℕ) :
    Real.log ‖∏ i, Delta (x i) (t i)‖ ≤
      (∑ i, (t i : ℝ)) * (1 + Real.log (1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ)))) := by
  have hTcast : ((∑ i, t i : ℕ) : ℝ) = ∑ i, (t i : ℝ) := by push_cast; rfl
  have hSnn : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  by_cases hT0 : ∑ i, t i = 0
  · have hall : ∀ i, t i = 0 := by
      intro i
      have hle : t i ≤ ∑ j, t j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hprod1 : ∏ i, Delta (x i) (t i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [hall i]
      simp [Delta, deltaPoly]
    have hsum0 : (∑ i, (t i : ℝ)) = 0 := by rw [← hTcast, hT0]; norm_num
    simp [hprod1, hsum0]
  · have hTnat : 0 < ∑ i, t i := Nat.pos_of_ne_zero hT0
    have hTposR : 0 < ∑ i, (t i : ℝ) := by rw [← hTcast]; exact_mod_cast hTnat
    have hbase_pos : 0 < 1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ)) := by
      have : 0 ≤ (∑ i, ‖x i‖) / (∑ i, (t i : ℝ)) := div_nonneg hSnn hTposR.le
      linarith
    have hprod_le : ‖∏ i, Delta (x i) (t i)‖ ≤
        Real.exp (∑ i, (t i : ℝ)) *
          (1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ))) ^ (∑ i, t i) := by
      rw [norm_prod]
      calc ∏ i, ‖Delta (x i) (t i)‖
          ≤ ∏ i, (Real.exp 1 * (1 + ‖x i‖ / (t i : ℝ))) ^ (t i) :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _)
              (fun i _ => norm_Delta_le (x i) (t i))
        _ = Real.exp (∑ i, (t i : ℝ)) * ∏ i, (1 + ‖x i‖ / (t i : ℝ)) ^ (t i) :=
            prod_exp_one_mul_pow (fun i => 1 + ‖x i‖ / (t i : ℝ)) t
        _ ≤ Real.exp (∑ i, (t i : ℝ)) *
              (1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ))) ^ (∑ i, t i) := by
            have h := prod_one_add_div_pow_le (fun i => ‖x i‖) t
              (fun i => norm_nonneg _) hTnat
            rw [hTcast] at h
            exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    rcases eq_or_lt_of_le (norm_nonneg (∏ i, Delta (x i) (t i))) with hN0 | hNpos
    · have hN : ‖∏ i, Delta (x i) (t i)‖ = 0 := hN0.symm
      rw [hN, Real.log_zero]
      exact mul_one_add_log_one_add_div_nonneg _ _ hTposR.le hSnn
    · have hlog := Real.log_le_log hNpos hprod_le
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hbase_pos.ne'), Real.log_exp,
        Real.log_pow] at hlog
      rw [hTcast] at hlog
      calc Real.log ‖∏ i, Delta (x i) (t i)‖
          ≤ (∑ i, (t i : ℝ)) +
              (∑ i, (t i : ℝ)) * Real.log (1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ))) := hlog
        _ = (∑ i, (t i : ℝ)) *
              (1 + Real.log (1 + (∑ i, ‖x i‖) / (∑ i, (t i : ℝ)))) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_gamInt_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- BW §13: the argument `γ_m(λ) = ∑_i (b_k L_{i,ιm} − b_{ιm} L_{i,k}) λ_i` of the `Δ`-factor is bounded by `Λ = (r-1)·2e·e^{h}·D`. Sum the per-term bound `gamInt_abs_le` over `Fin (r-1)`; `e^{h'(L)}2^v ≤ e·e^{h}` because `h = ⌊h'(L) + v log 2⌋`. -/
theorem sum_gamInt_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ∑ m : Fin (r - 1), |(gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ)) : ℝ)|
      ≤ gamBound K b v σ := by
  have hr2 : 2 ≤ r := H.hr
  obtain ⟨-, -, -, -, hσpos, -, -, -⟩ := H.hBH
  -- `D = pD r d σ ≥ 0`: every factor is nonnegative (`d = [K:ℚ] ≥ 1`, `σ_j > 0`, `r ≥ 2`).
  have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by
    have h := Module.finrank_pos (R := ℚ) (M := K)
    have h1 : 0 < dK K := by simpa [dK] using h
    exact_mod_cast h1
  have hDnn : 0 ≤ pD r (dK K) σ := by
    rw [pD]
    have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hlog : 0 ≤ Real.log (2 * (r:ℝ) * (dK K:ℝ)) := by
      apply Real.log_nonneg
      nlinarith
    have hprod : 0 ≤ ∏ j, σ j := Finset.prod_nonneg fun j _ => le_of_lt (hσpos j)
    have h2 : (0:ℝ) ≤ (r:ℝ)^r := pow_nonneg (by linarith) r
    have h3 : (0:ℝ) ≤ (32 * (dK K:ℝ))^(r+1) := pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) h3) hlog) hprod
  -- Per-term bound from `gamInt_abs_le`.
  have hterm : ∀ m : Fin (r - 1),
      |(gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ)) : ℝ)|
        ≤ 2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ :=
    fun m => gamInt_abs_le φ α b k v c L α' σ H.hBH ι m lm.2.2
  -- Sum the `r - 1` identical bounds.
  have hsum : ∑ m : Fin (r - 1), |(gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ)) : ℝ)|
      ≤ ((r:ℝ) - 1) * (2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ) := by
    calc ∑ m : Fin (r - 1), |(gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ)) : ℝ)|
        ≤ ∑ _m : Fin (r - 1), (2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ) :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = ((r:ℝ) - 1) * (2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ r)]
          norm_num
  -- `h'(L) + v log 2 < h + 1` with `h = ⌊h'(L) + v log 2⌋`.
  have hfloor : hL b (dK K) + (v:ℝ) * Real.log 2 < (acH K b v : ℝ) + 1 := by
    rw [show acH K b v = ph (hL b (dK K)) v from rfl, ph]
    exact Nat.lt_floor_add_one _
  have hExpStep : Real.exp (hL b (dK K)) * (2:ℝ)^v ≤ Real.exp 1 * Real.exp (acH K b v : ℝ) := by
    have h2v : (2:ℝ)^v = Real.exp ((v:ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    calc Real.exp (hL b (dK K)) * (2:ℝ)^v
        = Real.exp (hL b (dK K) + (v:ℝ) * Real.log 2) := by
          rw [h2v, ← Real.exp_add]
      _ ≤ Real.exp ((acH K b v : ℝ) + 1) := Real.exp_le_exp.mpr (le_of_lt hfloor)
      _ = Real.exp 1 * Real.exp (acH K b v : ℝ) := by rw [Real.exp_add, mul_comm]
  have hXY : 2 * Real.exp (hL b (dK K)) * (2:ℝ)^v
      ≤ 2 * Real.exp 1 * Real.exp (acH K b v : ℝ) := by
    calc 2 * Real.exp (hL b (dK K)) * (2:ℝ)^v
        = 2 * (Real.exp (hL b (dK K)) * (2:ℝ)^v) := mul_assoc 2 _ _
      _ ≤ 2 * (Real.exp 1 * Real.exp (acH K b v : ℝ)) :=
          mul_le_mul_of_nonneg_left hExpStep (by norm_num)
      _ = 2 * Real.exp 1 * Real.exp (acH K b v : ℝ) := (mul_assoc 2 _ _).symm
  have hmain : 2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ
      ≤ 2 * Real.exp 1 * Real.exp (acH K b v : ℝ) * pD r (dK K) σ :=
    mul_le_mul_of_nonneg_right hXY hDnn
  have ha : 0 ≤ (r:ℝ) - 1 := by
    have h2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr2
    linarith
  calc ∑ m : Fin (r - 1), |(gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ)) : ℝ)|
      ≤ ((r:ℝ) - 1) * (2 * Real.exp (hL b (dK K)) * (2:ℝ)^v * pD r (dK K) σ) := hsum
    _ ≤ ((r:ℝ) - 1) * (2 * Real.exp 1 * Real.exp (acH K b v : ℝ) * pD r (dK K) σ) :=
        mul_le_mul_of_nonneg_left hmain ha
    _ = gamBound K b v σ := by
        simp only [gamBound, acD]
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_pi_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Casting `piRat` to `ℂ` gives the product of the `Δ`-factors at the complex arguments
`γ_m(λ) = gam b k L (ι m) λ`, `λ_j = (lm.2.2 j : ℕ)`. -/
lemma piRat_cast_complex {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (t : Fin (r - 1) → ℕ)
    (lm : AuxIdx r h D0 Dj) :
    ((piRat b k L ι h D0 Dj t lm : ℚ) : ℂ) =
      ∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) := by
  rw [piRat, Rat.cast_prod]
  exact Finset.prod_congr rfl fun m _ => by
    rw [← Delta_eq_deltaRat, gamInt_cast]

/-- At an arbitrary infinite place `w`, the absolute value of `piRat` is the complex norm of the
corresponding product of `Δ`-factors: `w ((q : ℚ) : K) = ‖(q : ℂ)‖` for rational `q`. -/
lemma infinitePlace_piRat {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj)
    (w : NumberField.InfinitePlace K) :
    w (((piRat b k L ι h D0 Dj t lm : ℚ) : K)) =
      ‖∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖ := by
  rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.apply, map_ratCast,
    piRat_cast_complex]

/-- `∑_m ‖gam b k L (ι m) λ‖ ≤ gamBound K b v σ` under the hypotheses: `sum_gamInt_le` with
`‖gam …‖ = |gamInt …|`. -/
lemma sum_norm_gam_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖ ≤ gamBound K b v σ := by
  simpa only [Complex.norm_intCast, ← gamInt_cast] using sum_gamInt_le H lm

/-- The `Π`-factor of `coefPart` at an (arbitrary) infinite place `w`: `log |Π(t)|_w ≤ T'·(1 + log(1 + Λ/T'))` with `T' = ∑_m t_m` and `Λ = gamBound K b v σ`. Since `w ((q : ℚ) : K) = ‖q‖` for `q : ℚ` (`InfinitePlace.map_ratCast`) and `‖(q : ℂ)‖ = ‖q‖` (`Complex.norm_ratCast`), this is `Work.BW.log_prod_Delta_le` applied to `x m = gam b k L (ι m) λ` together with `Work.BW.sum_gamInt_le` (`∑_m ‖gam …‖ = ∑_m |gamInt …| ≤ Λ`) and monotonicity of `log`. For `T' = 0` both sides vanish. -/
theorem est15_pi_bound {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (t : Fin (r - 1) → ℕ)
    (w : NumberField.InfinitePlace K)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    Real.log (w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K)))
      ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)) := by
  have hw := infinitePlace_piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm w
  have hS := sum_norm_gam_le (K := K) (b := b) (v := v) (σ := σ) H lm
  have hmain := log_prod_Delta_le
    (fun m : Fin (r - 1) => gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) t
  rw [hw]
  have hTnn : 0 ≤ estTp t :=
    Finset.sum_nonneg fun m _ => Nat.cast_nonneg _
  have hSnn : 0 ≤ ∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖ :=
    Finset.sum_nonneg fun m _ => norm_nonneg _
  rcases eq_or_lt_of_le hTnn with hT0 | hTpos
  · rw [show estTp t = 0 from hT0.symm, zero_mul]
    rw [show (∑ m : Fin (r - 1), (t m : ℝ)) = 0 from hT0.symm] at hmain
    simpa using hmain
  · have h1 : 1 + (∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖) / estTp t
        ≤ 1 + gamBound K b v σ / estTp t := by
      have h := div_le_div_of_nonneg_right hS hTpos.le
      linarith
    have h2 : Real.log (1 + (∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖) / estTp t)
        ≤ Real.log (1 + gamBound K b v σ / estTp t) := by
      apply Real.log_le_log
      · have : 0 ≤ (∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖) / estTp t :=
          div_nonneg hSnn hTpos.le
        linarith
      · exact h1
    calc Real.log ‖∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖
        ≤ estTp t * (1 + Real.log (1 + (∑ m : Fin (r - 1), ‖gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))‖) / estTp t)) := by
          simpa only [estTp] using hmain
      _ ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)) :=
          mul_le_mul_of_nonneg_left (by linarith) hTpos.le

end Work.BW

end

/- SOURCE: Submission.Work.BW.thetaRatQ_log_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # BW §13: the `log`-form estimate for `Θ(x;k,l,m)` at a rational point

Given `est_Theta_yu`, `‖Θ(z;k,l,m)‖ ≤ (e(1 + ‖z‖/k))^{kl}`, we deduce the multiplicative
form of the same bound, in which the linear growth in `|x|` is absorbed into a freely chosen
`μ ≥ 1`:
`log|Θ(x;k,l,m)| ≤ kl·(1 + log μ + 1/μ) + l·|x|/μ`.
The only ingredients are `log(1+u) ≤ log μ + u/μ` (from `log v ≤ v - 1`) and the passage
`log((e(1+t/k))^{kl}) = kl·(1 + log(1+t/k))`. -/

namespace Work.BW

/-- `Θ` at a rational point is the cast to `ℂ` of `thetaRatQ`. -/
private lemma bwLocal367_thetaRatQ_cast (x : ℚ) (k l m : ℕ) :
    Theta (x : ℂ) k l m = ((thetaRatQ x k l m : ℚ) : ℂ) := by
  simp only [Theta, thetaRatQ]
  rw [show (x : ℂ) = (Algebra.ofId ℚ ℂ) x by simp]
  exact Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ) x _

/-- The elementary `μ`-inequality: `log (1+u) ≤ log μ + u/μ` for `u ≥ 0`, `μ ≥ 1`.
It follows from `log v ≤ v - 1` applied to `v = (1+u)/μ`, since `(1+u)/μ - 1 ≤ u/μ`. -/
private lemma bwLocal367_log_one_add_le_log_mu_add (u μ : ℝ) (hu : 0 ≤ u) (hμ : 1 ≤ μ) :
    Real.log (1 + u) ≤ Real.log μ + u / μ := by
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have h1 : (0 : ℝ) < (1 + u) / μ := by positivity
  have h2 : 1 / μ ≤ 1 := by
    rw [div_le_one hμpos]; exact hμ
  have h3 : (1 + u) / μ = 1 / μ + u / μ := by ring
  calc Real.log (1 + u)
      = Real.log ((1 + u) / μ * μ) := by rw [div_mul_cancel₀ _ (ne_of_gt hμpos)]
    _ = Real.log ((1 + u) / μ) + Real.log μ := Real.log_mul (ne_of_gt h1) (ne_of_gt hμpos)
    _ ≤ ((1 + u) / μ - 1) + Real.log μ := by
          have h := Real.log_le_sub_one_of_pos h1; linarith
    _ ≤ Real.log μ + u / μ := by rw [h3]; linarith

/-- BW §13 (Yu's `L1.6` plus the `μ`-trick): for `k ≥ 1`, rational `x` and `μ ≥ 1`, `log|Θ(x;k,l,m)| ≤ kl·(1 + log μ + 1/μ) + l·|x|/μ`, where `Θ(x;k,l,m) = thetaRatQ x k l m = aeval x (hasseDeriv m (deltaPoly k ^ l))`. Derive from `est_Theta_yu` (`‖Theta z k l m‖ ≤ (e(1+‖z‖/k))^{kl}`) via the elementary inequality `log(1+t) ≤ log μ + t/μ` for `t = |x|/k ≥ 0`, `μ ≥ 1`. -/
theorem thetaRatQ_log_le (k : ℕ) (hk : 1 ≤ k) (l m : ℕ) (x : ℚ) (μ : ℝ) (hμ : 1 ≤ μ) :
    Real.log ‖((thetaRatQ x k l m : ℚ) : ℂ)‖ ≤
      (k * l : ℝ) * (1 + Real.log μ + 1 / μ) + (l : ℝ) * |(x : ℝ)| / μ := by
  rw [← bwLocal367_thetaRatQ_cast x k l m]
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  rcases eq_or_lt_of_le (norm_nonneg (Theta (x : ℂ) k l m)) with h0 | hpos
  · -- `Θ = 0`: the logarithm vanishes and the right-hand side is nonnegative.
    rw [← h0, Real.log_zero]
    have hlμ : 0 ≤ Real.log μ := Real.log_nonneg hμ
    have h1 : 0 ≤ (k : ℝ) * l * (1 + Real.log μ + 1 / μ) := by positivity
    have h2 : 0 ≤ (l : ℝ) * |(x : ℝ)| / μ := by positivity
    linarith
  · -- take logarithms in `est_Theta_yu`
    have hb := est_Theta_yu (x : ℂ) k l m hk
    have hlog := Real.log_le_log hpos hb
    rw [Real.log_pow, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp] at hlog
    simp only [Nat.cast_mul] at hlog
    refine hlog.trans ?_
    have helem := bwLocal367_log_one_add_le_log_mu_add (‖(x : ℂ)‖ / (k : ℝ)) μ (by positivity) hμ
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith :
        1 + Real.log (1 + ‖(x : ℂ)‖ / (k : ℝ)) ≤
          1 + (Real.log μ + (‖(x : ℂ)‖ / (k : ℝ)) / μ)) (by positivity)) ?_
    have hkey : (k : ℝ) * l * ((‖(x : ℂ)‖ / (k : ℝ)) / μ) = (l : ℝ) * |(x : ℝ)| / μ := by
      have hkR : (k : ℝ) ≠ 0 := by positivity
      rw [Complex.norm_ratCast]
      field_simp
    calc (k : ℝ) * l * (1 + (Real.log μ + (‖(x : ℂ)‖ / (k : ℝ)) / μ))
        = (k : ℝ) * l * (1 + Real.log μ) + (l : ℝ) * |(x : ℝ)| / μ := by
          rw [mul_add, mul_add, hkey]; ring
      _ ≤ (k : ℝ) * l * (1 + Real.log μ) + (k : ℝ) * l / μ + (l : ℝ) * |(x : ℝ)| / μ := by
          have : (0 : ℝ) ≤ (k : ℝ) * l / μ := by positivity
          linarith
      _ = (k : ℝ) * l * (1 + Real.log μ + 1 / μ) + (l : ℝ) * |(x : ℝ)| / μ := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_infinitePlace_zpow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Basic real inequality: for `y ≥ 0`, `log (y ^ N) ≤ N * log⁺ y`. -/
private lemma bwLocal368_log_pow_le_nat_mul_posLog (y : ℝ) (N : ℕ) :
    Real.log (y ^ N) ≤ (N : ℝ) * Real.posLog y := by
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by rw [Real.posLog_apply]; exact le_max_right _ _)
    (Nat.cast_nonneg N)

theorem log_infinitePlace_zpow_le {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (a : K) (s : ℤ) (q : ℕ) :
    Real.log (w (a ^ (s * (q : ℤ)))) ≤ ((|s| : ℝ) * q) * Real.posLog (w (estBeta s a)) := by
  rcases lt_or_ge s 0 with hs | hs
  · -- `s < 0`: `estBeta s a = a⁻¹`, exponent `s * q ≤ 0`
    rw [estBeta, if_neg (not_le.mpr hs),
      abs_of_neg (show (s : ℝ) < 0 by exact_mod_cast hs)]
    have hspos : (0 : ℤ) ≤ -s := by omega
    have hm : ((-s).toNat : ℤ) = -s := Int.toNat_of_nonneg hspos
    have hN : (((-s).toNat * q : ℕ) : ℝ) = |(s : ℝ)| * q := by
      rw [Nat.cast_mul, abs_of_neg (show (s : ℝ) < 0 by exact_mod_cast hs)]
      congr 1
      exact_mod_cast hm
    have hbase : a ^ (s * (q : ℤ)) = (a⁻¹) ^ ((((-s).toNat * q : ℕ)) : ℤ) := by
      have h : ((((-s).toNat * q : ℕ)) : ℤ) = -(s * (q : ℤ)) := by
        rw [Nat.cast_mul, hm]; ring
      rw [h, inv_zpow', neg_neg]
    rw [hbase, zpow_natCast, map_pow w]
    refine (bwLocal368_log_pow_le_nat_mul_posLog (w a⁻¹) ((-s).toNat * q)).trans (le_of_eq ?_)
    rw [hN, abs_of_neg (show (s : ℝ) < 0 by exact_mod_cast hs)]
  · -- `0 ≤ s`: `estBeta s a = a`, exponent `s * q ≥ 0`
    rw [estBeta, if_pos hs, abs_of_nonneg (show (0 : ℝ) ≤ s by exact_mod_cast hs)]
    have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
    have hexp : s * (q : ℤ) = ((s.toNat * q : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hs']
    have hN : ((s.toNat * q : ℕ) : ℝ) = |(s : ℝ)| * q := by
      rw [Nat.cast_mul, abs_of_nonneg (show (0 : ℝ) ≤ s by exact_mod_cast hs)]
      congr 1
      exact_mod_cast hs'
    rw [hexp, zpow_natCast, map_pow w]
    refine (bwLocal368_log_pow_le_nat_mul_posLog (w a) (s.toNat * q)).trans (le_of_eq ?_)
    rw [hN, abs_of_nonneg (show (0 : ℝ) ≤ s by exact_mod_cast hs)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.estPi_bound_nonneg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Under the standing hypotheses of BW §11 (`ACHyp`), the parameters satisfy `2 ≤ r` and
`0 < σ j`, whence `D = pD r d σ > 0` and `Λ = gamBound K b v σ ≥ 0`. Since `T' = estTp t ≥ 0`,
the `Π`-factor bound `T'(1 + log(1 + Λ/T'))` is nonnegative: for `T' = 0` it vanishes, and for
`T' > 0` one has `Λ/T' ≥ 0`, so `1 + Λ/T' ≥ 1` and `log(1 + Λ/T') ≥ 0`. -/
theorem estPi_bound_nonneg {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (t : Fin (r - 1) → ℕ) :
    0 ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)) := by
  -- σ is positive at every place (component of `BH`)
  have hσ : ∀ j, 0 < σ j := by
    have h := H.hBH; simp only [BH] at h; exact h.2.2.2.2.1
  -- `d = [K:ℚ] ≥ 1`
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by
    have h : 1 ≤ dK K := Module.finrank_pos
    exact_mod_cast h
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast H.hr
  have hd0 : (0 : ℝ) < (dK K : ℝ) := by linarith
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  -- `log (2 r d) > 0`
  have hlogD : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    apply Real.log_pos
    nlinarith [hr2, hd1]
  have hprod : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσ j)
  -- `D = pD r d σ > 0` and `Λ = gamBound K b v σ ≥ 0`
  have hDpos : 0 < acD K σ := by
    rw [acD, pD]
    positivity
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hgam : 0 ≤ gamBound K b v σ := by
    rw [gamBound]; positivity
  -- `T' = estTp t ≥ 0`
  have hT : 0 ≤ estTp t := Finset.sum_nonneg fun m _ => by positivity
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · -- `T' = 0`: the product vanishes
    rw [← hT0]; simp
  · -- `T' > 0`: the logarithm is nonnegative
    have hdiv : 0 ≤ gamBound K b v σ / estTp t := div_nonneg hgam hTpos.le
    have h1 : 1 ≤ 1 + gamBound K b v σ / estTp t := by linarith
    have hlog : 0 ≤ Real.log (1 + gamBound K b v σ / estTp t) := Real.log_nonneg h1
    exact mul_nonneg hTpos.le (by linarith)

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_coefKJ_infl -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# BW (15) at descent level `J`: the Archimedean (`estCi`/`estMon`) inflation of `coefKJ`

This file bounds `log |coefKJ … λ|_w` at an *infinite* place `w` by the `w`-independent
`Π`/`u`/`Θ` contribution `estCi` plus the explicit `α'`-monomial contribution `estMon`.

Since `coefKJ = (Π(λ):K) · u(h)^{t₀} · (Θ(λ):K) · ∏_j (α'_j)^{s⌊λ_j/2^J⌋}`, the whole content is
that `log` of a product is at most the sum of the bounds of the factors, *with nonnegative*
bounds (so that vanishing factors cause no trouble), together with
* the `Θ`-bound `thetaJ_infl_log_le` and
* the monomial bound `log_infinitePlace_zpow_le`.

-/


namespace Work.BW

open NumberField

/-- `log x ≤ log y` whenever `0 ≤ x`, `1 ≤ y` and `x ≤ y`.  (The `0 < x` case is
`Real.log_le_log`; the vanishing case is the trivial `0 ≤ log y`.) -/
lemma log_le_log_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    Real.log x ≤ Real.log y := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg hy
  · exact Real.log_le_log h hxy

/-- From `0 ≤ x` and `log x ≤ A` conclude `x ≤ exp A`. -/
lemma le_exp_of_log_le {x A : ℝ} (hx : 0 ≤ x) (h : Real.log x ≤ A) : x ≤ Real.exp A := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0] at h ⊢; exact le_of_lt (Real.exp_pos A)
  · rw [← Real.exp_log h0]; exact Real.exp_le_exp.mpr h

/-- Comparison of finite products of nonnegative reals (the `MulLeftMono`-instance is absent for
`ℝ`, so we do the induction by hand). -/
lemma prod_le_prod_real {ι : Type*} {x y : ι → ℝ} {s : Finset ι}
    (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, x i ≤ y i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∏ i ∈ s, x i ≤ ∏ i ∈ s, y i := by
  classical
  revert hx h hy
  induction s using Finset.induction with
  | empty => intro; simp
  | insert a s ha ih =>
    intro hx h hy
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi))
          (fun i hi => hy i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (hy a (Finset.mem_insert_self a s))

/-- `log |ab|_w ≤ A + B` from `log |a|_w ≤ A`, `log |b|_w ≤ B` and `0 ≤ A`, `0 ≤ B`.  The
nonnegativity of the bounds is exactly what makes this valid also when a factor vanishes. -/
lemma log_w_mul_le {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K) {a b : K} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : Real.log (w a) ≤ A) (hb : Real.log (w b) ≤ B) :
    Real.log (w (a * b)) ≤ A + B := by
  have hxa : w a ≤ Real.exp A := le_exp_of_log_le (w.1.nonneg a) ha
  have hxb : w b ≤ Real.exp B := le_exp_of_log_le (w.1.nonneg b) hb
  have hmul : w a * w b ≤ Real.exp (A + B) := by
    have h := mul_le_mul hxa hxb (w.1.nonneg b) (le_of_lt (Real.exp_pos A))
    rwa [← Real.exp_add] at h
  rw [show w (a * b) = w a * w b by simpa using AbsoluteValue.map_mul w.1 a b]
  have hthis := log_le_log_of_nonneg (mul_nonneg (w.1.nonneg a) (w.1.nonneg b))
    (Real.one_le_exp (by linarith)) hmul
  simpa only [InfinitePlace.coe_apply, Real.log_exp] using hthis

/-- The finite-product version of `log_w_mul_le`. -/
lemma log_w_fintype_prod_le {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    {ι : Type*} [Fintype ι] (f : ι → K) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hf : ∀ i, Real.log (w (f i)) ≤ B i) :
    Real.log (w (∏ i, f i)) ≤ ∑ i, B i := by
  have hprod : w (∏ i, f i) = ∏ i, w (f i) := by
    simpa using AbsoluteValue.map_prod w.1 f Finset.univ
  have hxy : ∏ i, w (f i) ≤ ∏ i, Real.exp (B i) :=
    prod_le_prod_real (fun i _ => w.1.nonneg (f i))
      (fun i _ => le_exp_of_log_le (w.1.nonneg (f i)) (hf i))
      (fun i _ => le_of_lt (Real.exp_pos (B i)))
  have hexp : (∏ i, Real.exp (B i)) = Real.exp (∑ i, B i) := by
    rw [Real.exp_sum]
  rw [hprod]
  have hthis := log_le_log_of_nonneg (Finset.prod_nonneg fun i _ => w.1.nonneg (f i))
    (Real.one_le_exp (Finset.sum_nonneg fun i _ => hB i)) (hxy.trans (le_of_eq hexp))
  simpa only [InfinitePlace.coe_apply, Real.log_exp] using hthis

/-- `1 ≤ u(k) = lcm(1,…,k)`. -/
lemma one_le_ulcm (k : ℕ) : 1 ≤ ulcm k := by
  have hne : ulcm k ≠ 0 := by
    rw [ulcm, Finset.lcm_ne_zero_iff]
    intro x _; omega
  omega

/-- `1 ≤ μ = 57 r d`. -/
lemma mu57_ge_one {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r) :
    1 ≤ mu57 K r := by
  have hd : 1 ≤ dK K := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    simp only [dK]
    omega
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  rw [mu57]
  nlinarith [hr2, hd1]

/-- `estMon` is always nonnegative. -/
lemma estMon_nonneg {K : Type*} [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ)
    (β : Fin r → K) (J : ℕ) (s : ℤ) (w : InfinitePlace K) :
    0 ≤ estMon K σ β J s w := by
  rw [estMon]
  apply mul_nonneg
  · refine div_nonneg ?_ (by positivity)
    rw [Int.cast_abs]
    exact abs_nonneg _
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg

theorem est15_coefKJ_infl {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (w : NumberField.InfinitePlace K)
    (hPi : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      Real.log (w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K)))
        ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)))
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    Real.log (w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
      ≤ estCi K b v σ J t0 t s + estMon K σ (fun j => estBeta s (α' j)) J s w := by
  classical
  -- ### nonnegativity of the four bound-pieces
  have hnPi : 0 ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)) :=
    estPi_bound_nonneg H t
  have hnU : 0 ≤ (t0 : ℝ) * Real.log (ulcm (acH K b v)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast one_le_ulcm _))
  have hnMu : 1 ≤ mu57 K r := mu57_ge_one H.hr
  have hmu_pos : 0 < mu57 K r := lt_of_lt_of_le zero_lt_one hnMu
  have hlogmu : 0 ≤ Real.log (mu57 K r) := Real.log_nonneg hnMu
  have hX : 0 ≤ 1 + Real.log (mu57 K r) + 1 / mu57 K r := by
    have := one_div_pos.mpr hmu_pos
    linarith
  have hnθ : 0 ≤ ((acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1)) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r)
        + ((((lm.2.1 : ℕ) : ℝ) + 1)) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| / mu57 K r := by
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hX
    · exact div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hmu_pos.le
  have hnMono : 0 ≤ estMon K σ (fun j => estBeta s (α' j)) J s w :=
    estMon_nonneg σ (fun j => estBeta s (α' j)) J s w
  -- ### bounds for the four factor groups
  have hA_le : Real.log (w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
        t lm : ℚ) : K))) ≤ estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)) :=
    hPi lm
  have hU0 : w (((ulcm (acH K b v) : ℚ) : K)) = (ulcm (acH K b v) : ℝ) := by
    rw [Rat.cast_natCast]
    exact InfinitePlace.map_natCast w _
  have hU_le : Real.log (w ((((ulcm (acH K b v) : ℚ) : K)) ^ t0))
      ≤ (t0 : ℝ) * Real.log (ulcm (acH K b v)) := by
    have hp : w ((((ulcm (acH K b v) : ℚ) : K)) ^ t0)
        = (w (((ulcm (acH K b v) : ℚ) : K))) ^ t0 := by
      simpa using map_pow w.1 (((ulcm (acH K b v) : ℚ) : K)) t0
    rw [hp, hU0, Real.log_pow]
  have hC_le : Real.log (w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
        J t0 s lm : ℚ) : K)))
      ≤ ((acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1)) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r)
        + ((((lm.2.1 : ℕ) : ℝ) + 1)) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| / mu57 K r := by
    -- `k = h ≥ 1` (`acH_lower`), the `w`-value is the complex norm of the rational `Θ`
    have hh1 : 1 ≤ acH K b v := by have := (acH_lower H).1; omega
    have hbridge : w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
          J t0 s lm : ℚ) : K))
        = ‖((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : ℂ)‖ := by
      rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.apply]
      congr 1
      exact map_ratCast w.embedding _
    rw [hbridge, thetaJ]
    have hmain := thetaRatQ_log_le (acH K b v) hh1 ((lm.2.1 : ℕ) + 1) t0
      ((s : ℚ) / (2 : ℚ) ^ J + ((lm.1 : ℕ) : ℚ)) (mu57 K r) hnMu
    have hl : ((((lm.2.1 : ℕ) + 1 : ℕ)) : ℝ) = ((lm.2.1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hx : ((((s : ℚ) / (2 : ℚ) ^ J + ((lm.1 : ℕ) : ℚ) : ℚ)) : ℝ)
        = (s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ) := by push_cast; ring
    rw [hl, hx] at hmain
    exact hmain
  have hD_le : Real.log (w (∏ j : Fin r, (α' j) ^ (s * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℤ))))
      ≤ estMon K σ (fun j => estBeta s (α' j)) J s w := by
    rw [estMon, Finset.mul_sum]
    refine log_w_fintype_prod_le w
      (fun j : Fin r => (α' j) ^ (s * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℤ)))
      (fun j : Fin r => ((|s| : ℤ) : ℝ) / 2 ^ J *
        ((pDj r (dK K) σ j : ℝ) * Real.posLog (w (estBeta s (α' j))))) ?_ ?_
    · intro j
      refine mul_nonneg (div_nonneg ?_ (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      rw [Int.cast_abs]
      exact abs_nonneg _
    · intro j
      have hb := log_infinitePlace_zpow_le w (α' j) s ((lm.2.2 j : ℕ) / 2 ^ J)
      have hle : (lm.2.2 j : ℕ) ≤ pDj r (dK K) σ j := Nat.lt_succ_iff.mp (lm.2.2 j).isLt
      have hq : (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) ≤ (pDj r (dK K) σ j : ℝ) / 2 ^ J := by
        have hpow : (((2 : ℕ) ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_num [Nat.cast_pow]
        have h1 : (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) ≤ ((lm.2.2 j : ℕ) : ℝ) / (2 : ℝ) ^ J := by
          have h := Nat.cast_div_le (m := (lm.2.2 j : ℕ)) (n := 2 ^ J) (α := ℝ)
          rw [hpow] at h
          exact h
        have h2 : ((lm.2.2 j : ℕ) : ℝ) ≤ (pDj r (dK K) σ j : ℝ) := by exact_mod_cast hle
        have h3 : ((lm.2.2 j : ℕ) : ℝ) / 2 ^ J ≤ (pDj r (dK K) σ j : ℝ) / 2 ^ J :=
          div_le_div_of_nonneg_right h2 (by positivity)
        linarith
      have hstep : ((|s| : ℝ) * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ))
          ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * (pDj r (dK K) σ j : ℝ) := by
        rw [Int.cast_abs]
        have hmm := mul_le_mul_of_nonneg_left hq (abs_nonneg (s : ℝ))
        calc (|(s : ℝ)| * ↑((lm.2.2 j : ℕ) / 2 ^ J))
            ≤ |(s : ℝ)| * ((pDj r (dK K) σ j : ℝ) / 2 ^ J) := hmm
          _ = (|(s : ℝ)| / 2 ^ J) * (pDj r (dK K) σ j : ℝ) := by ring
      calc Real.log (w ((α' j) ^ (s * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℤ))))
          ≤ ((|s| : ℝ) * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ)) *
              Real.posLog (w (estBeta s (α' j))) := hb
        _ ≤ ((((|s| : ℤ) : ℝ) / 2 ^ J) * (pDj r (dK K) σ j : ℝ)) *
              Real.posLog (w (estBeta s (α' j))) :=
              mul_le_mul_of_nonneg_right hstep Real.posLog_nonneg
        _ = ((|s| : ℤ) : ℝ) / 2 ^ J *
              ((pDj r (dK K) σ j : ℝ) * Real.posLog (w (estBeta s (α' j)))) := by ring
  -- ### the Θ-term is dominated by the three `estCi` summands it replaces
  have hθC : ((acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1)) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r)
        + ((((lm.2.1 : ℕ) : ℝ) + 1)) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| / mu57 K r
      ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r)
        + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / mu57 K r
        + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r := by
    have hh : 0 ≤ (acH K b v : ℝ) := Nat.cast_nonneg _
    have hlen : (((lm.2.1 : ℕ) : ℝ) + 1) ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) := by
      have hle : (lm.2.1 : ℕ) ≤ pD0 r (dK K) σ := Nat.lt_succ_iff.mp (lm.2.1).isLt
      have := Nat.cast_le (α := ℝ).mpr hle
      linarith
    -- first summand
    have ht1 : (acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r)
        ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
          (1 + Real.log (mu57 K r) + 1 / mu57 K r) := by
      have hA1 : (acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1)
          ≤ (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlen hh
      calc (acH K b v : ℝ) * (((lm.2.1 : ℕ) : ℝ) + 1) *
              (1 + Real.log (mu57 K r) + 1 / mu57 K r)
          ≤ (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) *
              (1 + Real.log (mu57 K r) + 1 / mu57 K r) :=
            mul_le_mul_of_nonneg_right hA1 hX
        _ = (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
              (1 + Real.log (mu57 K r) + 1 / mu57 K r) := by ring
    -- `|z| ≤ 2^{-J}|s| + h`
    have hz : |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)|
        ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) + (acH K b v : ℝ) := by
      have h1 : |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)|
          ≤ |(s : ℝ) / 2 ^ J| + |((lm.1 : ℕ) : ℝ)| := abs_add_le _ _
      have h2 : |(s : ℝ) / 2 ^ J| = ((|s| : ℤ) : ℝ) / 2 ^ J := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ J by positivity), Int.cast_abs]
      have h3 : |((lm.1 : ℕ) : ℝ)| = ((lm.1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have h4 : ((lm.1 : ℕ) : ℝ) ≤ (acH K b v : ℝ) := by
        have := (lm.1).isLt
        exact_mod_cast (Nat.le_of_lt this)
      linarith [h1, h2, h3, h4]
    -- second summand
    have ht2 : ((((lm.2.1 : ℕ) : ℝ) + 1)) *
          |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| / mu57 K r
        ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / mu57 K r
          + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r := by
      have hb1 : (((lm.2.1 : ℕ) : ℝ) + 1) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)|
          ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)
              * ((((|s| : ℤ) : ℝ) / 2 ^ J) + (acH K b v : ℝ)) :=
        calc (((lm.2.1 : ℕ) : ℝ) + 1) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)|
            ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| :=
              mul_le_mul_of_nonneg_right hlen (abs_nonneg _)
          _ ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)
              * ((((|s| : ℤ) : ℝ) / 2 ^ J) + (acH K b v : ℝ)) :=
              mul_le_mul_of_nonneg_left hz (by positivity)
      calc (((lm.2.1 : ℕ) : ℝ) + 1) * |(s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)| / mu57 K r
          ≤ (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)
              * ((((|s| : ℤ) : ℝ) / 2 ^ J) + (acH K b v : ℝ)) / mu57 K r :=
            div_le_div_of_nonneg_right hb1 hmu_pos.le
        _ = (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / mu57 K r
              + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r := by
            rw [mul_add, add_div]; ring
    linarith [ht1, ht2]
  -- ### multiply the four factor-bounds together
  have h1 := log_w_mul_le w hnPi hnU hA_le hU_le
  have h2 := log_w_mul_le w (add_nonneg hnPi hnU) hnθ h1 hC_le
  have h3 := log_w_mul_le w (by linarith [hnPi, hnU, hnθ]) hnMono h2 hD_le
  rw [coefKJ]
  refine h3.trans ?_
  rw [estCi]
  linarith [hθC]

end Work.BW

end

/- SOURCE: Submission.Work.BW.posLog_w_prod_zpow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The integer `|s| * m` is nonnegative, so its `.toNat` cast back to `ℝ` is the real product
`|s| · m`. -/
lemma toNat_abs_mul_cast (s : ℤ) (m : ℕ) :
    ((((|s| * (m : ℤ)).toNat : ℕ)) : ℝ) = ((|s| : ℤ) : ℝ) * (m : ℝ) := by
  have hnn : (0 : ℤ) ≤ |s| * (m : ℤ) := by positivity
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  push_cast
  ring

/-- Raising `y` to the integer power `s * m` is the same as raising `estBeta s y` (that is, `y` if
`s ≥ 0` and `y⁻¹` otherwise) to the nonnegative power `|s| * m`. -/
lemma zpow_mul_eq_estBeta_zpow {K : Type*} [Field K] (y : K) (s : ℤ) (m : ℕ) :
    y ^ (s * (m : ℤ)) = estBeta s y ^ ((((|s| * (m : ℤ)).toNat : ℕ)) : ℤ) := by
  have hnn : (0 : ℤ) ≤ |s| * (m : ℤ) := by positivity
  rw [Int.toNat_of_nonneg hnn]
  by_cases hs : 0 ≤ s
  · rw [estBeta, if_pos hs, abs_of_nonneg hs]
  · rw [estBeta, if_neg hs, abs_of_neg (not_le.mp hs), inv_zpow']
    congr 1
    ring

/-- The `estBeta` base commutes with a finite place: `w (estBeta s a) = estBeta s (w a)`. -/
lemma map_estBeta {K : Type*} [Field K] [NumberField K] (w : NumberField.FinitePlace K)
    (s : ℤ) (a : K) : w (estBeta s a) = estBeta s (w a) := by
  by_cases hs : 0 ≤ s <;> simp [estBeta, hs, map_inv₀]

theorem posLog_w_prod_zpow_le {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (w : NumberField.FinitePlace K) (a : Fin r → K) (s : ℤ) (J : ℕ)
    (m D : Fin r → ℕ) (hmD : ∀ j, (m j : ℝ) ≤ (D j : ℝ) / 2 ^ J) :
    Real.posLog (w (∏ j, a j ^ (s * (m j : ℤ))))
      ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j, (D j : ℝ) * Real.posLog (w (estBeta s (a j))) := by
  have hprod : w (∏ j, a j ^ (s * (m j : ℤ)))
      = ∏ j, (w (estBeta s (a j))) ^ (((|s| * (m j : ℤ)).toNat : ℕ)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [map_zpow₀ w (a j) (s * (m j : ℤ)), map_estBeta w s (a j), ← zpow_natCast]
    exact zpow_mul_eq_estBeta_zpow (w (a j)) s (m j)
  rw [hprod]
  calc Real.posLog (∏ j, (w (estBeta s (a j))) ^ (((|s| * (m j : ℤ)).toNat : ℕ)))
      ≤ ∑ j, Real.posLog ((w (estBeta s (a j))) ^ (((|s| * (m j : ℤ)).toNat : ℕ))) :=
        Real.posLog_prod Finset.univ _
    _ = ∑ j, (((|s| * (m j : ℤ)).toNat : ℕ) : ℝ) * Real.posLog (w (estBeta s (a j))) := by
        simp only [Real.posLog_pow]
    _ ≤ ∑ j, (((|s| : ℤ) : ℝ) / 2 ^ J) * (D j : ℝ)
            * Real.posLog (w (estBeta s (a j))) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hc : 0 ≤ Real.posLog (w (estBeta s (a j))) := Real.posLog_nonneg
        have hns : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by positivity
        have hle : ((((|s| * (m j : ℤ)).toNat : ℕ)) : ℝ) ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * (D j : ℝ) := by
          rw [toNat_abs_mul_cast]
          calc ((|s| : ℤ) : ℝ) * (m j : ℝ)
              ≤ ((|s| : ℤ) : ℝ) * ((D j : ℝ) / 2 ^ J) :=
                mul_le_mul_of_nonneg_left (hmD j) hns
            _ = (((|s| : ℤ) : ℝ) / 2 ^ J) * (D j : ℝ) := by ring
        exact mul_le_mul_of_nonneg_right hle hc
    _ = (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j, (D j : ℝ) * Real.posLog (w (estBeta s (a j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.auxIdx_div_pow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `j`-th component of an auxiliary index `λ : AuxIdx r h D0 Dj` is a `Fin (Dj j + 1)`,
so `λ_j ≤ D_j`; monotonicity of integer division by `2^J` gives the bound. -/
theorem auxIdx_div_pow_le {r h D0 : ℕ} {Dj : Fin r → ℕ} (lm : AuxIdx r h D0 Dj) (J : ℕ) (j : Fin r) :
    (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) ≤ (Dj j : ℝ) / 2 ^ J := by
  have hle : (lm.2.2 j : ℕ) ≤ Dj j := Nat.lt_succ_iff.mp (lm.2.2 j).isLt
  have hdiv : (lm.2.2 j : ℕ) / 2 ^ J ≤ Dj j / 2 ^ J := Nat.div_le_div_right hle
  calc (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ)
      ≤ ((Dj j / 2 ^ J : ℕ) : ℝ) := by exact_mod_cast hdiv
    _ ≤ (Dj j : ℝ) / (2 : ℝ) ^ J := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := Dj j) (n := 2 ^ J))
    _ = (Dj j : ℝ) / 2 ^ J := rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_coefKJ_fin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `Real.log x ≤ Real.posLog x` for every real `x` (`posLog` is `max 0 (log ·)`). -/
lemma log_le_posLog_fin (x : ℝ) : Real.log x ≤ Real.posLog x := by
  rw [Real.posLog_apply]; exact le_max_right _ _

/-- Splitting `log` over a product of a finite place's values.  If `B` and `C` are nonnegative
and dominate `log (w a)` resp. `log⁺ (w b)`, then `log (w (a * b)) ≤ B + C`.  This is the form
that survives `w a = 0` or `w b = 0` (where `Real.log 0 = 0` and the nonnegativity of `B`, `C`
takes over). -/
lemma log_w_mul_le_fin {K : Type*} [Field K] [NumberField K]
    (w : NumberField.FinitePlace K) (a b : K) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : Real.log (w a) ≤ B) (hb : Real.posLog (w b) ≤ C) :
    Real.log (w (a * b)) ≤ B + C := by
  rw [map_mul]
  rcases eq_or_ne (w a) 0 with h | h
  · rw [h, zero_mul, Real.log_zero]; linarith
  rcases eq_or_ne (w b) 0 with h' | h'
  · rw [h', mul_zero, Real.log_zero]; linarith
  · rw [Real.log_mul h h']
    have hl : Real.log (w b) ≤ Real.posLog (w b) := log_le_posLog_fin _
    linarith

/-- The Kummer term `estCf` is nonnegative: `2Jh(D₀+1) ≥ 0` and `-log (w 2) ≥ 0`
because `0 < w 2 ≤ 1` for a finite place. -/
lemma estCf_nonneg {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) (J : ℕ) (w : NumberField.FinitePlace K) : 0 ≤ estCf K b v σ J w := by
  obtain ⟨h2pos, h2le, -, -, -⟩ := finitePlace_basic (K := K) w
  have hlog : Real.log (w (2 : K)) ≤ 0 := Real.log_nonpos h2pos.le h2le
  rw [estCf]
  refine mul_nonneg (by positivity) ?_
  linarith

/-- The `α'`-monomial term `estMon` is nonnegative. -/
lemma estMon_nonneg_fin {K : Type*} [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ)
    (β : Fin r → K) (J : ℕ) (s : ℤ) (w : K → ℝ) : 0 ≤ estMon K σ β J s w := by
  rw [estMon]
  refine mul_nonneg (div_nonneg ?_ (by positivity))
    (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  exact_mod_cast abs_nonneg s

theorem est15_coefKJ_fin {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (w : NumberField.FinitePlace K)
    (hfin : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      Real.log (w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
        ≤ estCf K b v σ J w)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    Real.log (w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
      ≤ estCf K b v σ J w + estMon K σ (fun j => estBeta s (α' j)) J s w := by
  classical
  rw [coefKJ_eq_coefPart_mul]
  refine log_w_mul_le_fin w _ _ (estCf_nonneg b v σ J w)
    (estMon_nonneg_fin σ (fun j => estBeta s (α' j)) J s w) (hfin lm) ?_
  rw [estMon]
  exact posLog_w_prod_zpow_le w α' s J (fun j => (lm.2.2 j : ℕ) / 2 ^ J) (pDj r (dK K) σ)
    (fun j => auxIdx_div_pow_le lm J j)

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_place_inf -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The triangle inequality for an infinite place applied to a finite sum: an infinite place is
an absolute value, so `w (∑ f i) ≤ ∑ w (f i)`. -/
lemma infplace_sum_le {K : Type*} [Field K] {ι : Type*}
    (w : NumberField.InfinitePlace K) (s : Finset ι) (f : ι → K) :
    w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (w.1.add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih (w (f a)))

theorem est15_place_inf {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    {J : ℕ} {μ : Fin r → ℕ} {t0 : ℕ} {t : Fin (r - 1) → ℕ} {s : ℤ} {Bcoef : ℝ}
    (w : NumberField.InfinitePlace K)
    (hx : gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s ≠ 0)
    (hcoef : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      Real.log (w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
        ≤ Bcoef) :
    Real.log (w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s))
      ≤ Real.log (⨆ lm, w (p lm))
        + Real.log (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ)
        + Bcoef := by
  classical
  -- there is at least one index `λ` with `λ ≡ μ (mod 2^J)`, otherwise `gKJ = 0`
  obtain ⟨lm0, -⟩ : ∃ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j := by
    by_contra h
    refine hx ?_
    rw [gKJ]
    refine Finset.sum_eq_zero fun lm _ => ?_
    exact if_neg (fun hc => h ⟨lm, hc⟩)
  have hbdd : BddAbove (Set.range fun lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) =>
      w (p lm)) := Set.Finite.bddAbove (Set.finite_range _)
  have hMnn : 0 ≤ ⨆ lm, w (p lm) :=
    le_trans (AbsoluteValue.nonneg w.1 (p lm0)) (le_ciSup hbdd lm0)
  -- the supremum `M = ⨆ w (p λ)` is strictly positive, again by `hx`
  have hMpos : 0 < ⨆ lm, w (p lm) := by
    by_contra hcon
    rw [not_lt] at hcon
    have hM0 : (⨆ lm, w (p lm)) = 0 := le_antisymm hcon hMnn
    have hpz : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ), p lm = 0 := by
      intro lm
      refine (AbsoluteValue.eq_zero w.1).mp ?_
      exact le_antisymm (hM0 ▸ le_ciSup hbdd lm) (AbsoluteValue.nonneg w.1 (p lm))
    refine hx ?_
    rw [gKJ]
    refine Finset.sum_eq_zero fun lm _ => ?_
    by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
    · rw [if_pos hc, hpz lm, zero_mul]
    · exact if_neg hc
  have hcard_pos : 0 < Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :=
    Fintype.card_pos_iff.mpr ⟨lm0⟩
  -- each coefficient is bounded by `exp Bcoef`
  have hcoef_le : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm)
        ≤ Real.exp Bcoef := by
    intro lm
    by_cases hz : w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm) = 0
    · rw [hz]; exact le_of_lt (Real.exp_pos Bcoef)
    · refine (Real.log_le_iff_le_exp ?_).mp (hcoef lm)
      exact lt_of_le_of_ne (AbsoluteValue.nonneg w.1 _) (Ne.symm hz)
  -- `w (gKJ) ≤ ∑_λ w (p λ · coef λ)`
  have hstep : w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s)
      ≤ ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
          w (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
            then p lm * coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm
            else 0) := by
    rw [gKJ]
    exact infplace_sum_le w Finset.univ _
  -- `w (gKJ) ≤ card · M · exp Bcoef`
  have hsum : w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s)
      ≤ (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ)
        * ((⨆ lm, w (p lm)) * Real.exp Bcoef) := by
    refine hstep.trans ?_
    calc ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
          w (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
            then p lm * coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm
            else 0)
        ≤ ∑ _lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
            ((⨆ lm, w (p lm)) * Real.exp Bcoef) := by
          refine Finset.sum_le_sum fun lm _ => ?_
          by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
          · rw [if_pos hc, map_mul]
            exact mul_le_mul (le_ciSup hbdd lm) (hcoef_le lm)
              (AbsoluteValue.nonneg w.1 _) hMnn
          · rw [if_neg hc, map_zero]
            exact mul_nonneg hMnn (le_of_lt (Real.exp_pos Bcoef))
      _ = (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ)
            * ((⨆ lm, w (p lm)) * Real.exp Bcoef) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Real.log_le_log (NumberField.InfinitePlace.pos_iff.mpr hx) hsum).trans_eq ?_
  have h1 : ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
  have h2 : (⨆ lm, w (p lm)) ≠ 0 := ne_of_gt hMpos
  have h3 : Real.exp Bcoef ≠ 0 := Real.exp_ne_zero Bcoef
  rw [Real.log_mul h1 (mul_ne_zero h2 h3), Real.log_mul h2 h3, Real.log_exp]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_place_fin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- At a finite place `w` of a number field, a finite sum is bounded by any nonnegative upper
bound of its summands: `w (∑_{i∈s} f i) ≤ B` whenever `0 ≤ B` and `w (f i) ≤ B` for `i ∈ s`.
This is the ultrametric (`max`) inequality iterated over the finset (no cardinality loss). -/
lemma est15_finplace_sum_le {L : Type*} [Field L] [NumberField L] (w : NumberField.FinitePlace L)
    {ι : Type*} (s : Finset ι) (f : ι → L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (NumberField.FinitePlace.add_le w _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- Per-place bound at a *finite* place `w` for BW (15) at level `J`: the descended value `g^{(J)}`
is a finite sum `gKJ = ∑_λ p λ · coefKJ λ`, and at a non-archimedean place a finite sum is bounded
by the maximum of its summands (`est15_finplace_sum_le`). Hence, if every coefficient satisfies
`log (w (coefKJ λ)) ≤ Bcoef` and `gKJ ≠ 0`, then
`log (w (gKJ)) ≤ log (max_λ w (p λ)) + Bcoef`. -/
theorem est15_place_fin {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    {J : ℕ} {μ : Fin r → ℕ} {t0 : ℕ} {t : Fin (r - 1) → ℕ} {s : ℤ} {Bcoef : ℝ}
    (w : NumberField.FinitePlace K)
    (hx : gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s ≠ 0)
    (hcoef : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      Real.log (w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
        ≤ Bcoef) :
    Real.log (w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s))
      ≤ Real.log (⨆ lm, w (p lm)) + Bcoef := by
  classical
  have hnonneg : ∀ x : K, 0 ≤ w x := fun x => apply_nonneg w x
  have hpos : ∀ x : K, 0 < w x ↔ x ≠ 0 := fun x => NumberField.FinitePlace.pos_iff
  set S : ℝ := ⨆ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ), w (p lm) with hS
  have hSnn : 0 ≤ S := by
    rw [hS]; exact Real.iSup_nonneg (fun lm => hnonneg (p lm))
  have hbdd : BddAbove (Set.range (fun lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ)
      (pDj r (dK K) σ) => w (p lm))) := (Set.finite_range _).bddAbove
  have hcoef' : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      w (coefKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm)
        ≤ Real.exp Bcoef := fun lm => Real.le_exp_of_log_le (hcoef lm)
  -- the non-archimedean maximality: `w (gKJ) ≤ (max_λ w (p λ)) · exp Bcoef`
  have hkey : w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s)
      ≤ S * Real.exp Bcoef := by
    rw [gKJ]
    refine est15_finplace_sum_le w Finset.univ _
      (mul_nonneg hSnn (Real.exp_pos Bcoef).le) (fun lm _ => ?_)
    by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
    · rw [if_pos hc, map_mul]
      exact mul_le_mul (le_ciSup hbdd lm) (hcoef' lm) (hnonneg _) hSnn
    · rw [if_neg hc, map_zero]
      exact mul_nonneg hSnn (Real.exp_pos Bcoef).le
  have hwg : 0 < w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
      p J μ t0 t s) := (hpos _).2 hx
  have hSpos : 0 < S := pos_of_mul_pos_left (lt_of_lt_of_le hwg hkey) (Real.exp_pos Bcoef).le
  calc Real.log (w (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
          p J μ t0 t s))
      ≤ Real.log (S * Real.exp Bcoef) := Real.log_le_log hwg hkey
    _ = Real.log S + Real.log (Real.exp Bcoef) := Real.log_mul hSpos.ne' (Real.exp_pos Bcoef).ne'
    _ = Real.log (⨆ lm, w (p lm)) + Bcoef := by rw [Real.log_exp, hS]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_height_id -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Decomposition of the logarithmic height of a nonzero tuple `x : ι → K` over a number field: the sum over the infinite places of `mult v · log (⨆ i, v (x i))`, plus the (finitely supported) sum over the finite places of `log (⨆ i, v (x i))`, equals `Height.logHeight x`. Immediate from `Height.logHeight_eq_log_mulHeight`, `NumberField.mulHeight_eq hx`, `Real.log_mul`, `Real.log_prod`, `Real.log_pow` and `Real.log_finprod`. -/
theorem est15_height_id {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (x : ι → K) (hx : x ≠ 0) :
    (∑ v : NumberField.InfinitePlace K, ((v.mult : ℕ) : ℝ) * Real.log (⨆ i, v (x i)))
      + (∑ᶠ v : NumberField.FinitePlace K, Real.log (⨆ i, v (x i)))
      = Height.logHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos_inf : ∀ v : NumberField.InfinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (NumberField.InfinitePlace.pos_iff.mpr hi₀)
      (le_ciSup_of_le (f := fun i : ι => v (x i)) (Finite.bddAbove_range _) i₀ le_rfl)
  have hpos_fin : ∀ v : NumberField.FinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (NumberField.FinitePlace.pos_iff.mpr hi₀)
      (le_ciSup_of_le (f := fun i : ι => v (x i)) (Finite.bddAbove_range _) i₀ le_rfl)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [Real.log_mul
      (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (ne_of_gt (hpos_inf v)))
      (finprod_ne_zero fun v => ne_of_gt (hpos_fin v))]
  congr 1
  · rw [Real.log_prod (s := Finset.univ)
        (f := fun v : NumberField.InfinitePlace K => (⨆ i, v (x i)) ^ v.mult)
        (fun v _ => pow_ne_zero _ (ne_of_gt (hpos_inf v)))]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  · rw [Real.log_finprod hpos_fin]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_kummer_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- The Kummer (2-adic) term summed over the finite places: `∑ᶠ_v (-log |2|_v) = d·log 2` where `d = [K:ℚ]`. Indeed, the logarithmic product formula for `2 : K` gives `∑_{v infinite} mult v · log 2 + ∑ᶠ_{v finite} log |2|_v = 0` (using `InfinitePlace.map_natCast`), and `∑_{v infinite} mult v = d` (`NumberField.InfinitePlace.sum_mult_eq`). Follows from `Work.BW.prod_formula_log (x := (2 : K))`. -/
theorem est15_kummer_sum {K : Type*} [Field K] [NumberField K] :
    (∑ᶠ v : NumberField.FinitePlace K, - Real.log (v (2 : K)))
      = (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  -- Logarithmic product formula for `2 : K`.
  have hpf := prod_formula_log (K := K) (x := (2 : K)) (by norm_num)
  -- `(2 : K)` is the image of the natural number `2`, so at every infinite place it has
  -- absolute value `2`.
  have h2c : (2 : K) = ((2 : ℕ) : K) := by norm_num
  have h : ∀ v : NumberField.InfinitePlace K, v (2 : K) = (2 : ℝ) := by
    intro v; rw [h2c, NumberField.InfinitePlace.map_natCast]; norm_num
  -- The archimedean part of the product formula is `[K : ℚ] · log 2`.
  have hsum : (∑ v : NumberField.InfinitePlace K, ((v.mult : ℕ) : ℝ) * Real.log (v (2 : K)))
      = (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    simp only [h]
    rw [← Finset.sum_mul]
    congr 1
    have := NumberField.InfinitePlace.sum_mult_eq (K := K)
    rw [← this]
    push_cast
    rfl
  rw [hsum] at hpf
  rw [finsum_neg_distrib]
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_bracket -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem est15_bracket {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (v₀ : NumberField.InfinitePlace K) [DecidableEq (NumberField.InfinitePlace K)]
    (X : K) (p : ι → K) (hX : X ≠ 0) (hp : p ≠ 0)
    (Binf : ℝ) (Bfin : NumberField.FinitePlace K → ℝ)
    (M : NumberField.InfinitePlace K → ℝ) (Mf : NumberField.FinitePlace K → ℝ)
    (hBfin_supp : Function.HasFiniteSupport Bfin) (hMf_supp : Function.HasFiniteSupport Mf)
    (hh : (∑ w : NumberField.InfinitePlace K, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
            + (∑ᶠ w : NumberField.FinitePlace K, Real.log (⨆ i, w (p i))) = Height.logHeight p)
    (hinf : ∀ w ∈ Finset.univ.erase v₀, Real.log (w X)
        ≤ Real.log (⨆ i, w (p i)) + Real.log (Fintype.card ι : ℝ) + Binf + M w)
    (hfin : ∀ w : NumberField.FinitePlace K, Real.log (w X)
        ≤ Real.log (⨆ i, w (p i)) + Bfin w + Mf w) :
    (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (w X))
      + (∑ᶠ w : NumberField.FinitePlace K, Real.log (w X))
    ≤ Height.logHeight p - ((v₀.mult : ℕ) : ℝ) * Real.log (⨆ i, v₀ (p i))
      + (((Module.finrank ℚ K : ℝ) - ((v₀.mult : ℕ) : ℝ)) * (Real.log (Fintype.card ι : ℝ) + Binf))
      + (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * M w)
      + (∑ᶠ w : NumberField.FinitePlace K, Mf w)
      + (∑ᶠ w : NumberField.FinitePlace K, Bfin w) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp
  have hne : Nonempty ι := ⟨i₀⟩
  haveI : Nonempty ι := hne
  -- finite support of the finite-place functions involved
  have hP : Function.HasFiniteSupport
      (fun w : NumberField.FinitePlace K => Real.log (⨆ i, w (p i))) := by
    have hU : (⋃ i : {i : ι // p i ≠ 0},
        Function.mulSupport (fun w : NumberField.FinitePlace K => w (p i.1))).Finite := by
      have h := Set.Finite.biUnion (Set.finite_univ (α := {i : ι // p i ≠ 0}))
        (fun i (_ : i ∈ (Set.univ : Set {i : ι // p i ≠ 0})) =>
          NumberField.FinitePlace.hasFiniteMulSupport (K := K) i.2)
      simpa using h
    refine hU.subset ?_
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Set.mem_iUnion, Function.mem_mulSupport]
    by_contra h
    simp only [not_exists, not_not] at h
    apply hw
    have hsup : (⨆ i, w (p i)) = 1 := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le (fun i => ?_)
        by_cases hpi : p i = 0
        · rw [hpi]; simp
        · rw [h ⟨i, hpi⟩]
      · have hbdd : BddAbove (Set.range (fun i => w (p i))) :=
          (Set.finite_range (fun i => w (p i))).bddAbove
        have h1 := le_ciSup hbdd i₀
        rw [h ⟨i₀, hi₀⟩] at h1
        exact h1
    rw [hsup, Real.log_one]
  have hF : Function.HasFiniteSupport
      (fun w : NumberField.FinitePlace K => Real.log (w X)) := by
    refine (NumberField.FinitePlace.hasFiniteMulSupport (K := K) hX).subset ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, Real.log_one])
  -- the sum of the multiplicities of the erased places
  have hS : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ))
      = (Module.finrank ℚ K : ℝ) - ((v₀.mult : ℕ) : ℝ) :=
    LiouvilleAux.sum_mult_erase v₀
  -- step 1: infinite places
  have h1 : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (w X))
      ≤ (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
        + ((∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ))
            * (Real.log (Fintype.card ι : ℝ) + Binf))
        + (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * M w) := by
    have h1a : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (w X))
        ≤ (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
          + (∑ w ∈ Finset.univ.erase v₀,
              ((w.mult : ℕ) : ℝ) * (Real.log (Fintype.card ι : ℝ) + Binf))
          + (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * M w) := by
      calc (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (w X))
          ≤ ∑ w ∈ Finset.univ.erase v₀,
              (((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i))
                + ((w.mult : ℕ) : ℝ) * (Real.log (Fintype.card ι : ℝ) + Binf)
                + ((w.mult : ℕ) : ℝ) * M w) := by
            apply Finset.sum_le_sum
            intro w hw
            have h := mul_le_mul_of_nonneg_left (hinf w hw) (Nat.cast_nonneg (w.mult : ℕ))
            calc ((w.mult : ℕ) : ℝ) * Real.log (w X)
                ≤ ((w.mult : ℕ) : ℝ) *
                    (Real.log (⨆ i, w (p i)) + Real.log (Fintype.card ι : ℝ) + Binf + M w) := h
              _ = ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i))
                    + ((w.mult : ℕ) : ℝ) * (Real.log (Fintype.card ι : ℝ) + Binf)
                    + ((w.mult : ℕ) : ℝ) * M w := by ring
        _ = (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
              + (∑ w ∈ Finset.univ.erase v₀,
                  ((w.mult : ℕ) : ℝ) * (Real.log (Fintype.card ι : ℝ) + Binf))
              + (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * M w) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul] at h1a
    exact h1a
  -- step 2: finite places
  have h2 : (∑ᶠ w : NumberField.FinitePlace K, Real.log (w X))
      ≤ (∑ᶠ w : NumberField.FinitePlace K, Real.log (⨆ i, w (p i)))
        + (∑ᶠ w : NumberField.FinitePlace K, Bfin w)
        + (∑ᶠ w : NumberField.FinitePlace K, Mf w) := by
    calc (∑ᶠ w : NumberField.FinitePlace K, Real.log (w X))
        ≤ ∑ᶠ w : NumberField.FinitePlace K,
            (Real.log (⨆ i, w (p i)) + Bfin w + Mf w) :=
          finsum_le_finsum' hF ((hP.add hBfin_supp).add hMf_supp) (fun w => hfin w)
      _ = (∑ᶠ w : NumberField.FinitePlace K, Real.log (⨆ i, w (p i)))
            + (∑ᶠ w : NumberField.FinitePlace K, Bfin w)
            + (∑ᶠ w : NumberField.FinitePlace K, Mf w) := by
          rw [finsum_add_distrib
                (f := fun w : NumberField.FinitePlace K => Real.log (⨆ i, w (p i)) + Bfin w)
                (g := Mf) (hP.add hBfin_supp) hMf_supp,
              finsum_add_distrib
                (f := fun w : NumberField.FinitePlace K => Real.log (⨆ i, w (p i)))
                (g := Bfin) hP hBfin_supp]
  -- step 3: the height identity isolates the `v₀`-term
  have h3 : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
      = Height.logHeight p - (∑ᶠ w : NumberField.FinitePlace K, Real.log (⨆ i, w (p i)))
        - ((v₀.mult : ℕ) : ℝ) * Real.log (⨆ i, v₀ (p i)) := by
    have hsum : (∑ w : NumberField.InfinitePlace K, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
        = (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.log (⨆ i, w (p i)))
          + ((v₀.mult : ℕ) : ℝ) * Real.log (⨆ i, v₀ (p i)) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ v₀)).symm
    linarith [hh, hsum]
  rw [hS] at h1
  linarith [h1, h2, h3]

end Work.BW

end
