/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic019
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.bw_arith_C_pred -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Nonnegativity of the Baker–Wüstholz constant in the range we need: `n ≥ 1`, `d ≥ 1`.
All factors of `18 · (n+1)! · n^{n+1} · (32d)^{n+2} · log(2nd)` are nonnegative. -/
private lemma bwLocal920_C_nonneg {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 ≤ BakerWustholz.C n d := by
  unfold BakerWustholz.C
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (2 * (n : ℝ) * d) := by
    apply Real.log_nonneg
    nlinarith
  positivity

/-- The predecessor step for the Baker–Wüstholz constant: raising the rank from `n-1` to `n`
costs at most a factor `d`.

For `n = 1` the constant `C (0) d = 18 · 1! · 0^1 · (32d)^2 · log 0 = 0` vanishes, so the
inequality reads `0 ≤ C 1 d`. For `n ≥ 2` it follows from the sharper elimination estimate
`64 n (n+1) d · C(n-1,d) ≤ C(n,d)` of `elim_Cstep`, since `d ≤ 64 n (n+1) d`. -/
theorem bw_arith_C_pred (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (d : ℝ) * BakerWustholz.C (n - 1) d ≤ BakerWustholz.C n d := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · -- Case `n = 1`: `C 0 d = 0` and `C 1 d ≥ 0`.
    subst hn1
    have hC0 : BakerWustholz.C (1 - 1) d = 0 := by
      unfold BakerWustholz.C
      norm_num
    rw [hC0, mul_zero]
    exact bwLocal920_C_nonneg (by norm_num) hd
  · -- Case `n ≥ 2`: sharpen `elim_Cstep` by the obvious `d ≤ 64 n (n+1) d`.
    have hstep := elim_Cstep hn2 hd
    have hCnn : 0 ≤ BakerWustholz.C (n - 1) d := bwLocal920_C_nonneg (by omega) hd
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hprod : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
      calc (2 : ℝ) = 1 * 2 := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) + 1) :=
            mul_le_mul hn1' (by linarith) (by norm_num) (by linarith)
    have hcoef : (d : ℝ) ≤ 64 * (n : ℝ) * ((n : ℝ) + 1) * (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ 64 * (n : ℝ) * ((n : ℝ) + 1) := by nlinarith [hprod]
      calc (d : ℝ) = 1 * (d : ℝ) := by ring
        _ ≤ 64 * (n : ℝ) * ((n : ℝ) + 1) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
    have key : (d : ℝ) * BakerWustholz.C (n - 1) d
        ≤ 64 * (n : ℝ) * ((n : ℝ) + 1) * (d : ℝ) * BakerWustholz.C (n - 1) d :=
      mul_le_mul_of_nonneg_right hcoef hCnn
    linarith [key, hstep]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_drop_coordinate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

theorem bw_drop_coordinate {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) (k : Fin n) (hbk : b k = 0)
    {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B) (hΛ : lam φ α b ≠ 0)
    (IH : ∀ m < n, ∀ β : Fin m → K, (∀ i, β i ≠ 0) → BWHolds φ β) :
    Real.log ‖lam φ α b‖ ≥
      -(BakerWustholz.C n (Module.finrank ℚ K) * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  classical
  have hn1 : 1 ≤ n := by have := k.isLt; omega
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hmod_ge : ∀ i : Fin n,
      1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α i) := by
    intro i
    simp only [BakerWustholz.modifiedHeight]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hCnn : 0 ≤ BakerWustholz.C n (Module.finrank ℚ K) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hdR1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1
    have hlog : 0 ≤ Real.log (2 * (n : ℝ) * (Module.finrank ℚ K : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    simp only [BakerWustholz.C]
    exact mul_nonneg (by positivity) hlog
  set C' : Finset (Fin n) := Finset.univ.erase k with hC'def
  have hk_mem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  have hC'card : C'.card = n - 1 := by
    rw [hC'def, Finset.card_erase_of_mem hk_mem, Finset.card_univ, Fintype.card_fin]
  set e : Fin (n - 1) ≃ {i : Fin n // i ∈ C'} :=
    (Finset.orderIsoOfFin C' hC'card).toEquiv with he
  set β : Fin (n - 1) → K := fun j => α (e j).1 with hβdef
  set b' : Fin (n - 1) → ℤ := fun j => b (e j).1 with hb'def
  have hβne : ∀ j, β j ≠ 0 := fun j => hα _
  have hb'B : ∀ j, (b' j).natAbs ≤ B := fun j => hbB _
  have h1 : (∑ j : Fin (n - 1), (b' j : ℂ) * Complex.log (φ (β j)))
      = ∑ i : {i : Fin n // i ∈ C'}, (b i.1 : ℂ) * Complex.log (φ (α i.1)) :=
    Equiv.sum_comp e (fun i : {i : Fin n // i ∈ C'} => (b i.1 : ℂ) * Complex.log (φ (α i.1)))
  have h2 : (∑ i : {i : Fin n // i ∈ C'}, (b i.1 : ℂ) * Complex.log (φ (α i.1)))
      = ∑ i ∈ C', (b i : ℂ) * Complex.log (φ (α i)) := by
    conv_lhs => rw [← Finset.attach_eq_univ (s := C')]
    exact Finset.sum_attach C' (fun i : Fin n => (b i : ℂ) * Complex.log (φ (α i)))
  have h3 : (∑ i ∈ C', (b i : ℂ) * Complex.log (φ (α i)))
      + (b k : ℂ) * Complex.log (φ (α k))
      = ∑ i : Fin n, (b i : ℂ) * Complex.log (φ (α i)) := by
    rw [hC'def]
    exact Finset.sum_erase_add Finset.univ _ hk_mem
  have hlam_eq : lam φ β b' = lam φ α b := by
    simp only [lam]
    rw [h1, h2, ← h3, hbk]
    simp
  have hprod_eq : (∏ j : Fin (n - 1), BakerWustholz.modifiedHeight φ (β j))
      = ∏ i ∈ C', BakerWustholz.modifiedHeight φ (α i) := by
    have h : (∏ j : Fin (n - 1), BakerWustholz.modifiedHeight φ (β j))
        = ∏ i : {i : Fin n // i ∈ C'}, BakerWustholz.modifiedHeight φ (α i.1) :=
      Equiv.prod_comp e (fun i : {i : Fin n // i ∈ C'} =>
        BakerWustholz.modifiedHeight φ (α i.1))
    rw [h]
    conv_lhs => rw [← Finset.attach_eq_univ (s := C')]
    exact Finset.prod_attach C' (fun i : Fin n => BakerWustholz.modifiedHeight φ (α i))
  have hprod_split : (∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i))
      = BakerWustholz.modifiedHeight φ (α k)
        * ∏ i ∈ C', BakerWustholz.modifiedHeight φ (α i) := by
    rw [hC'def]
    exact (Finset.mul_prod_erase Finset.univ _ hk_mem).symm
  have hne : lam φ β b' ≠ 0 := by rw [hlam_eq]; exact hΛ
  have hIH0 : BWHolds φ β := IH (n - 1) (by omega) β hβne
  have hIH := hIH0 b' B hB hb'B hne
  have hstep : BakerWustholz.C (n - 1) (Module.finrank ℚ K)
      ≤ BakerWustholz.C n (Module.finrank ℚ K) * BakerWustholz.modifiedHeight φ (α k) := by
    have h := bw_arith_C_pred n (Module.finrank ℚ K) hn1 hd1
    have hC' := hmod_ge k
    have hdk : ((Module.finrank ℚ K : ℝ)) ≠ 0 := ne_of_gt hdR
    calc BakerWustholz.C (n - 1) (Module.finrank ℚ K)
        = ((Module.finrank ℚ K : ℝ) * BakerWustholz.C (n - 1) (Module.finrank ℚ K))
            * (1 / (Module.finrank ℚ K : ℝ)) := by field_simp
      _ ≤ (BakerWustholz.C n (Module.finrank ℚ K)) * (1 / (Module.finrank ℚ K : ℝ)) :=
            mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (BakerWustholz.C n (Module.finrank ℚ K)) * BakerWustholz.modifiedHeight φ (α k) :=
            mul_le_mul_of_nonneg_left hC' hCnn
  have hP'nn : 0 ≤ ∏ j : Fin (n - 1), BakerWustholz.modifiedHeight φ (β j) :=
    Finset.prod_nonneg (fun j _ =>
      le_trans (by positivity : (0:ℝ) ≤ 1/(Module.finrank ℚ K :ℝ)) (hmod_ge (e j).1))
  have hMnn : 0 ≤ max (Real.log (B:ℝ)) (1 / (Module.finrank ℚ K : ℝ)) :=
    le_trans (by positivity : (0:ℝ) ≤ 1/(Module.finrank ℚ K :ℝ)) (le_max_right _ _)
  have hbound : BakerWustholz.C (n - 1) (Module.finrank ℚ K)
        * max (Real.log (B:ℝ)) (1 / (Module.finrank ℚ K : ℝ))
        * (∏ j : Fin (n - 1), BakerWustholz.modifiedHeight φ (β j))
      ≤ BakerWustholz.C n (Module.finrank ℚ K)
        * max (Real.log (B:ℝ)) (1 / (Module.finrank ℚ K : ℝ))
        * (∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i)) := by
    rw [hprod_split, ← hprod_eq]
    have hmul := mul_le_mul_of_nonneg_right hstep (mul_nonneg hMnn hP'nn)
    nlinarith [hmul]
  rw [hlam_eq] at hIH
  linarith [hIH, hbound]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_rank1_logK0_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `log (n!) ≤ n²` for every `n`: since `n! ≤ n^n` (`Nat.factorial_le_pow`) and
`log (n^n) = n log n ≤ n · n`. -/
private lemma bwLocal922_log_factorial_le_sq (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hpos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
    Real.log_le_log hpos hle
  rw [Real.log_pow] at h1
  have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self (Nat.cast_nonneg n)
  have h3 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
  linarith [h1, h3]

/-- For `n, d ≥ 1`, with `K₀ := (64nd)^{n-1} · n!/2^{n-1}`, we have `log K₀ ≤ (n-1)·64nd + n²`.
Proof sketch: `Real.log_mul` + `Real.log_pow` split `log K₀` into `(n-1)log(64nd) + log(n!/2^{n-1})`;
`log(64nd) ≤ 64nd` (`Real.log_le_self`); `log(n!/2^{n-1}) ≤ log(n!)` (`Real.log_le_log`, as `2^{n-1} ≥ 1`);
and `log(n!) = ∑_{i<n} log(i+1) ≤ ∑_{i<n} n = n²` since `i+1 ≤ n` and `log x ≤ x` (`Real.log_le_self`).
Complements `Work.BW.bw_rank1_logK0_num_le`. -/
theorem bw_rank1_logK0_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Real.log ((64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1))) ≤
      ((n : ℝ) - 1) * (64 * n * d : ℝ) + (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase_pos : (0 : ℝ) < (64 * n * d : ℝ) := by nlinarith [hn0, hd0]
  have hA : (0 : ℝ) < (64 * n * d : ℝ) ^ (n - 1) := pow_pos hbase_pos _
  have hnfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2pow : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hB : (0 : ℝ) < (n.factorial : ℝ) / 2 ^ (n - 1) := div_pos hnfact h2pow
  rw [Real.log_mul (ne_of_gt hA) (ne_of_gt hB), Real.log_pow]
  have hlogbase : Real.log (64 * n * d : ℝ) ≤ (64 * n * d : ℝ) :=
    Real.log_le_self (le_of_lt hbase_pos)
  have hn1_nonneg : (0 : ℝ) ≤ ((n : ℝ) - 1) := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  have hdiv : (n.factorial : ℝ) / 2 ^ (n - 1) ≤ (n.factorial : ℝ) := by
    apply div_le_self hnfact.le
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hstep2 : Real.log ((n.factorial : ℝ) / 2 ^ (n - 1)) ≤ (n : ℝ) ^ 2 :=
    le_trans (Real.log_le_log hB hdiv) (bwLocal922_log_factorial_le_sq n)
  rw [hcast]
  have hstep1 : ((n : ℝ) - 1) * Real.log (64 * n * d : ℝ) ≤ ((n : ℝ) - 1) * (64 * n * d : ℝ) :=
    mul_le_mul_of_nonneg_left hlogbase hn1_nonneg
  linarith [hstep1, hstep2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_rank1_K0_mul_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `n, d ≥ 1`: `3·d·((64nd)^{n-1}·n!/2^{n-1}) ≤ C(n,d)·log 2` where
`C(n,d) = 18(n+1)! n^{n+1} (32d)^{n+2} log(2nd)`.
Proof sketch: `(64nd)^{n-1}/2^{n-1} = (32nd)^{n-1}`, so the goal becomes
`3d(32nd)^{n-1}n! ≤ 18(n+1)!n^{n+1}(32d)^{n+2}log(2nd)log2`; divide by the positive common factor
`3d·(32nd)^{n-1}·n!` to reduce to `1 ≤ 6(n+1)n²·32³·d²·log(2nd)·log 2`, which holds since
`log(2nd) ≥ log 2 ≥ 2/3` (`Real.log_two_gt_d9`) and `(n+1) ≥ 2`, `n ≥ 1`, `d ≥ 1`. -/
theorem bw_rank1_K0_mul_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    3 * (d : ℝ) * ((64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1))) ≤
      BakerWustholz.C n d * Real.log 2 := by
  -- Step 1: `(64nd)^{n-1}/2^{n-1} = (32nd)^{n-1}`.
  have hL : 3 * (d : ℝ) * ((64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)))
      = 3 * (d : ℝ) * ((32 * n * d : ℝ) ^ (n - 1) * (n.factorial : ℝ)) := by
    have h64 : (64 * n * d : ℝ) = 2 * (32 * n * d : ℝ) := by ring
    rw [h64, mul_pow]
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
  -- Step 2: the residual factor `F = 6(n+1)n²32³d² log(2nd) log 2` is at least `1`.
  have hF : (1 : ℝ) ≤
      6 * ((n : ℝ) + 1) * (n : ℝ) ^ 2 * 32 ^ 3 * (d : ℝ) ^ 2 * Real.log (2 * n * d) *
        Real.log 2 := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hnR]
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hdR]
    have h2nd : (2 : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
    have hlog : (2 / 3 : ℝ) ≤ Real.log (2 * n * d) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2nd
      have h2 := Real.log_two_gt_d9
      linarith
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have h2 := Real.log_two_gt_d9
      linarith
    calc (1 : ℝ) ≤ 6 * 2 * 1 * 32 ^ 3 * 1 * (2 / 3) * (2 / 3) := by norm_num
      _ ≤ 6 * ((n : ℝ) + 1) * (n : ℝ) ^ 2 * 32 ^ 3 * (d : ℝ) ^ 2 *
            Real.log (2 * n * d) * Real.log 2 := by gcongr
  -- Step 3: the algebraic identity `P · F = C(n,d) · log 2`.
  have hPF : 3 * (d : ℝ) * ((32 * n * d : ℝ) ^ (n - 1) * (n.factorial : ℝ)) *
        (6 * ((n : ℝ) + 1) * (n : ℝ) ^ 2 * 32 ^ 3 * (d : ℝ) ^ 2 * Real.log (2 * n * d) *
          Real.log 2)
      = BakerWustholz.C n d * Real.log 2 := by
    have key : (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) =
        (32 * n * d : ℝ) ^ (n - 1) * ((n : ℝ) ^ 2 * (32 * (d : ℝ)) ^ 3) := by
      have e1 : n + 1 = (n - 1) + 2 := by omega
      have e2 : n + 2 = (n - 1) + 3 := by omega
      rw [e1, pow_add, e2, pow_add]
      rw [show (32 * n * d : ℝ) = (n : ℝ) * (32 * (d : ℝ)) by ring, mul_pow]
      ring
    have hmul : (18 : ℝ) * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) *
          (32 * (d : ℝ)) ^ (n + 2)
        = (18 : ℝ) * ((n + 1).factorial : ℝ) *
            ((32 * n * d : ℝ) ^ (n - 1) * ((n : ℝ) ^ 2 * (32 * (d : ℝ)) ^ 3)) := by
      rw [show (18 : ℝ) * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) *
              (32 * (d : ℝ)) ^ (n + 2)
            = 18 * ((n + 1).factorial : ℝ) *
              ((n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2)) by ring,
        key]
    rw [BakerWustholz.C, hmul, Nat.factorial_succ]
    push_cast
    ring
  rw [hL, ← hPF]
  exact le_mul_of_one_le_right (by positivity) hF

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_rank1_dpow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `n, d ≥ 1`: `3·d^{n+1}·log 2 ≤ C(n,d)·log 2`.
Proof sketch: it suffices to show `3·d^{n+1} ≤ C(n,d)` (`log 2 > 0`), and
`C(n,d) ≥ 18·2·1·(32d)^{n+2}·(2/3) = 12·(32d)^{n+2}` using `(n+1)! ≥ 2`, `n^{n+1} ≥ 1` and
`log(2nd) ≥ log 2 ≥ 2/3`; finally `12(32d)^{n+2} ≥ 3d^{n+1}` since `4·32^{n+2}·d ≥ 1`. -/
theorem bw_rank1_dpow_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    3 * (d : ℝ) ^ (n + 1) * Real.log 2 ≤ BakerWustholz.C n d * Real.log 2 := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : 0 ≤ Real.log 2 := le_of_lt hlog2pos
  have hD : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- `(n+1)! ≥ 2`
  have hfact : (2 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    have : (2 : ℕ) ≤ (n + 1).factorial := by
      calc (2 : ℕ) = Nat.factorial 2 := by norm_num
        _ ≤ Nat.factorial (n + 1) := Nat.factorial_le (by omega)
    exact_mod_cast this
  have hNpow : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ hN
  have hP : 0 ≤ (32 * (d : ℝ)) ^ (n + 2) := by positivity
  -- `log (2nd) ≥ log 2`
  have hlog : Real.log 2 ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  -- `C(n,d) ≥ 36·(32d)^{n+2}·log 2`
  have hmain : 36 * (32 * (d : ℝ)) ^ (n + 2) * Real.log 2 ≤ BakerWustholz.C n d := by
    unfold BakerWustholz.C
    have hA : (36 : ℝ) ≤ 18 * ↑(n + 1).factorial * (n : ℝ) ^ (n + 1) := by
      nlinarith [hfact, hNpow]
    calc 36 * (32 * (d : ℝ)) ^ (n + 2) * Real.log 2
        ≤ (18 * ↑(n + 1).factorial * (n : ℝ) ^ (n + 1)) * (32 * (d : ℝ)) ^ (n + 2) *
            Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hP) hlog2nn
      _ ≤ (18 * ↑(n + 1).factorial * (n : ℝ) ^ (n + 1)) * (32 * (d : ℝ)) ^ (n + 2) *
            Real.log (2 * (n : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  -- `3·d^{n+1} ≤ 36·(32d)^{n+2}·log 2` (`log 2 ≥ 1/2`)
  have hstep2 : 3 * (d : ℝ) ^ (n + 1) ≤ 36 * (32 * (d : ℝ)) ^ (n + 2) * Real.log 2 := by
    have hA : (d : ℝ) ^ (n + 1) ≤ (32 * (d : ℝ)) ^ (n + 2) := by
      have h1 : (d : ℝ) ^ (n + 1) ≤ (d : ℝ) ^ (n + 2) := pow_le_pow_right₀ hD (by omega)
      have h2 : (d : ℝ) ^ (n + 2) ≤ (32 * (d : ℝ)) ^ (n + 2) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) (n + 2)
      linarith
    have hL : (3 : ℝ) ≤ 36 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [hA, hP, hL]
  have hfinal : 3 * (d : ℝ) ^ (n + 1) ≤ BakerWustholz.C n d := le_trans hstep2 hmain
  exact mul_le_mul_of_nonneg_right hfinal hlog2nn

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_rank1_logK0_num_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `n, d ≥ 1`: `3·d^n·((n-1)·64nd + n²) ≤ C(n,d)·log 2`.
Proof sketch: `C(n,d)·log 2 ≥ 18·(n+1)!·n^{n+1}·(32d)^{n+2}·(2/3)·(2/3) = 8(n+1)!n^{n+1}(32d)^{n+2}`
(since `log(2nd) ≥ log 2 ≥ 2/3`, as `2nd ≥ 2`). Divide both sides by the positive `3·d^n`:
it suffices to show `(n-1)·64nd + n² ≤ (8/3)(n+1)!n^{n+1}32^{n+2}d²`, i.e.
`64n²d + n² ≤ (8/3)(n+1)!n^{n+1}32^{n+2}d²`; for `n ≥ 2` use `(n+1)! ≥ 6`, `n^{n+1} ≥ n²`, `32^{n+2} ≥ 32³`,
`d² ≥ d` to get RHS `≥ 524288·n²d ≥ 65n²d ≥ 64n²d + n²`; for `n = 1` the goal is `3d ≤ 16·32³·d³`. -/
theorem bw_rank1_logK0_num_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    3 * (d : ℝ) ^ n * (((n : ℝ) - 1) * (64 * n * d : ℝ) + (n : ℝ) ^ 2) ≤
      BakerWustholz.C n d * Real.log 2 := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hn0 : (0:ℝ) ≤ (n:ℝ) := le_trans zero_le_one hn1
  have hd0 : (0:ℝ) ≤ (d:ℝ) := le_trans zero_le_one hd1
  -- the two logarithms on the right are both at least `2/3`
  have hlog2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnd1 : (1:ℝ) ≤ (n:ℝ) * (d:ℝ) := by
    have h := mul_le_mul hn1 hd1 (by norm_num) hn0
    simpa using h
  have h2nd : (2:ℝ) ≤ 2 * (n:ℝ) * (d:ℝ) := by linarith [hnd1]
  have hlog_le : Real.log 2 ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) :=
    Real.log_le_log (by norm_num) h2nd
  have hlogpos : (0:ℝ) ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) :=
    le_trans (by norm_num) (le_trans hlog2 hlog_le)
  have hprod : (4:ℝ)/9 ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) * Real.log 2 := by
    have h := mul_le_mul (le_trans hlog2 hlog_le) hlog2 (by norm_num) hlogpos
    linarith [h]
  -- hence `C n d * log 2 ≥ 18·P·(4/9) = 8·P` where `P = (n+1)!·n^{n+1}·(32d)^{n+2}`
  have hC : 8 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) ≤
            BakerWustholz.C n d * Real.log 2 := by
    have h1 : 18 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) * ((4:ℝ)/9) ≤
              18 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) *
                (Real.log (2 * (n:ℝ) * (d:ℝ)) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    calc 8 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2))
        = 18 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) * ((4:ℝ)/9) := by ring
      _ ≤ 18 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) *
              (Real.log (2 * (n:ℝ) * (d:ℝ)) * Real.log 2) := h1
      _ = BakerWustholz.C n d * Real.log 2 := by unfold BakerWustholz.C; ring
  -- elementary lower bounds on the factorial and the powers
  have hf : (2:ℝ) ≤ ((n+1).factorial : ℝ) := by
    have h2n : (2:ℕ) ≤ n + 1 := by omega
    have h := Nat.factorial_le h2n
    norm_num at h
    exact_mod_cast h
  have hA : (1:ℝ) ≤ (n:ℝ)^(n-1) := one_le_pow₀ hn1
  have hB : (32768:ℝ) ≤ (32:ℝ)^(n+2) := by
    have h3n : (3:ℕ) ≤ n + 2 := by omega
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 32 by norm_num) h3n
    norm_num at h
    exact h
  have hdval : 64*(d:ℝ) + 1 ≤ (8/3) * 2 * 1 * 32768 * (d:ℝ)^2 := by
    have hdsq : (d:ℝ) ≤ (d:ℝ)^2 := by
      have h := mul_le_mul_of_nonneg_left hd1 hd0
      simpa [pow_two] using h
    nlinarith [hdsq, hd1]
  have hconst : (8/3) * 2 * 1 * 32768 * (d:ℝ)^2 ≤
      (8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) * (d:ℝ)^2 := by
    have hmul : (2:ℝ) * 1 * 32768 ≤ ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) := by
      have h21 : (2:ℝ) * 1 ≤ ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) :=
        mul_le_mul hf hA (by norm_num) (by positivity)
      calc (2:ℝ) * 1 * 32768 = ((2:ℝ)*1) * 32768 := rfl
        _ ≤ (((n+1).factorial : ℝ) * (n:ℝ)^(n-1)) * (32:ℝ)^(n+2) :=
              mul_le_mul h21 hB (by norm_num) (by positivity)
        _ = ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) := by ring
    have hpos : (0:ℝ) ≤ (8/3) * (d:ℝ)^2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hmul hpos
    calc (8/3) * 2 * 1 * 32768 * (d:ℝ)^2
        = ((8/3) * (d:ℝ)^2) * (2 * 1 * 32768) := by ring
      _ ≤ ((8/3) * (d:ℝ)^2) * (((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2)) := hh
      _ = (8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) * (d:ℝ)^2 := by ring
  have hQ : 64*(d:ℝ) + 1 ≤ (8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) * (d:ℝ)^2 :=
    le_trans hdval hconst
  -- the numerator `((n-1)·64nd + n²)` is at most `n²·(64d+1)`
  have hE : ((n:ℝ)-1)*(64*(n:ℝ)*(d:ℝ)) + (n:ℝ)^2 ≤ (n:ℝ)^2 * (64*(d:ℝ)+1) := by
    nlinarith [mul_nonneg hn0 hd0]
  have hsplit : (n:ℝ)^2 * (n:ℝ)^(n-1) = (n:ℝ)^(n+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hE2 : ((n:ℝ)-1)*(64*(n:ℝ)*(d:ℝ)) + (n:ℝ)^2 ≤
      (8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * (d:ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hQ (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)
    calc ((n:ℝ)-1)*(64*(n:ℝ)*(d:ℝ)) + (n:ℝ)^2
        ≤ (n:ℝ)^2 * (64*(d:ℝ)+1) := hE
      _ ≤ (n:ℝ)^2 * ((8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n-1) * (32:ℝ)^(n+2) * (d:ℝ)^2) := hmul
      _ = (8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * (d:ℝ)^2 := by
            rw [← hsplit]; ring
  have hfin : 3 * (d:ℝ)^n * (((n:ℝ)-1)*(64*(n:ℝ)*(d:ℝ)) + (n:ℝ)^2) ≤
              3 * (d:ℝ)^n * ((8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * (d:ℝ)^2) :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hdd : (d:ℝ)^(n+2) = (d:ℝ)^n * (d:ℝ)^2 := pow_add (d:ℝ) n 2
  have h32d : (32*(d:ℝ))^(n+2) = (32:ℝ)^(n+2) * (d:ℝ)^(n+2) := mul_pow _ _ _
  have hP_eq : ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2) =
               ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * (d:ℝ)^n * (d:ℝ)^2 := by
    rw [h32d, hdd]; ring
  have hfin2 : 3 * (d:ℝ)^n * ((8/3) * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * (d:ℝ)^2) =
               8 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) := by
    rw [hP_eq]; ring
  have hmain : 3 * (d:ℝ)^n * (((n:ℝ)-1)*(64*(n:ℝ)*(d:ℝ)) + (n:ℝ)^2) ≤
               8 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)) :=
    le_trans hfin (le_of_eq hfin2)
  exact le_trans hmain hC

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_arith_rank1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The rank-one arithmetic step of BW §11 (`r = 1`)

This file proves `Work.BW.bw_arith_rank1`, the purely numeric step that closes the rank-one
case of the Baker–Wüstholz argument. In the rank-one case the (relative) Liouville estimate
applied to the single auxiliary point `α'₁` gives a lower bound of the shape
`log ‖Λ‖ ≥ -(log d + log σ₁ + d σ₁ + d log 2)`; the lemma here shows that this quantity is
dominated by `C(n,d) · max(log B, 1/d) · P` as soon as `σ₁ ≤ κ(n,d,1,v,c) · P` and
`P ≥ d^{-n}` (the latter being the hypothesis on the product of the modified heights).

## Mathematical shape of the proof

Write `dℝ = (d:ℝ)`, `C = BakerWustholz.C n d`, `π = max (log B) (1/dℝ)`, and put

`K₀ := (64·n·d)^{n-1} · n!/2^{n-1}`  (≥ κ(n,d,1,v,c), since `min (c/2^v) 1 ≤ 1`).

Since `σ₁ ≤ K₀ P`, it is enough to bound `E + log P + dℝ·K₀·P` where
`E = log dℝ + log K₀ + dℝ log 2`. The key point is that `P` is allowed to range over
`[dℝ^{-n}, ∞)`, so the logarithm `log P` must be paid for by the *linear* term `A·P`,
`A := C π - dℝ K₀`. Two facts make this work:

* `A ≥ dℝ^n`, so the function `P ↦ E + log P - A P` is decreasing on `[dℝ^{-n}, ∞)`
  (elementary form: for `y = P dℝ^n ≥ 1`, `log y - (A/dℝ^n)(y-1) ≤ log y - (y-1) ≤ 0`);
  hence it suffices to check `P = dℝ^{-n}`, i.e. `dℝ^n (E - n log dℝ) ≤ A`;
* `dℝ^n (E - n log dℝ) ≤ dℝ^n (log K₀ + dℝ log 2) ≤ (1/3 + 1/3)·C log 2 ≤ A`,
  the last step using `3 dℝ K₀ ≤ C log 2`.

The four arithmetic inequalities used above are proved in the sibling files
`bw_rank1_logK0_le`, `bw_rank1_logK0_num_le`, `bw_rank1_K0_mul_le`, `bw_rank1_dpow_le`.
-/

namespace Work.BW

open Complex

/-- `2^(n-1) ≤ n!` for every `n` (each factor of `n!` after the first is at least `2`). -/
private lemma bwLocal926_two_pow_sub_one_le_factorial : ∀ n : ℕ, 2 ^ (n - 1) ≤ n.factorial
  | 0 => by decide
  | 1 => by decide
  | (n + 2) => by
      have ih := bwLocal926_two_pow_sub_one_le_factorial (n + 1)
      have h : n + 2 - 1 = (n + 1 - 1) + 1 := by omega
      calc 2 ^ (n + 2 - 1) = 2 * 2 ^ (n + 1 - 1) := by rw [h, pow_succ]; ring
        _ ≤ 2 * (n + 1).factorial := Nat.mul_le_mul_left 2 ih
        _ ≤ (n + 2).factorial := by
            rw [Nat.factorial_succ]
            exact Nat.mul_le_mul_right _ (by omega)

/-- Positivity of the Baker–Wüstholz constant for `n, d ≥ 1`. -/
private lemma bwLocal926_Cpos (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) : 0 < BakerWustholz.C n d := by
  have hlog : 0 < Real.log (2 * (n : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have h1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < ((n : ℝ)) ^ (n + 1) := by
    apply pow_pos; exact_mod_cast hn
  have h3 : (0 : ℝ) < 32 * (d : ℝ) := by
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have h4 : (0 : ℝ) < (32 * (d : ℝ)) ^ (n + 2) := pow_pos h3 _
  unfold BakerWustholz.C
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h4) hlog

theorem bw_arith_rank1 (n d v : ℕ) (c σ₁ P : ℝ) (B : ℕ)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hc : 1 < c) (hP : 0 < P) (hPn : (d : ℝ) ^ (-(n : ℤ)) ≤ P)
    (hB : 2 ≤ B) (hσ : σ₁ ≤ kappa n d 1 v c * P) (hσpos : 0 < σ₁) :
    Real.log d + Real.log σ₁ + d * σ₁ + d * Real.log 2 ≤
      BakerWustholz.C n d * max (Real.log B) (1 / (d : ℝ)) * P := by
  have hnR1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hdR1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hnRpos : (0:ℝ) < (n:ℝ) := by linarith
  have hdRpos : (0:ℝ) < (d:ℝ) := by linarith
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : (0:ℝ) < c := by linarith
  -- `K₀`, the `v`- and `c`-independent bound for `κ(n,d,1,v,c)`
  set K : ℝ := (64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)) with hK
  have h64pos : (0:ℝ) < (64 * n * d : ℝ) := by positivity
  have hKpos : 0 < K := by
    rw [hK]
    exact mul_pos (pow_pos h64pos _)
      (div_pos (by exact_mod_cast Nat.factorial_pos n) (by positivity))
  -- `κ(n,d,1,v,c) ≤ K₀` because `min (c/2^v) 1 ≤ 1`
  have hκK : kappa n d 1 v c ≤ K := by
    rw [hK, kappa]
    have hmin : min (c / 2 ^ v) 1 ≤ 1 := min_le_right _ _
    have hnn : (0:ℝ) ≤ (64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)) := by
      positivity
    calc (64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)) * min (c / 2 ^ v) 1
        ≤ (64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hmin hnn
      _ = (64 * n * d : ℝ) ^ (n - 1) * ((n.factorial : ℝ) / 2 ^ (n - 1)) := mul_one _
  have hσKP : σ₁ ≤ K * P := le_trans hσ (mul_le_mul_of_nonneg_right hκK (le_of_lt hP))
  have hlogσ : Real.log σ₁ ≤ Real.log K + Real.log P := by
    have h1 : Real.log σ₁ ≤ Real.log (K * P) := Real.log_le_log hσpos hσKP
    rwa [Real.log_mul (ne_of_gt hKpos) (ne_of_gt hP)] at h1
  have hdσ : (d:ℝ) * σ₁ ≤ ((d:ℝ) * K) * P := by
    calc (d:ℝ) * σ₁ ≤ (d:ℝ) * (K * P) := mul_le_mul_of_nonneg_left hσKP (le_of_lt hdRpos)
      _ = ((d:ℝ) * K) * P := by ring
  -- `n!/2^{n-1} ≥ 1` and `d^{n-1} ≤ K₀`
  have hfact : 2 ^ (n - 1) ≤ n.factorial := bwLocal926_two_pow_sub_one_le_factorial n
  have hfact1 : (1:ℝ) ≤ (n.factorial : ℝ) / 2 ^ (n - 1) := by
    have h2 : (2:ℝ)^(n-1) ≤ (n.factorial:ℝ) := by exact_mod_cast hfact
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(n-1))]
    simpa using h2
  have hdn_le_K : (d:ℝ)^(n-1) ≤ K := by
    rw [hK]
    have hle1 : (d:ℝ)^(n-1) ≤ (64 * n * d : ℝ)^(n-1) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [hnR1, hdR1]
    exact le_trans hle1 (le_mul_of_one_le_right (by positivity) hfact1)
  have hdn_decomp : (d:ℝ)^n = (d:ℝ)^(n-1) * (d:ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  have hdn_le_2dK : (d:ℝ)^n ≤ 2 * ((d:ℝ) * K) := by
    rw [hdn_decomp]
    have h1 : (d:ℝ)^(n-1) * (d:ℝ) ≤ (d:ℝ) * K := by
      calc (d:ℝ)^(n-1) * (d:ℝ) ≤ K * (d:ℝ) :=
            mul_le_mul_of_nonneg_right hdn_le_K (by positivity)
        _ = (d:ℝ) * K := by ring
    nlinarith [h1, hdRpos, hKpos]
  -- the two lower bounds on `π = max (log B) (1/d)`
  have hπge : Real.log 2 ≤ max (Real.log B) (1/(d:ℝ)) :=
    le_trans (Real.log_le_log (by norm_num) (by exact_mod_cast hB)) (le_max_left _ _)
  have hCpos : 0 < BakerWustholz.C n d := bwLocal926_Cpos n d hn hd
  have hCpi : BakerWustholz.C n d * Real.log 2
      ≤ BakerWustholz.C n d * max (Real.log B) (1/(d:ℝ)) :=
    mul_le_mul_of_nonneg_left hπge (le_of_lt hCpos)
  -- the four arithmetic inputs
  have A1 := bw_rank1_K0_mul_le n d hn hd
  have A2 := bw_rank1_dpow_le n d hn hd
  have A3 := bw_rank1_logK0_num_le n d hn hd
  have A4 := bw_rank1_logK0_le n d hn hd
  set A : ℝ := BakerWustholz.C n d * max (Real.log B) (1/(d:ℝ)) - (d:ℝ) * K with hA
  have hA_ge : (d:ℝ)^n ≤ A := by
    rw [hA]
    linarith [hCpi, A1, hdn_le_2dK]
  have hA_pos : 0 < A := lt_of_lt_of_le (pow_pos hdRpos n) hA_ge
  have hA_lb : (2/3) * (BakerWustholz.C n d * Real.log 2) ≤ A := by
    rw [hA]
    linarith [hCpi, A1]
  -- `d^n (log K₀ + d log 2) ≤ A`
  have hmain : (d:ℝ)^n * (Real.log K + (d:ℝ) * Real.log 2) ≤ A := by
    have h1 : (d:ℝ)^n * Real.log K ≤ (1/3) * (BakerWustholz.C n d * Real.log 2) := by
      have hlog : Real.log K ≤ ((n:ℝ) - 1) * (64 * n * d : ℝ) + (n:ℝ)^2 := by rw [hK]; exact A4
      have h2 : (d:ℝ)^n * Real.log K
          ≤ (d:ℝ)^n * (((n:ℝ)-1)*(64*n*d:ℝ) + (n:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      linarith [h2, A3]
    have h2 : (d:ℝ)^n * ((d:ℝ) * Real.log 2) ≤ (1/3) * (BakerWustholz.C n d * Real.log 2) := by
      have h2' := A2
      rw [pow_succ] at h2'
      linarith [h2']
    calc (d:ℝ)^n * (Real.log K + (d:ℝ) * Real.log 2)
        = (d:ℝ)^n * Real.log K + (d:ℝ)^n * ((d:ℝ) * Real.log 2) := by ring
      _ ≤ (1/3) * (BakerWustholz.C n d * Real.log 2) + (1/3) * (BakerWustholz.C n d * Real.log 2) := by
            linarith
      _ ≤ A := by linarith [hA_lb]
  -- `d^n (E - n log d) ≤ A`
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hdR1
  have hconst : (d:ℝ)^n * (Real.log d + Real.log K + (d:ℝ) * Real.log 2 - (n:ℝ) * Real.log d) ≤ A := by
    have hle : Real.log d + Real.log K + (d:ℝ) * Real.log 2 - (n:ℝ) * Real.log d ≤
        Real.log K + (d:ℝ) * Real.log 2 := by nlinarith [hlogd, hnR1]
    exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) hmain
  have hx : (0:ℝ) < (d:ℝ)^n := pow_pos hdRpos n
  have hEx : Real.log d + Real.log K + (d:ℝ)*Real.log 2 - (n:ℝ)*Real.log d ≤
      A * ((d:ℝ)^n)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hconst (by positivity : (0:ℝ) ≤ ((d:ℝ)^n)⁻¹)
    have hid : (d:ℝ)^n * (Real.log d + Real.log K + (d:ℝ)*Real.log 2 - (n:ℝ)*Real.log d) * ((d:ℝ)^n)⁻¹
        = Real.log d + Real.log K + (d:ℝ)*Real.log 2 - (n:ℝ)*Real.log d := by
      rw [mul_assoc,
        mul_comm (Real.log d + Real.log K + (d:ℝ)*Real.log 2 - (n:ℝ)*Real.log d) ((d:ℝ)^n)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hx), one_mul]
    rwa [hid] at h
  have hPn' : ((d:ℝ)^n)⁻¹ ≤ P := by
    have h := hPn
    rwa [zpow_neg, zpow_natCast] at h
  have hy1 : 1 ≤ P * (d:ℝ)^n := by
    have h := mul_le_mul_of_nonneg_right hPn' (le_of_lt hx)
    rwa [inv_mul_cancel₀ (ne_of_gt hx)] at h
  have hlogP : Real.log P + (n:ℝ) * Real.log d = Real.log (P * (d:ℝ)^n) := by
    rw [Real.log_mul (ne_of_gt hP) (ne_of_gt hx), Real.log_pow]
  have hxy : ((d:ℝ)^n)⁻¹ * (P * (d:ℝ)^n) = P := by
    rw [← mul_assoc, mul_comm ((d:ℝ)^n)⁻¹ P, mul_assoc, inv_mul_cancel₀ (ne_of_gt hx), mul_one]
  have hAx : 1 ≤ A * ((d:ℝ)^n)⁻¹ := by
    have h1 : (d:ℝ)^n * ((d:ℝ)^n)⁻¹ ≤ A * ((d:ℝ)^n)⁻¹ :=
      mul_le_mul_of_nonneg_right hA_ge (by positivity)
    rwa [mul_inv_cancel₀ (ne_of_gt hx)] at h1
  -- the `P`-dependent step: `E + log P ≤ A P`
  have hAP : Real.log d + Real.log K + (d:ℝ) * Real.log 2 + Real.log P ≤ A * P := by
    set y : ℝ := P * (d:ℝ)^n with hy
    have hy1' : 1 ≤ y := hy1
    have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hmul : y - 1 ≤ A * ((d:ℝ)^n)⁻¹ * (y - 1) := by
      have hnn : (0:ℝ) ≤ y - 1 := by linarith
      calc y - 1 = 1 * (y - 1) := by ring
        _ ≤ A * ((d:ℝ)^n)⁻¹ * (y - 1) := mul_le_mul_of_nonneg_right hAx hnn
    have hEid : Real.log d + Real.log K + (d:ℝ) * Real.log 2 + Real.log P
        = (Real.log d + Real.log K + (d:ℝ) * Real.log 2 - (n:ℝ) * Real.log d) + Real.log y := by
      rw [← hlogP]; ring
    have hAPeq : A * P = A * ((d:ℝ)^n)⁻¹ * y := by
      rw [← hxy]; ring
    rw [hEid, hAPeq]
    linarith [hEx, hlogy, hmul]
  have hmain1 : Real.log d + Real.log σ₁ + (d:ℝ)*σ₁ + (d:ℝ)*Real.log 2 ≤
      (Real.log d + Real.log K + (d:ℝ)*Real.log 2) + Real.log P + ((d:ℝ)*K)*P := by
    linarith [hlogσ, hdσ]
  calc Real.log d + Real.log σ₁ + (d:ℝ)*σ₁ + (d:ℝ)*Real.log 2
      ≤ (Real.log d + Real.log K + (d:ℝ)*Real.log 2) + Real.log P + ((d:ℝ)*K)*P := hmain1
    _ = ((Real.log d + Real.log K + (d:ℝ) * Real.log 2) + Real.log P) + ((d:ℝ)*K)*P := by ring
    _ ≤ A*P + ((d:ℝ)*K)*P := by linarith [hAP]
    _ = (A + (d:ℝ)*K) * P := by ring
    _ = BakerWustholz.C n d * max (Real.log B) (1/(d:ℝ)) * P := by rw [hA]; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_norm_ratCast_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem log_norm_ratCast_ge {n v d : ℕ} (hd : 1 ≤ d) {b : Fin n → ℤ} {L : Fin 1 → Fin n → ℤ}
    (q : ℚ) (σ : ℝ) (hσ : 0 < σ)
    (hrel : ∀ i, (b i : ℚ) = q * (L 0 i : ℚ))
    (hb : ∃ i, b i ≠ 0)
    (hL : ∑ i, |((L 0 i : ℤ) : ℝ)| * (1 / (d : ℝ)) ≤ 2 ^ v * σ) :
    Real.log ‖(q : ℂ)‖ ≥ -((v : ℝ) * Real.log 2 + Real.log σ + Real.log d) := by
  obtain ⟨i, hi⟩ := hb
  -- Some coefficient L 0 i is nonzero, so the sum S is strictly positive.
  have hLi_ne : L 0 i ≠ 0 := by
    intro h
    have : (b i : ℚ) = 0 := by rw [hrel i, h]; simp
    exact hi (by exact_mod_cast this)
  have hrelR : (b i : ℝ) = (q : ℝ) * (L 0 i : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (hrel i)
    push_cast at h
    exact h
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hSpos : 0 < ∑ j, |((L 0 j : ℤ) : ℝ)| := by
    have h1 : (0:ℝ) < |((L 0 i : ℤ) : ℝ)| := by
      rw [abs_pos]; exact_mod_cast hLi_ne
    have hle : |((L 0 i : ℤ) : ℝ)| ≤ ∑ j, |((L 0 j : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun j => |((L 0 j : ℤ) : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hL' : (∑ j, |((L 0 j : ℤ) : ℝ)|) * (1 / (d:ℝ)) ≤ 2^v * σ := by
    rw [Finset.sum_mul]; exact hL
  have hdiv : (∑ j, |((L 0 j : ℤ) : ℝ)|) / (d:ℝ) ≤ 2^v * σ := by
    rw [div_eq_mul_one_div]; exact hL'
  have hSle : ∑ j, |((L 0 j : ℤ) : ℝ)| ≤ (d:ℝ) * 2^v * σ := by
    have h' := (div_le_iff₀ hdpos).mp hdiv
    calc ∑ j, |((L 0 j : ℤ) : ℝ)| ≤ (2^v * σ) * (d:ℝ) := h'
      _ = (d:ℝ) * 2^v * σ := by ring
  have hqS : 1 ≤ |(q:ℝ)| * (∑ j, |((L 0 j : ℤ) : ℝ)|) := by
    have hb1 : (1:ℝ) ≤ |(b i : ℝ)| := by
      have := Int.one_le_abs hi
      exact_mod_cast this
    have habs : |(b i : ℝ)| ≤ |(q:ℝ)| * (∑ j, |((L 0 j : ℤ) : ℝ)|) := by
      rw [hrelR, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => |((L 0 j : ℤ) : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
    linarith
  have hq_lower : 1 / (∑ j, |((L 0 j : ℤ) : ℝ)|) ≤ |(q:ℝ)| := (div_le_iff₀ hSpos).mpr hqS
  have hd2s_pos : (0:ℝ) < (d:ℝ) * 2^v * σ := by positivity
  have hle2 : 1 / ((d:ℝ) * 2^v * σ) ≤ 1 / (∑ j, |((L 0 j : ℤ) : ℝ)|) :=
    one_div_le_one_div_of_le hSpos hSle
  have hbound : 1 / ((d:ℝ) * 2^v * σ) ≤ |(q:ℝ)| := le_trans hle2 hq_lower
  have hxpos : (0:ℝ) < 1 / ((d:ℝ) * 2^v * σ) := one_div_pos.mpr hd2s_pos
  have hlog : Real.log (1 / ((d:ℝ) * 2^v * σ)) ≤ Real.log |(q:ℝ)| :=
    Real.log_le_log hxpos hbound
  have hlhs : Real.log (1 / ((d:ℝ) * 2^v * σ)) =
      -((v:ℝ) * Real.log 2 + Real.log σ + Real.log d) := by
    have hd0 : (d:ℝ) ≠ 0 := ne_of_gt hdpos
    have hs0 : σ ≠ 0 := ne_of_gt hσ
    have h2v0 : (2:ℝ)^v ≠ 0 := by positivity
    calc Real.log (1 / ((d:ℝ) * 2^v * σ))
        = - Real.log ((d:ℝ) * 2^v * σ) := by rw [one_div, Real.log_inv]
      _ = - (Real.log ((d:ℝ) * 2^v) + Real.log σ) := by
            rw [Real.log_mul (x := (d:ℝ)*2^v) (y := σ) (by positivity) hs0]
      _ = - ((Real.log d + Real.log ((2:ℝ)^v)) + Real.log σ) := by
            rw [Real.log_mul (x := (d:ℝ)) (y := (2:ℝ)^v) hd0 h2v0]
      _ = -((v:ℝ) * Real.log 2 + Real.log σ + Real.log d) := by
            rw [Real.log_pow]; ring
  have hnorm : ‖(q:ℂ)‖ = |(q:ℝ)| := by
    rw [show (q:ℂ) = ((q:ℝ):ℂ) by norm_num]
    simp
  rw [hnorm, ← hlhs]
  exact hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_norm_factor_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem log_norm_factor_ge {q : ℚ} {Θ : ℂ} {v : ℕ} {d σ : ℝ}
    (hqne : q ≠ 0) (hΘne : Θ ≠ 0)
    (hqd : Real.log ‖(q : ℂ)‖ ≥ -((v : ℝ) * Real.log 2 + Real.log σ + Real.log d))
    (hΘ : Real.log ‖Θ‖ ≥ -(d * σ + d * Real.log 2)) :
    Real.log ‖(q : ℂ) * (2 : ℂ) ^ v * Θ‖ ≥
      -(Real.log d + Real.log σ + d * σ + d * Real.log 2) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqne
  have hpow : (2 : ℂ) ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA : ‖(q : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hqC
  have hB : ‖(2 : ℂ) ^ v‖ ≠ 0 := norm_ne_zero_iff.mpr hpow
  have hC : ‖Θ‖ ≠ 0 := norm_ne_zero_iff.mpr hΘne
  rw [norm_mul, norm_mul]
  rw [Real.log_mul (mul_ne_zero hA hB) hC, Real.log_mul hA hB]
  have hlog2 : Real.log ‖(2 : ℂ) ^ v‖ = (v : ℝ) * Real.log 2 := by
    rw [norm_pow, Real.log_pow]; norm_num
  rw [hlog2]
  linarith [hqd, hΘ]

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_norm_lamP_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Lower bound for `log ‖Θ‖` from the modified height.**

If `Θ` is a logarithm of `φ α'` (`α' ≠ 0`, `Θ ≠ 0`) whose modified height `hmod α' Θ` is at
most `σ`, then `log ‖Θ‖ ≥ -(d σ + d log 2)`, where `d = [K : ℚ]`.

This is the one-term case of the Liouville estimate `liouville_logForm`: the modified-height
bound gives the height bound `h(α') ≤ d σ`, and the Liouville estimate for the single form
`Θ = 1 · Θ` gives `log ‖Θ‖ ≥ -h(α') - d log 2`. -/
theorem log_norm_lamP_ge {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α' : K) (Θ : ℂ) (σ : ℝ)
    (hΘ : Complex.exp Θ = φ α') (hα' : α' ≠ 0) (hΘne : Θ ≠ 0)
    (hmodle : hmod α' Θ ≤ σ) :
    Real.log ‖Θ‖ ≥ -((Module.finrank ℚ K : ℝ) * σ + (Module.finrank ℚ K : ℝ) * Real.log 2) := by
  have hdpos : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hle : Height.logHeight₁ α' / (Module.finrank ℚ K : ℝ) ≤ σ := by
    rw [hmod] at hmodle
    exact le_trans (le_max_left _ _) hmodle
  have hmul : Height.logHeight₁ α' ≤ (Module.finrank ℚ K : ℝ) * σ := by
    have h := (div_le_iff₀ hdpos).mp hle
    linarith
  have hliou := liouville_logForm φ (fun _ : Fin 1 => α') (fun _ => hα')
      (fun _ => Θ) (fun _ => hΘ) (fun _ => 1) (by simpa using hΘne)
  have hliou' : Real.log ‖Θ‖ ≥
      -Height.logHeight₁ α' - (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    simpa using hliou
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_rank_one_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- The modified height is at least `1/d`. -/
lemma one_div_finrank_le_modifiedHeight_bw {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (β : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ β := by
  simp only [BakerWustholz.modifiedHeight]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- BW §11, the case of minimal rank `r = 1` (p. 36). If `b` lies in the span of a single row `L`
of an integer matrix and `BH` holds at rank `1`, then `Λ = q·2^v·λ₁` with `|q| ≥ 1/(d 2^v σ₁)`, and
Liouville's estimate applied to the single logarithm `λ₁` of `α'₁` bounds `log|Λ|` below by
`-C(n,d)·max(log B, 1/d)·∏h'(α)`. -/
theorem bw_rank_one_bound {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) {B : ℕ} (hB : 2 ≤ B) (hΛ : lam φ α b ≠ 0)
    (v : ℕ) (L : Fin 1 → Fin n → ℤ) (α' : Fin 1 → K) (σ : Fin 1 → ℝ) (c : ℝ) (hc : 1 < c)
    (hBH : BH φ α b v c 1 L α' σ) :
    Real.log ‖lam φ α b‖ ≥
      -(BakerWustholz.C n (Module.finrank ℚ K) * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    exact absurd (by simp [lam]) hΛ
  have hn1 : 1 ≤ n := hnpos
  obtain ⟨_hlin, hspan, hα', _hkc, hσpos, hσb1, hσb2, hσprod⟩ := hBH
  -- degree
  have hd1 : 1 ≤ Module.finrank ℚ K := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  have hdR : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  set Θ : ℂ := lamP φ α v L 0 with hΘdef
  -- (1) `b` is a rational multiple of the single row `L 0`
  have hrange : Set.range (fun j : Fin 1 => fun i : Fin n => ((L j i : ℤ) : ℚ))
      = {(fun i : Fin n => ((L 0 i : ℤ) : ℚ))} := by
    ext x
    constructor
    · rintro ⟨j, hj⟩
      rw [Set.mem_singleton_iff, ← hj]
      congr 1
      exact Subsingleton.elim j 0
    · rintro hx
      exact ⟨0, hx.symm⟩
  have hspan' : (fun i : Fin n => ((b i : ℤ) : ℚ)) ∈
      Submodule.span ℚ {(fun i : Fin n => ((L 0 i : ℤ) : ℚ))} := by
    rw [← hrange]; exact hspan
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hspan'
  have hqrel : ∀ i, (b i : ℚ) = q * (L 0 i : ℚ) := by
    intro i
    have h := congrFun hq i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simpa using h.symm
  have hbiC : ∀ i, (b i : ℂ) = (q : ℂ) * ((L 0 i : ℤ) : ℂ) := by
    intro i
    have : ((b i : ℚ) : ℂ) = (q : ℂ) * ((L 0 i : ℚ) : ℂ) := by
      rw [hqrel i]; push_cast; ring
    simpa using this
  -- (2) `Λ = q · 2^v · Θ`
  have hS : (∑ i, ((L 0 i : ℤ) : ℂ) * Complex.log (φ (α i)))
      = (2 : ℂ) ^ v * Θ := by
    have h2v : ((2 : ℂ) ^ v) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hΘdef, lamP]
    rw [← mul_assoc, mul_inv_cancel₀ h2v, one_mul]
  have hlam_factor : lam φ α b = (q : ℂ) * (2 : ℂ) ^ v * Θ := by
    simp only [lam]
    calc ∑ i, (b i : ℂ) * Complex.log (φ (α i))
        = ∑ i, ((q : ℂ) * ((L 0 i : ℤ) : ℂ)) * Complex.log (φ (α i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hbiC i]
      _ = (q : ℂ) * ∑ i, ((L 0 i : ℤ) : ℂ) * Complex.log (φ (α i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (q : ℂ) * (2 : ℂ) ^ v * Θ := by rw [hS]; ring
  -- (3) nonzero-ness
  have hb : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [lam, h])
  obtain ⟨i₀, hi₀⟩ := hb
  have hqne : q ≠ 0 := by
    intro hq0
    refine hi₀ ?_
    have h := hqrel i₀
    rw [hq0, zero_mul] at h
    exact_mod_cast h
  have hΘne : Θ ≠ 0 := by
    intro hΘ0
    exact hΛ (by rw [hlam_factor, hΘ0, mul_zero])
  -- (4) lower bound for `‖q‖`
  have hLbound : ∑ i, |((L 0 i : ℤ) : ℝ)| * (1 / (Module.finrank ℚ K : ℝ)) ≤ 2 ^ v * σ 0 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hσb2 0)
    exact mul_le_mul_of_nonneg_left (one_div_finrank_le_modifiedHeight_bw φ (α i)) (abs_nonneg _)
  have hq_ge : Real.log ‖(q : ℂ)‖ ≥
      -((v : ℝ) * Real.log 2 + Real.log (σ 0) + Real.log (Module.finrank ℚ K : ℝ)) :=
    log_norm_ratCast_ge hd1 q (σ 0) (hσpos 0) hqrel ⟨i₀, hi₀⟩ hLbound
  -- (5) lower bound for `‖Θ‖`
  have hΘ_ge : Real.log ‖Θ‖ ≥
      -((Module.finrank ℚ K : ℝ) * (σ 0) + (Module.finrank ℚ K : ℝ) * Real.log 2) :=
    log_norm_lamP_ge φ (α' 0) Θ (σ 0)
      (by rw [hΘdef]; exact (hα' 0).2) (hα' 0).1 hΘne (by rw [hΘdef]; exact hσb1 0)
  -- (6) assemble
  have hmain := log_norm_factor_ge hqne hΘne hq_ge hΘ_ge
  rw [← hlam_factor] at hmain
  -- (7) arithmetic
  have hPpos : 0 < ∏ i, BakerWustholz.modifiedHeight φ (α i) :=
    Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (div_pos one_pos hdR) (one_div_finrank_le_modifiedHeight_bw φ (α i))
  have hPn : ((Module.finrank ℚ K : ℝ)) ^ (-(n : ℤ))
      ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
    have hbase : (∏ _i : Fin n, (1 / (Module.finrank ℚ K : ℝ)))
        ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (div_pos one_pos hdR))
        (fun i _ => one_div_finrank_le_modifiedHeight_bw φ (α i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow] at hbase
    rw [zpow_neg, zpow_natCast]
    exact hbase
  have hσle : σ 0 ≤ kappa n (Module.finrank ℚ K) 1 v c
      * ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
    simpa [Fin.prod_univ_one] using hσprod
  have harith := bw_arith_rank1 n (Module.finrank ℚ K) v c (σ 0)
    (∏ i, BakerWustholz.modifiedHeight φ (α i)) B hn1 hd1 hc hPpos hPn hB hσle (hσpos 0)
  linarith [hmain, harith]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_arith_kappa -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The purely arithmetic core of the `κ'·κ ≤ C(n,d)` estimate: dropping the
`min`/`max` pair `≤ 1`, the two constants combine to
`(9/4)(n+1) r^{r+1} (64d)^{r+2} log(2rd) (64nd)^{n-r} n!/2^{n-1}`, which equals
`18 (n+1) n! n^{n-r} (32d)^{n+2} · (r^{r+1} log(2rd))` and is dominated by
`C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)` because `r ≤ n`. -/
private lemma bwLocal931_bw_arith_core (n d r : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    (9 / 4 : ℝ) * ((n : ℝ) + 1) * (r : ℝ) ^ (r + 1) * (64 * (d : ℝ)) ^ (r + 2) *
        Real.log (2 * (r : ℝ) * (d : ℝ)) *
      ((64 * (n : ℝ) * (d : ℝ)) ^ (n - r) * ((n.factorial : ℝ) / 2 ^ (n - 1)))
    ≤ 18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) *
        Real.log (2 * (n : ℝ) * (d : ℝ)) := by
  -- Combine the two power towers: `(64d)^{r+2} (64nd)^{n-r} = 2^{n+2} (32d)^{n+2} n^{n-r}`.
  have hprod : (64 * (d:ℝ))^(r+2) * (64 * (n:ℝ) * (d:ℝ))^(n-r)
      = (2:ℝ)^(n+2) * (32 * (d:ℝ))^(n+2) * (n:ℝ)^(n-r) := by
    have h1 : (64 * (d:ℝ))^(r+2) = (64:ℝ)^(r+2) * (d:ℝ)^(r+2) := by rw [mul_pow]
    have h2 : (64 * (n:ℝ) * (d:ℝ))^(n-r) = (64:ℝ)^(n-r) * (n:ℝ)^(n-r) * (d:ℝ)^(n-r) := by
      rw [mul_pow, mul_pow]
    have h3 : (32 * (d:ℝ))^(n+2) = (32:ℝ)^(n+2) * (d:ℝ)^(n+2) := by rw [mul_pow]
    have h64' : (64:ℝ)^(n+2) = (2:ℝ)^(n+2) * (32:ℝ)^(n+2) := by
      rw [show (64:ℝ) = 2*32 by norm_num, mul_pow]
    have h64 : (64:ℝ)^(r+2) * (64:ℝ)^(n-r) = (64:ℝ)^(n+2) := by
      rw [← pow_add]; congr 1; omega
    have hd : (d:ℝ)^(r+2) * (d:ℝ)^(n-r) = (d:ℝ)^(n+2) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, h3]
    have hrearr : (64:ℝ)^(r+2) * (d:ℝ)^(r+2) * ((64:ℝ)^(n-r) * (n:ℝ)^(n-r) * (d:ℝ)^(n-r))
        = ((64:ℝ)^(r+2) * (64:ℝ)^(n-r)) * ((d:ℝ)^(r+2)*(d:ℝ)^(n-r)) * (n:ℝ)^(n-r) := by ring
    rw [hrearr, h64, hd, h64']
    ring
  -- Merge the `2`-powers.
  have hcancel : (2:ℝ)^(n+2) * ((n.factorial:ℝ)/2^(n-1)) = 8 * (n.factorial:ℝ) := by
    rw [show (2:ℝ)^(n+2) = 2^(n-1) * 2^3 by
          rw [show n + 2 = (n-1) + 3 by omega, pow_add]]
    have hne : (2:ℝ)^(n-1) ≠ 0 := by positivity
    field_simp
    ring
  have hfac : ((n+1).factorial : ℝ) = ((n:ℝ)+1) * (n.factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hN : (n:ℝ)^(n+1) = (n:ℝ)^(n-r) * (n:ℝ)^(r+1) := by rw [← pow_add]; congr 1; omega
  -- The monotone core: `r^{r+1} log(2rd) ≤ n^{r+1} log(2nd)`.
  have hlogmono : Real.log (2*(r:ℝ)*(d:ℝ)) ≤ Real.log (2*(n:ℝ)*(d:ℝ)) := by
    apply Real.log_le_log
    · have hr1' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
      have hd1' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      nlinarith
    · have hr2' : (r:ℝ) ≤ (n:ℝ) := by exact_mod_cast hr2
      have hdnn : (0:ℝ) ≤ (d:ℝ) := by positivity
      nlinarith
  have hlogpos : 0 ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
    apply Real.log_nonneg
    have hr1' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
    have hd1' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hRN : (r:ℝ)^(r+1) ≤ (n:ℝ)^(r+1) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr2) (r+1)
  have hcore : (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)) ≤
      (n:ℝ)^(r+1) * Real.log (2*(n:ℝ)*(d:ℝ)) :=
    mul_le_mul hRN hlogmono hlogpos (by positivity)
  -- Rewrite the left-hand side into the shape `18 (n+1) n! n^{n-r} (32d)^{n+2} · r^{r+1}log(2rd)`.
  have hL1 : (9 / 4 : ℝ) * ((n : ℝ) + 1) * (r : ℝ) ^ (r + 1) * (64 * (d : ℝ)) ^ (r + 2) *
        Real.log (2 * (r : ℝ) * (d : ℝ)) *
      ((64 * (n : ℝ) * (d : ℝ)) ^ (n - r) * ((n.factorial : ℝ) / 2 ^ (n - 1)))
      = (9/4) * ((n:ℝ)+1) * (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ))
          * ((64*(d:ℝ))^(r+2) * (64*(n:ℝ)*(d:ℝ))^(n-r)) * ((n.factorial:ℝ)/2^(n-1)) := by ring
  rw [hL1, hprod]
  have hL2 : (9/4) * ((n:ℝ)+1) * (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ))
          * ((2:ℝ)^(n+2) * (32*(d:ℝ))^(n+2) * (n:ℝ)^(n-r)) * ((n.factorial:ℝ)/2^(n-1))
        = (9/4) * ((n:ℝ)+1) * ((r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)))
          * (32*(d:ℝ))^(n+2) * (n:ℝ)^(n-r) * ((2:ℝ)^(n+2) * ((n.factorial:ℝ)/2^(n-1))) := by ring
  rw [hL2, hcancel]
  have hfin : (9/4) * ((n:ℝ)+1) * ((r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)))
          * (32*(d:ℝ))^(n+2) * (n:ℝ)^(n-r) * (8*(n.factorial:ℝ))
      ≤ 18 * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2) * Real.log (2*(n:ℝ)*(d:ℝ)) := by
    rw [hfac, hN]
    have hK : 0 ≤ 18*((n:ℝ)+1)*(n.factorial:ℝ)*(32*(d:ℝ))^(n+2)*(n:ℝ)^(n-r) := by positivity
    have hthis := mul_le_mul_of_nonneg_left hcore hK
    convert hthis using 1 <;> first | rfl | ring
  exact hfin

/-- `κ'(r) · κ(r) ≤ C(n,d)`: the two §7/§11 constants fit under the §5 Baker–Wüstholz
constant. -/
theorem bw_arith_kappa (n d r v : ℕ) (c : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hr1 : 1 ≤ r)
    (hr2 : r ≤ n) (hc : 0 < c) :
    kappa' n d r v c * kappa n d r v c ≤ BakerWustholz.C n d := by
  -- The `min(c/2^v,1) · max(2^v/c,1)` pair is at most `1`.
  have hminmax : max (2^v/c) 1 * min (c/2^v) 1 ≤ 1 := by
    have hkey : (2:ℝ)^v / c = (c/2^v)⁻¹ := by rw [inv_div]
    rw [hkey]
    set a : ℝ := c/2^v with ha'
    have hapos : 0 < a := by rw [ha']; positivity
    have hane : a ≠ 0 := ne_of_gt hapos
    rcases le_or_gt a 1 with h | h
    · have h1 : min a 1 = a := min_eq_left h
      have h2 : max a⁻¹ 1 = a⁻¹ := max_eq_left ((one_le_inv₀ hapos).mpr h)
      rw [h1, h2]; exact le_of_eq (inv_mul_cancel₀ hane)
    · have h1 : min a 1 = 1 := min_eq_right h.le
      have h2 : max a⁻¹ 1 = 1 := max_eq_right ((inv_le_one₀ hapos).mpr h.le)
      rw [h1, h2]; norm_num
  rw [kappa', kappa, BakerWustholz.C]
  set A : ℝ := 9/4 * ((n:ℝ)+1) * (r:ℝ)^(r+1) * (64*(d:ℝ))^(r+2) * Real.log (2*(r:ℝ)*(d:ℝ)) with hAdef
  set B : ℝ := (64*(n:ℝ)*(d:ℝ))^(n-r) * ((n.factorial:ℝ)/2^(n-1)) with hBdef
  have hlogpos : 0 ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
    apply Real.log_nonneg
    have hr1' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
    have hd1' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (by positivity)) (by positivity)) hlogpos
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hstep : A * max (2^v/c) 1 * (B * min (c/2^v) 1) ≤ A * B := by
    have hr : A * max (2^v/c) 1 * (B * min (c/2^v) 1)
        = (A*B) * (max (2^v/c) 1 * min (c/2^v) 1) := by ring
    rw [hr]
    calc (A*B) * (max (2^v/c) 1 * min (c/2^v) 1) ≤ (A*B) * 1 :=
          mul_le_mul_of_nonneg_left hminmax (mul_nonneg hA hB)
      _ = A*B := mul_one _
  exact le_trans hstep (bwLocal931_bw_arith_core n d r hn hd hr1 hr2)

end Work.BW

end

/- SOURCE: Submission.Work.BW_Step51.bw_step51_part2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW_Step51

/-- Auxiliary arithmetic: a clean rewrite for `32^(r+1)`. -/
private lemma bwLocal932_bw51_pow32 (r : ℕ) : ((32 : ℝ) ^ (r + 1)) = (2 : ℝ) ^ (5 * r + 5) := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul, show 5 * (r + 1) = 5 * r + 5 by ring]

/-- Auxiliary arithmetic: a clean rewrite for `64^(r+2)`. -/
private lemma bwLocal932_bw51_pow64 (r : ℕ) : ((64 : ℝ) ^ (r + 2)) = 4 * (2 : ℝ) ^ (6 * r + 10) := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul,
    show 6 * (r + 2) = (6 * r + 10) + 2 by ring, pow_add]
  norm_num
  ring

/-- Auxiliary arithmetic: folding `2^(6r+10)` back into the products appearing in `pD`. -/
private lemma bwLocal932_bw51_pow2 (r : ℕ) :
    (2 : ℝ) ^ (6 * r + 10) = (2 : ℝ) ^ r * (2 : ℝ) ^ (5 * r + 5) * 32 := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add,
    show r + (5 * r + 5) + 5 = 6 * r + 10 by ring]

theorem bw_step51_part2 (n d r v : ℕ) (c H : ℝ) (σ : Fin r → ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hσ : ∀ j, 0 < σ j)
    (hp : (Work.BW.ph H v : ℝ) ≤ (n + 1) * H * max (2 ^ v / c) 1) :
    9 * 2 ^ r * (Work.BW.pS r d (Work.BW.ph H v) : ℝ) * Work.BW.pD r d σ
      ≤ Work.BW.kappa' n d r v c * H * ∏ j, σ j := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h32 := bwLocal932_bw51_pow32 r
  have h64 := bwLocal932_bw51_pow64 r
  have hrr : (↑r : ℝ) ^ (r + 1) = ↑r * ↑r ^ r := by rw [pow_succ']
  have hdd : (↑d : ℝ) ^ (r + 2) = ↑d * ↑d ^ (r + 1) := by rw [pow_succ']
  have h2 := bwLocal932_bw51_pow2 r
  rw [Work.BW.kappa', Work.BW.pD, Work.BW.pS]
  push_cast
  have hlog : 0 < Real.log (2 * ↑r * ↑d) := by
    apply Real.log_pos
    nlinarith [hr', hd']
  have hprod : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσ j)
  have hrp : (0 : ℝ) < (r : ℝ) ^ (r + 1) := by positivity
  have hdp : (0 : ℝ) < (d : ℝ) ^ (r + 2) := by positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (6 * r + 10) := by positivity
  have hA : 0 < (2 : ℝ) ^ (6 * r + 10) *
      (9 * ↑r ^ (r + 1) * ↑d ^ (r + 2) * Real.log (2 * ↑r * ↑d) * ∏ j, σ j) := by
    positivity
  have eL : 9 * 2 ^ r * (16 * ↑r * ↑d * ↑(Work.BW.ph H v)) *
        (2 * ↑r ^ r * (32 * ↑d) ^ (r + 1) * Real.log (2 * ↑r * ↑d) * ∏ j, σ j)
      = (2 : ℝ) ^ (6 * r + 10) *
          (9 * ↑r ^ (r + 1) * ↑d ^ (r + 2) * Real.log (2 * ↑r * ↑d) * ∏ j, σ j) *
          ↑(Work.BW.ph H v) := by
    simp only [mul_pow]
    rw [h32, hrr, hdd, h2]
    ring
  have eR : (9 / 4) * (↑n + 1) * ↑r ^ (r + 1) * (64 * ↑d) ^ (r + 2) *
        Real.log (2 * ↑r * ↑d) * max (2 ^ v / c) 1 * H * ∏ j, σ j
      = (2 : ℝ) ^ (6 * r + 10) *
          (9 * ↑r ^ (r + 1) * ↑d ^ (r + 2) * Real.log (2 * ↑r * ↑d) * ∏ j, σ j) *
          ((↑n + 1) * H * max (2 ^ v / c) 1) := by
    simp only [mul_pow]
    rw [h64, h2]
    ring
  rw [eL, eR]
  exact mul_le_mul_of_nonneg_left hp hA.le

end Work.BW_Step51

end

/- SOURCE: Submission.Work.BW.bw_arith_step51 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ### BW step 51 (arithmetic of §13/§14)

Two independent numerical facts are assembled here:

* `bw_ph_le` (proved in this file): the integer `h = ⌊H + v log 2⌋` satisfies
  `h ≤ (n+1) H max(2^v/c, 1)`, the "`h`-bound" that sizes the auxiliary polynomial;
* `Work.BW_Step51.bw_step51_part2` (proved by a colleague): the multiplicative
  comparison `9·2^r·S·D ≤ κ'·H·∏σ`, which is a constant-matching computation
  reducing to `h ≤ (n+1) H max(2^v/c, 1)`. -/

/-- The floor bound for `h = ph H v = ⌊H + v log 2⌋` used in BW §13:

`⌊H + v log 2⌋ ≤ (n+1) · H · max (2^v / c, 1)`

under the standing hypotheses `exp 1 ≤ c` and `log c < n H`.

The proof splits on whether `2^v ≤ c`: if so then `v log 2 ≤ log c < n H` and the
bound is `(n+1)H`; otherwise `c ≤ 2^v`, and since `x ↦ log x / x` is antitone on
`[exp 1, ∞)` (Mathlib's `Real.log_div_self_antitoneOn`) we have
`log c / c ≥ log(2^v)/2^v`, whence
`v log 2 ≤ n H (2^v/c) ≤ H((n+1)(2^v/c) - 1)`. -/
lemma bw_ph_le (n v : ℕ) (c H : ℝ) (_hn : 1 ≤ n)
    (hH : 0 < H) (hcr : Real.exp 1 ≤ c) (hlogc : Real.log c < (n : ℝ) * H) :
    (ph H v : ℝ) ≤ (n + 1) * H * max ((2 : ℝ) ^ v / c) 1 := by
  have hcpos : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hcr
  have hfloor : (ph H v : ℝ) ≤ H + (v : ℝ) * Real.log 2 := by
    rw [ph]
    apply Nat.floor_le
    positivity
  suffices hsuff : H + (v : ℝ) * Real.log 2 ≤ ((n : ℝ) + 1) * H * max ((2 : ℝ) ^ v / c) 1 by
    linarith
  by_cases hcase : (2 : ℝ) ^ v / c ≤ 1
  · -- Case A: `2^v ≤ c`, the maximum equals `1`.
    have hmax : max ((2 : ℝ) ^ v / c) 1 = 1 := max_eq_right hcase
    rw [hmax, mul_one]
    have h2v_le_c : (2 : ℝ) ^ v ≤ c := by
      have h := (div_le_iff₀ hcpos).mp hcase
      linarith
    have hlogle : Real.log ((2 : ℝ) ^ v) ≤ Real.log c :=
      Real.log_le_log (by positivity) h2v_le_c
    rw [Real.log_pow] at hlogle
    nlinarith [hlogc, hlogle, hH]
  · -- Case B: `c ≤ 2^v`, the maximum equals `2^v / c`.
    replace hcase : 1 < (2 : ℝ) ^ v / c := not_le.mp hcase
    have hmax : max ((2 : ℝ) ^ v / c) 1 = (2 : ℝ) ^ v / c := max_eq_left (le_of_lt hcase)
    rw [hmax, ← Real.log_pow]
    set s : ℝ := (2 : ℝ) ^ v with hs
    have hs_pos : 0 < s := by rw [hs]; positivity
    have hc_le_s : c ≤ s := by
      have h : 1 * c < s := by rw [hs]; exact (lt_div_iff₀ hcpos).mp hcase
      linarith
    have hexp_le_s : Real.exp 1 ≤ s := le_trans hcr hc_le_s
    have hmono : Real.log s / s ≤ Real.log c / c :=
      Real.log_div_self_antitoneOn hcr hexp_le_s hc_le_s
    have h1 : Real.log s ≤ Real.log c * (s / c) := by
      have h := mul_le_mul_of_nonneg_right hmono hs_pos.le
      rw [div_mul_cancel₀ (Real.log s) hs_pos.ne'] at h
      rwa [div_mul_eq_mul_div, mul_div_assoc] at h
    have h2 : Real.log s < H * ((n : ℝ) * (s / c)) := by
      have hsc_pos : 0 < s / c := div_pos hs_pos hcpos
      have h := mul_lt_mul_of_pos_right hlogc hsc_pos
      nlinarith [h1, h]
    have hge1 : 1 ≤ s / c := le_of_lt hcase
    have key : (n : ℝ) * (s / c) ≤ ((n : ℝ) + 1) * (s / c) - 1 := by nlinarith [hge1]
    have h3 : H * ((n : ℝ) * (s / c)) ≤ H * (((n : ℝ) + 1) * (s / c) - 1) :=
      mul_le_mul_of_nonneg_left key hH.le
    have h4 : Real.log s < H * (((n : ℝ) + 1) * (s / c) - 1) := lt_of_lt_of_le h2 h3
    nlinarith [h4]

theorem bw_arith_step51 (n d r v : ℕ) (c H : ℝ) (σ : Fin r → ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hH : 0 < H) (hcr : Real.exp 1 ≤ c) (hlogc : Real.log c < n * H)
    (hσ : ∀ j, 0 < σ j) :
    (ph H v : ℝ) ≤ (n + 1) * H * max (2 ^ v / c) 1 ∧
    9 * 2 ^ r * (pS r d (ph H v) : ℝ) * pD r d σ ≤ kappa' n d r v c * H * ∏ j, σ j := by
  have hp : (ph H v : ℝ) ≤ (n + 1) * H * max ((2 : ℝ) ^ v / c) 1 :=
    bw_ph_le n v c H hn hH hcr hlogc
  exact ⟨hp, Work.BW_Step51.bw_step51_part2 n d r v c H σ hr hd hσ hp⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.derVec_span_finrank_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Dimension lower bound for the span of the vectors `b k • c j - b j • c k`.

If `b k ≠ 0`, the family `(b k • c j - b j • c k)_j` spans a space of dimension at least
`finrank (span (range c)) - 1`: indeed `span (range c) ≤ span (range (b k • c · - b · • c k)) ⊔ ℚ ∙ c k`,
and the latter has dimension at most `dim span (range (b k • c · - b · • c k)) + 1`. -/
lemma finrank_span_smul_sub_ge {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] (c : ι → E) (b : ι → ℚ) (k : ι) (hbk : b k ≠ 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range c)) - 1 ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k))) := by
  classical
  have hVC : Submodule.span ℚ (Set.range c) ≤
      Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k)) ⊔
        Submodule.span ℚ ({c k} : Set E) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hder : b k • c j - b j • c k ∈
        Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k)) :=
      Submodule.subset_span ⟨j, rfl⟩
    have hck : c k ∈ Submodule.span ℚ ({c k} : Set E) :=
      Submodule.subset_span (Set.mem_singleton _)
    have hmem : (b k)⁻¹ • (b k • c j - b j • c k) ∈
        Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k)) ⊔
          Submodule.span ℚ ({c k} : Set E) :=
      Submodule.smul_mem _ _ (Submodule.mem_sup_left hder)
    have hmem2 : ((b k)⁻¹ * b j) • c k ∈
        Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k)) ⊔
          Submodule.span ℚ ({c k} : Set E) :=
      Submodule.smul_mem _ _ (Submodule.mem_sup_right hck)
    have heq : c j = (b k)⁻¹ • (b k • c j - b j • c k) + ((b k)⁻¹ * b j) • c k := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hbk, one_smul]
      abel
    rw [heq]
    exact add_mem hmem hmem2
  have hC1 : Module.finrank ℚ (Submodule.span ℚ ({c k} : Set E)) ≤ 1 := by
    by_cases hx : c k = 0
    · rw [hx, Submodule.span_zero_singleton, finrank_bot]
      omega
    · rw [finrank_span_singleton hx]
  have hmain : Module.finrank ℚ (Submodule.span ℚ (Set.range c)) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k))) + 1 := by
    have h1 := Submodule.finrank_mono hVC
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℚ (Set.range (fun j => b k • c j - b j • c k)))
      (Submodule.span ℚ ({c k} : Set E))
    omega
  omega

theorem derVec_span_finrank_ge {n r : ℕ} (L : Fin r → Fin n → ℤ) (b : Fin n → ℤ) (k : Fin n)
    (hL : LinearIndependent ℚ (fun j i => (L j i : ℚ))) (hbk : b k ≠ 0) :
    r - 1 ≤ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun j : Fin n => fun i : Fin r => (derVec b k L j i : ℚ)))) := by
  classical
  let M : Matrix (Fin r) (Fin n) ℚ := fun i j => (L i j : ℚ)
  have hcol : Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols M]
    simpa using LinearIndependent.rank_matrix (M := M) (R := ℚ) hL
  have hbkQ : (b k : ℚ) ≠ 0 := by exact_mod_cast hbk
  have h := finrank_span_smul_sub_ge (c := M.col) (b := fun j => (b j : ℚ)) (k := k) hbkQ
  have hpoint : (fun j : Fin n => (b k : ℚ) • M.col j - (b j : ℚ) • M.col k)
      = (fun j : Fin n => fun i : Fin r => (derVec b k L j i : ℚ)) := by
    funext j i
    simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, derVec]
    push_cast
    ring
  rw [hpoint, hcol] at h
  exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.derVec_span_finrank_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Work.BW.derVec_span_finrank_le`

Given `r` integer vectors `L j = (L j i)_i` in `ℤ^n` (`j : Fin r`, `i : Fin n`) and an integer
vector `b ∈ ℤ^n` lying in the rational row span of the `L j` with `b k ≠ 0`, the `n` vectors

  `c_j i = derVec b k L j i = b k * L i j - b j * L i k   (i : Fin r)`

(these are the coefficient vectors of BW's operators `∂*_j`, `j ≠ k`) span a rational subspace of
`ℚ^r` of dimension at most `r - 1`.

The reason: if `q : Fin r → ℚ` is a combination of the rows exhibiting `b` (so
`∑ i, q i * L i j = b j` for all `j`), then `q ≠ 0` and the functional `T x = ∑ i, q i * x i`
kills every `c_j`, since
`T c_j = b k * (∑ i, q i * L i j) - b j * (∑ i, q i * L i k) = b k * b j - b j * b k = 0`.
Hence the span lies in a hyperplane and has dimension `≤ r - 1`.
-/

namespace Work.BW

open scoped BigOperators

theorem derVec_span_finrank_le {n r : ℕ} (L : Fin r → Fin n → ℤ) (b : Fin n → ℤ) (k : Fin n)
    (hspan : (fun i => (b i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (L j i : ℚ)))
    (hbk : b k ≠ 0) :
    Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun j : Fin n => fun i : Fin r => (derVec b k L j i : ℚ)))) ≤ r - 1 := by
  -- Write `b` as a rational combination of the rows of `L`.
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨q, hq⟩ := hspan
  have hqj : ∀ j, ∑ i, q i * (L i j : ℚ) = (b j : ℚ) := by
    intro j
    have h := congrFun hq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
  -- Since `b k ≠ 0`, the coefficient vector `q` is nonzero.
  have hqne : ∃ i, q i ≠ 0 := by
    by_contra h
    have h0 : q = 0 := by
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    exact hbk (by
      have hk := hqj k
      rw [h0] at hk
      simp at hk
      exact_mod_cast hk.symm)
  obtain ⟨i₀, hi₀⟩ := hqne
  -- The functional `T x = ∑ i, q i * x i` on `ℚ^r`.
  let T : (Fin r → ℚ) →ₗ[ℚ] ℚ := ∑ i, q i • (LinearMap.proj i : (Fin r → ℚ) →ₗ[ℚ] ℚ)
  have hTapply : ∀ x : Fin r → ℚ, T x = ∑ i, q i * x i := by
    intro x
    simp [T, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
  have hTne : T ≠ 0 := by
    intro hT0
    have he : T (Pi.single i₀ (1 : ℚ)) = q i₀ := by
      rw [hTapply]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj]
        simp
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hT0] at he
    simp at he
    exact hi₀ he.symm
  -- `T` annihilates every vector `derVec b k L j`.
  have hTq : ∀ j : Fin n, T (fun i => (derVec b k L j i : ℚ)) = 0 := by
    intro j
    rw [hTapply]
    have h1 : ∑ i, q i * (derVec b k L j i : ℚ)
        = (b k : ℚ) * (∑ i, q i * (L i j : ℚ)) - (b j : ℚ) * (∑ i, q i * (L i k : ℚ)) := by
      simp only [derVec, Int.cast_sub, Int.cast_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [h1, hqj j, hqj k]
    ring
  -- Hence the span lies in the kernel of the nonzero functional `T`, a hyperplane.
  have hle : Submodule.span ℚ
      (Set.range (fun j : Fin n => fun i : Fin r => (derVec b k L j i : ℚ))) ≤ T.ker := by
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (hTq j)
  have h1 : Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun j : Fin n => fun i : Fin r => (derVec b k L j i : ℚ))))
      ≤ Module.finrank ℚ T.ker :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℚ T.ker ≤ r - 1 := by
    have hlt : T.ker < ⊤ :=
      lt_top_iff_ne_top.mpr fun h => hTne (LinearMap.ker_eq_top.mp h)
    have hlt2 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top, Module.finrank_fin_fun] at hlt2
    omega
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_iota_of_finrank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If a finite family of vectors indexed by `{j : Fin n // j ≠ k}` spans a subspace of
dimension `r - 1`, then some `r - 1` of its members are linearly independent: there is an
injective `ι : Fin (r - 1) → {j : Fin n // j ≠ k}` such that `w ∘ ι` is linearly independent. -/
theorem exists_iota_of_finrank {n r : ℕ} {k : Fin n}
    (w : {j : Fin n // j ≠ k} → (Fin r → ℚ))
    (hdim : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = r - 1) :
    ∃ ι : Fin (r - 1) → {j : Fin n // j ≠ k}, Function.Injective ι ∧ LinearIndependent ℚ (w ∘ ι) := by
  classical
  -- Extract a `Finset` of `r - 1` indices on which `w` is linearly independent.
  obtain ⟨s, hscard, hsind⟩ :=
    exists_finset_card_finrank_linearIndepOn (K := ℚ) (M := Fin r → ℚ) (v := w) (n := r - 1) hdim
  -- Enumerate that Finset by `Fin (r - 1)`.
  let E : ↥s ≃ Fin (r - 1) := Finset.equivFinOfCardEq hscard
  refine ⟨fun j => (E.symm j : {j : Fin n // j ≠ k}), ?_, ?_⟩
  · intro a b hab
    exact E.symm.injective (Subtype.ext hab)
  · have hli : LinearIndependent ℚ (fun x : ↥s => w ↑x) := hsind.linearIndependent
    have hcomp : LinearIndependent ℚ ((fun x : ↥s => w ↑x) ∘ E.symm) :=
      hli.comp E.symm E.symm.injective
    convert hcomp using 1
    ext j
    rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_iota_exists -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- **BW §10: existence of the `r - 1` independent operators `∂*_j`.**
Under the standing hypotheses of BW §11 and the basic hypothesis `BH` at rank `r ≥ 2`, there are
`r - 1` indices `ι m ≠ k` whose coefficient vectors `derVec b k L (ι m)` (i.e. the operators
`∂*_j = b k ∂/∂z_j - b j ∂/∂z_k` of BW §10, evaluated on the `L i`) are `ℚ`-linearly independent.

The linear algebra: the `ℚ`-vectors `w j i = (b k · L i j - b j · L i k)` (`j : Fin n`, `i : Fin r`)
are the columns of `N = (b k) • M - m_k ⊗ b`, where `M = (L i j)`. Since `b` lies in the row space
of `M` and `b k ≠ 0`, the span of the `w j` is exactly the hyperplane `∑ i, t i · x i = 0` picked
out by a coefficient vector `t` with `Mᵀ t = b`; hence it has dimension `r - 1`. Faithfulness of the
two bounds, and the extraction of an independent subfamily of size `r - 1` out of a spanning set of
dimension `r - 1`, are the lemmas `derVec_span_finrank_ge`, `derVec_span_finrank_le` and
`exists_iota_of_finrank`. -/
theorem bw_iota_exists {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) :
    ∃ ι : Fin (r - 1) → Fin n, IotaOK b k L ι := by
  classical
  -- The two linear-algebra inputs carried by the hypotheses.
  obtain ⟨hL, hspan, -⟩ := hBH
  obtain ⟨-, -, -, -, hbk, -⟩ := hst
  -- The `∂*`-vectors `w j i = b k · L i j - b j · L i k`.
  let w : Fin n → (Fin r → ℚ) := fun j => fun i => (derVec b k L j i : ℚ)
  have hge : r - 1 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range w)) :=
    derVec_span_finrank_ge L b k hL hbk
  have hle : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) ≤ r - 1 :=
    derVec_span_finrank_le L b k hspan hbk
  have hdim : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = r - 1 :=
    le_antisymm hle hge
  -- The same family, indexed by the `j ≠ k` (the `j = k` vector is `0`).
  let w' : {j : Fin n // j ≠ k} → (Fin r → ℚ) := fun j => w j.val
  have hwk : w k = 0 := by
    funext i
    simp [w, derVec]
  have hspan_eq : Submodule.span ℚ (Set.range w') = Submodule.span ℚ (Set.range w) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.val, rfl⟩
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      by_cases hj : j = k
      · rw [hj, hwk]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hdim' : Module.finrank ℚ (Submodule.span ℚ (Set.range w')) = r - 1 := by
    rw [hspan_eq, hdim]
  -- Extract `r - 1` independent members and reindex them by `Fin (r - 1)`.
  obtain ⟨ι, -, hιLI⟩ := exists_iota_of_finrank (k := k) w' hdim'
  refine ⟨fun m => (ι m).val, ?_, ?_⟩
  · intro m
    exact (ι m).2
  · simpa only [Function.comp_def, w', w] using hιLI

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_independent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# bw_independent — BW §5 + §11 assembly (p. 25–26, 36); 2–4k lines, medium risk

**Claim.** `BWHolds φ α` when the principal logs are ℚ-independent, given `BWHolds` for fewer
logs.

**Steps.**
1. **Primitive form.** Let `g = gcd(b)` and `b = g b₀`, so `log|Λ| ≥ log|Λ₀|`. Put
   `H = hL b₀ d = h'(L)`; then `H ≤ max(log B, 1/d)`.
2. **§5 fallback: `H < X(n,d)`.** Use `liouville_logForm` with `y = b₀`:
   `log|Λ₀| ≥ -d(∑h' + log 2)·max|b₀|`.
   * `n·max h' + log 2 ≤ d^{n-1}(n+d)∏h'`, since each `h' ≥ 1/d`.
   * If `H ≤ 1`: `max|b₀| ≤ e ≤ e d H`, and `e·d^{n+1}(n+d) ≤ C(n,d)`.
   * If `1 ≤ H < X`: `max|b₀| = e^H < C/(d^n(n+d)) ≤ H·C/(d^n(n+d))`.
3. **Choose `k`.** Let `k` maximise `h'(α_k)`.
   * If `b₀ k = 0`, drop `α_k` and use `IH` at `n-1`. This uses `C(n-1,d)·d ≤ C(n,d)` and
     `h'(α_k) ≥ 1/d`.
   * `n = 1` is handled by step 2 or directly by Liouville: `d(dh' + d log 2)` against
     `C(1,d) h' /d`.
4. **Kummer reduction.** Apply `kummer_reduction` with `c' = 60d log 6d` (`lehmer_bound`).
   * Check `e ≤ c = c'^n n!`.
   * Check `log c < nH`: this follows from `H ≥ X` and
     `c'(n!)^{1/n}(n+d)d^n ≤ C(n,d)`.
5. **Minimal rank.** Take the least `r` with `BH` (`Nat.find`).
   * **`r = 1`** (BW p. 36): `qL = L₁`, `q ≤ 2^v dσ₁`, and Liouville on `α'₁` gives
     `log|Λ| ≥ -3d²σ₁`. Then use `3d²κ(1) ≤ C(n,d)`.
   * **`r ≥ 2`**: suppose the bound fails, so (8) `log|Λ₀| ≤ -κ'(r)∏σ·H`, since
     `κ'(r)κ(r) ≤ C(n,d)`.
     1. Derive (10) from `h ≤ (n+1)H max(2^v/c,1)`, using `v log2 ≤ log c·max(…)` and
        `log c < nH`.
     2. Choose `ι` (r-1 independent `∂*`).
     3. Chain `aux_poly`, `analytic_core`, `group_reduction` to get `BH` at `ρ < r`. This
        contradicts minimality.

**Arithmetic checks, done by hand.**
* `κ'(r)κ(r)/C(n,d) = (r/n)^{r+1}·log(2rd)/log(2nd) ≤ 1`, with equality at `r = n`.
* `3d²κ(1) ≪ C`.
* The Lehmer condition has at least 10⁸ room.
-/


open Complex

namespace Work.BW

/-! ## Elementary facts used by the assembly -/

private theorem bwLocal938_bw_deg_pos {K : Type*} [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact_mod_cast h

private theorem bwLocal938_bw_deg_one {K : Type*} [Field K] [NumberField K] :
    1 ≤ Module.finrank ℚ K := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private theorem bwLocal938_bw_C_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) : 0 < BakerWustholz.C n d := by
  have hnd : (1 : ℝ) < 2 * (n : ℝ) * (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  unfold BakerWustholz.C
  have hlog : 0 < Real.log (2 * (n : ℝ) * (d : ℝ)) := Real.log_pos hnd
  have hfac : (0 : ℝ) <
      18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) := by
    positivity
  exact mul_pos hfac hlog

private theorem bwLocal938_bw_mh_pos {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (β : K) :
    0 < BakerWustholz.modifiedHeight φ β := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := bwLocal938_bw_deg_pos
  have h : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := one_div_pos.mpr hd
  have h2 : 1 / (Module.finrank ℚ K : ℝ) ≤
      max (‖Complex.log (φ β)‖ / (Module.finrank ℚ K : ℝ)) (1 / (Module.finrank ℚ K : ℝ)) :=
    le_max_right _ _
  unfold BakerWustholz.modifiedHeight
  exact lt_of_lt_of_le h (le_trans h2 (le_max_right _ _))

private theorem bwLocal938_bw_mh_ge_inv {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (β : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ β := by
  have h2 : 1 / (Module.finrank ℚ K : ℝ) ≤
      max (‖Complex.log (φ β)‖ / (Module.finrank ℚ K : ℝ)) (1 / (Module.finrank ℚ K : ℝ)) :=
    le_max_right _ _
  unfold BakerWustholz.modifiedHeight
  exact le_trans h2 (le_max_right _ _)

private theorem bwLocal938_bw_logHeight_le {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (β : K) :
    Height.logHeight₁ β ≤ (Module.finrank ℚ K : ℝ) * BakerWustholz.modifiedHeight φ β := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := bwLocal938_bw_deg_pos
  have h : Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ β := by
    unfold BakerWustholz.modifiedHeight
    exact le_max_left _ _
  calc Height.logHeight₁ β
      = (Height.logHeight₁ β / (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ) := by
        rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    _ ≤ BakerWustholz.modifiedHeight φ β * (Module.finrank ℚ K : ℝ) :=
        mul_le_mul_of_nonneg_right h (le_of_lt hd)
    _ = (Module.finrank ℚ K : ℝ) * BakerWustholz.modifiedHeight φ β := by ring

private theorem bwLocal938_bw_mh_prod_pos {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) :
    0 < ∏ i, BakerWustholz.modifiedHeight φ (α i) :=
  Finset.prod_pos fun i _ => bwLocal938_bw_mh_pos φ (α i)

private theorem bwLocal938_bw_mh_prod_ge {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) :
    (Module.finrank ℚ K : ℝ) ^ (-(n : ℤ)) ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
  have h : (1 / (Module.finrank ℚ K : ℝ)) ^ n ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
    calc (1 / (Module.finrank ℚ K : ℝ)) ^ n
        = ∏ _i : Fin n, (1 / (Module.finrank ℚ K : ℝ)) := by simp
      _ ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
        simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
          (f := fun _ : Fin n => (1 / (Module.finrank ℚ K : ℝ)))
          (g := fun i : Fin n => BakerWustholz.modifiedHeight φ (α i))
          (fun i _ => by positivity) (fun i _ => bwLocal938_bw_mh_ge_inv φ (α i)))
  have hz : (Module.finrank ℚ K : ℝ) ^ (-(n : ℤ)) = (1 / (Module.finrank ℚ K : ℝ)) ^ n := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hz]; exact h

private theorem bwLocal938_bw_hL_pos {n : ℕ} (b : Fin n → ℤ) (d : ℕ) (hd : 1 ≤ d) : 0 < hL b d := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have h : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd'
  unfold hL
  exact lt_of_lt_of_le h (le_max_right _ _)

private theorem bwLocal938_bw_hL_le {n : ℕ} (b : Fin n → ℤ) {B d : ℕ} (hB : 2 ≤ B)
    (hb : ∀ i, (b i).natAbs ≤ B) :
    hL b d ≤ max (Real.log B) (1 / (d : ℝ)) := by
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  unfold hL
  apply max_le
  · rcases Nat.eq_zero_or_pos (Finset.univ.sup fun i => (b i).natAbs) with h0 | h0
    · have h0' : Real.log ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) = 0 := by
        rw [h0]; simp
      rw [h0']
      exact le_trans (le_of_lt hlogB) (le_max_left _ _)
    · have hsup : (Finset.univ.sup fun i => (b i).natAbs) ≤ B :=
        Finset.sup_le fun i _ => hb i
      have h1 : (0 : ℝ) < ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) := by
        exact_mod_cast h0
      have h3 : ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast hsup
      exact le_trans (Real.log_le_log h1 h3) (le_max_left _ _)
  · exact le_max_right _ _

private theorem bwLocal938_bw_gcd_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ) : 0 ≤ s.gcd f :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)

private theorem bwLocal938_bw_kappa'_nonneg {n d r v : ℕ} {c : ℝ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    0 ≤ kappa' n d r v c := by
  unfold kappa'
  have hlog : (0 : ℝ) < Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hmax : (0 : ℝ) ≤ max ((2 : ℝ) ^ v / c) 1 := le_trans zero_le_one (le_max_right _ _)
  have hrp : (0 : ℝ) ≤ (r : ℝ) ^ (r + 1) := by positivity
  have hdp : (0 : ℝ) ≤ (64 * (d : ℝ)) ^ (r + 2) := by positivity
  have hnp : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h94 : (0 : ℝ) ≤ 9 / 4 := by norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h94 hnp) hrp) hdp)
    (le_of_lt hlog)) hmax

private theorem bwLocal938_bw_c'_gt_one {K : Type*} [Field K] [NumberField K] :
    1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) := by
  have hd : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast (bwLocal938_bw_deg_one (K := K))
  have hlog6 : 1 < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)]
    linarith [Real.exp_one_lt_three]
  have hle : Real.log 6 ≤ Real.log (6 * (Module.finrank ℚ K : ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  nlinarith

private theorem bwLocal938_bw_c_gt_one {n : ℕ} (hn : 1 ≤ n) {c' : ℝ} (hc' : 1 < c') :
    1 < c' ^ n * (n.factorial : ℝ) := by
  have h1 : 1 < c' ^ n := one_lt_pow₀ hc' (Nat.one_le_iff_ne_zero.mp hn)
  have h2 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    have : 1 ≤ n.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact_mod_cast this
  have h3 : (1 : ℝ) < (c' ^ n) * (n.factorial : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (lt_trans zero_lt_one h1))
    linarith
  exact h3

private theorem bwLocal938_bw_not_BH_zero {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (hb_ne : b ≠ 0) (v : ℕ) (c : ℝ) (L : Fin 0 → Fin n → ℤ)
    (α' : Fin 0 → K) (σ : Fin 0 → ℝ) : ¬ BH φ α b v c 0 L α' σ := by
  intro h
  have hspan := h.2.1
  have hrange : (Set.range fun j : Fin 0 => fun i : Fin n => (((L j i : ℤ) : ℚ))) = ∅ := by
    rw [Set.range_eq_empty_iff]
    exact ⟨fun j => Fin.elim0 j⟩
  rw [hrange, Submodule.span_empty] at hspan
  have hb0 : (fun i => (b i : ℚ)) = 0 := by simpa using hspan
  apply hb_ne
  funext i
  have hi := congrFun hb0 i
  simp only [Pi.zero_apply] at hi
  exact_mod_cast hi

/-- Transport `BH` along an equality of ranks. -/
private theorem bwLocal938_bw_BH_congr {K : Type*} [Field K] [NumberField K] {n r r' : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (v : ℕ) (c : ℝ) (h : r = r')
    (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) :
    BH φ α b v c r' (fun j i => L (Fin.cast h.symm j) i) (fun j => α' (Fin.cast h.symm j))
      (fun j => σ (Fin.cast h.symm j)) := by
  subst h
  simpa using hBH

/-- The heart of the assembly, for a **primitive** coefficient vector `b`. -/
private theorem bwLocal938_bw_primitive_bound {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) (hb : Finset.univ.gcd b = 1)
    (hind : LinearIndependent ℚ (fun i => Complex.log (φ (α i))))
    (IH : ∀ m < n, ∀ β : Fin m → K, (∀ i, β i ≠ 0) → BWHolds φ β)
    {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B) (hΛ : lam φ α b ≠ 0) :
    Real.log ‖lam φ α b‖ ≥
      -(BakerWustholz.C n (Module.finrank ℚ K) * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
        ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact absurd (by simp [lam]) hΛ
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    by_cases hH : hL b (Module.finrank ℚ K) < Xbw n (Module.finrank ℚ K)
    · exact bw_smallH_case φ α hα b hn hH hΛ hB hbB
    · have hHle : Xbw n (Module.finrank ℚ K) ≤ hL b (Module.finrank ℚ K) := not_lt.mp hH
      have hd := bwLocal938_bw_deg_one (K := K)
      set c' : ℝ := 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ))
        with hc'def
      have hc'1 : 1 < c' := by rw [hc'def]; exact bwLocal938_bw_c'_gt_one
      have hLeh : ∀ (β : K) (ℓ : ℂ), β ≠ 0 → Complex.exp ℓ = φ β → ℓ ≠ 0 →
          1 < c' * max (Height.logHeight₁ β) ‖ℓ‖ := by
        intro β ℓ hβ hℓ hℓ0
        rw [hc'def]
        exact lehmer_bound φ β hβ ℓ hℓ hℓ0
      set c : ℝ := c' ^ n * (n.factorial : ℝ) with hcdef
      have hc1 : 1 < c := by rw [hcdef]; exact bwLocal938_bw_c_gt_one hn hc'1
      have hcpos : 0 < c := lt_trans zero_lt_one hc1
      by_cases hn1 : n = 1
      · -- `n = 1`: the Kummer reduction lands at rank `1`, and the rank-one bound applies
        subst hn1
        obtain ⟨v, L, α', σ, hBH⟩ := kummer_reduction hn φ α hα hind c' hc'1 hLeh b
        exact bw_rank_one_bound φ α b hB hΛ v L α' σ c (by simpa using hc1) hBH
      · -- `2 ≤ n`
        have hn2 : 2 ≤ n := by omega
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
          (fun i => BakerWustholz.modifiedHeight φ (α i)) hne
        have hb_ne : b ≠ 0 := by
          intro h0
          exact hΛ (by simp [lam, h0])
        by_cases hbk : b k = 0
        · exact bw_drop_coordinate φ α hα b k hbk hB hbB hΛ IH
        · -- the standing hypotheses
          have hstand_arith := bw_arith_standing n (Module.finrank ℚ K) (hL b (Module.finrank ℚ K))
            hn2 hd hHle
          have hst : Standing φ α b k c := by
            refine ⟨hn2, hα, hind, hb, hbk, fun j => hk j (Finset.mem_univ j), hHle, ?_, ?_⟩
            · rw [hcdef]; exact hstand_arith.1
            · rw [hcdef]; exact hstand_arith.2
          obtain ⟨v, L, α', σ, hBH⟩ := kummer_reduction hn φ α hα hind c' hc'1 hLeh b
          have hex : ∃ r : ℕ, ∃ (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ),
              BH φ α b v c r L α' σ := ⟨n, v, L, α', σ, hBH⟩
          set r : ℕ := Nat.find hex with hrdef
          have hPr : ∃ (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ),
              BH φ α b v c r L α' σ := Nat.find_spec hex
          by_cases hr1 : r = 1
          · -- `r = 1`
            obtain ⟨v1, L1, α1, σ1, hBH1⟩ := hPr
            exact bw_rank_one_bound φ α b hB hΛ v1 (fun j i => L1 (Fin.cast hr1.symm j) i)
              (fun j => α1 (Fin.cast hr1.symm j)) (fun j => σ1 (Fin.cast hr1.symm j)) c hc1
              (bwLocal938_bw_BH_congr φ α b v1 c hr1 L1 α1 σ1 hBH1)
          · -- `r ≠ 1`; hence `2 ≤ r` and the analytic machinery applies
            have hr_ne0 : r ≠ 0 := by
              intro hr0
              obtain ⟨v1, L1, α1, σ1, hBH1⟩ := hPr
              exact bwLocal938_bw_not_BH_zero φ α b hb_ne v1 c (fun j i => L1 (Fin.cast hr0.symm j) i)
                (fun j => α1 (Fin.cast hr0.symm j)) (fun j => σ1 (Fin.cast hr0.symm j))
                (bwLocal938_bw_BH_congr φ α b v1 c hr0 L1 α1 σ1 hBH1)
            have hr2 : 2 ≤ r := by
              rcases r with _ | _ | r
              · exact absurd rfl hr_ne0
              · exact absurd rfl hr1
              · omega
            by_contra hgoal
            have hfail : Real.log ‖lam φ α b‖ <
                -(BakerWustholz.C n (Module.finrank ℚ K) *
                  max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
                    ∏ i, BakerWustholz.modifiedHeight φ (α i)) := not_le.mp hgoal
            obtain ⟨v1, L1, α1, σ1, hBH1⟩ := hPr
            have hBH1' := hBH1
            obtain ⟨hlin, hspan, hexp, hkum, hσpos, hσhmod, hσsum, hσprod⟩ := hBH1'
            have hst' := hst
            obtain ⟨hst_n, hst_a, hst_ind, hst_gcd, hst_bk, hst_max, hst_H, hst_c1, hst_c2⟩ := hst'
            have hCpos : 0 < BakerWustholz.C n (Module.finrank ℚ K) := bwLocal938_bw_C_pos hn hd
            have hPhpos : 0 < ∏ i, BakerWustholz.modifiedHeight φ (α i) := bwLocal938_bw_mh_prod_pos φ α
            have hHpos : 0 < hL b (Module.finrank ℚ K) := bwLocal938_bw_hL_pos b _ hd
            have hHle' : hL b (Module.finrank ℚ K) ≤
                max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) := bwLocal938_bw_hL_le b hB hbB
            have hrn : r ≤ n := Nat.find_min' hex ⟨v, L, α', σ, hBH⟩
            have hκκ' : kappa' n (Module.finrank ℚ K) r v1 c *
                kappa n (Module.finrank ℚ K) r v1 c ≤ BakerWustholz.C n (Module.finrank ℚ K) :=
              bw_arith_kappa n (Module.finrank ℚ K) r v1 c hn hd (by omega) hrn hcpos
            have hK'nn : 0 ≤ kappa' n (Module.finrank ℚ K) r v1 c :=
              bwLocal938_bw_kappa'_nonneg hd (by omega)
            have hHnn : 0 ≤ hL b (Module.finrank ℚ K) := le_of_lt hHpos
            have hPhnn : 0 ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := le_of_lt hPhpos
            have hkey : kappa' n (Module.finrank ℚ K) r v1 c * hL b (Module.finrank ℚ K) *
                (∏ j, σ1 j) ≤ BakerWustholz.C n (Module.finrank ℚ K) *
                  max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
                    (∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
              have h1 : kappa' n (Module.finrank ℚ K) r v1 c * hL b (Module.finrank ℚ K) *
                    (∏ j, σ1 j) ≤ kappa' n (Module.finrank ℚ K) r v1 c *
                    hL b (Module.finrank ℚ K) *
                    (kappa n (Module.finrank ℚ K) r v1 c *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) :=
                mul_le_mul_of_nonneg_left hσprod (mul_nonneg hK'nn hHnn)
              have h2 : kappa' n (Module.finrank ℚ K) r v1 c * hL b (Module.finrank ℚ K) *
                    (kappa n (Module.finrank ℚ K) r v1 c *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) =
                  (kappa' n (Module.finrank ℚ K) r v1 c *
                    kappa n (Module.finrank ℚ K) r v1 c) *
                    (hL b (Module.finrank ℚ K) *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by ring
              have h3 : (kappa' n (Module.finrank ℚ K) r v1 c *
                    kappa n (Module.finrank ℚ K) r v1 c) *
                    (hL b (Module.finrank ℚ K) *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) ≤
                  BakerWustholz.C n (Module.finrank ℚ K) *
                    (hL b (Module.finrank ℚ K) *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) :=
                mul_le_mul_of_nonneg_right hκκ' (mul_nonneg hHnn hPhnn)
              have h4 : BakerWustholz.C n (Module.finrank ℚ K) *
                    (hL b (Module.finrank ℚ K) *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) ≤
                  BakerWustholz.C n (Module.finrank ℚ K) *
                    (max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
                      ∏ i, BakerWustholz.modifiedHeight φ (α i)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hHle' hPhnn) (le_of_lt hCpos)
              calc kappa' n (Module.finrank ℚ K) r v1 c * hL b (Module.finrank ℚ K) *
                    (∏ j, σ1 j)
                  ≤ kappa' n (Module.finrank ℚ K) r v1 c * hL b (Module.finrank ℚ K) *
                      (kappa n (Module.finrank ℚ K) r v1 c *
                        ∏ i, BakerWustholz.modifiedHeight φ (α i)) := h1
                _ = (kappa' n (Module.finrank ℚ K) r v1 c *
                      kappa n (Module.finrank ℚ K) r v1 c) *
                      (hL b (Module.finrank ℚ K) *
                        ∏ i, BakerWustholz.modifiedHeight φ (α i)) := h2
                _ ≤ BakerWustholz.C n (Module.finrank ℚ K) *
                      (hL b (Module.finrank ℚ K) *
                        ∏ i, BakerWustholz.modifiedHeight φ (α i)) := h3
                _ ≤ BakerWustholz.C n (Module.finrank ℚ K) *
                      (max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
                        ∏ i, BakerWustholz.modifiedHeight φ (α i)) := h4
                _ = BakerWustholz.C n (Module.finrank ℚ K) *
                      max (Real.log B) (1 / (Module.finrank ℚ K : ℝ)) *
                        (∏ i, BakerWustholz.modifiedHeight φ (α i)) := by ring
            have hstep := (bw_arith_step51 n (Module.finrank ℚ K) r v1 c
              (hL b (Module.finrank ℚ K)) σ1 hn hd (by omega) hHpos hst_c1 hst_c2 hσpos).2
            have h10 : Real.log ‖lam φ α b‖ ≤
                -(9 * 2 ^ r * (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v1) : ℝ) *
                  pD r (Module.finrank ℚ K) σ1) :=
              le_trans (le_of_lt hfail)
                (le_trans (neg_le_neg hkey) (neg_le_neg hstep))
            obtain ⟨ι, hι⟩ := bw_iota_exists φ α b k c hst hr2 v1 L1 α1 σ1 hBH1
            obtain ⟨p, hp0, hp9, hp12⟩ := aux_poly φ α b k c hst hr2 v1 L1 α1 σ1 hBH1 ι hι
            obtain ⟨P, hP⟩ := analytic_core φ α b k c hst hr2 v1 L1 α1 σ1 hBH1 ι hι p hp0 hp9 hp12 h10
            obtain ⟨ρ, hρ1, hρlt, L', α'', σ', hBH'⟩ :=
              group_reduction φ α b k c hst hr2 v1 L1 α1 σ1 hBH1 ι hι h10 P hP
            exact (Nat.find_min hex hρlt) ⟨v1, L', α'', σ', hBH'⟩

/-- BW §5 + §9 + §11 assembly: the bound for `ℚ`-independent principal logarithms, given the
bound for fewer logarithms (used when the coefficient of the largest-height `αₖ` is `0`). -/
theorem bw_independent {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (hind : LinearIndependent ℚ (fun i => Complex.log (φ (α i))))
    (IH : ∀ m < n, ∀ β : Fin m → K, (∀ i, β i ≠ 0) → BWHolds φ β) :
    BWHolds φ α := by
  classical
  intro b B hB hbB hΛ
  have hb_ne : b ≠ 0 := by
    intro h0
    exact hΛ (by simp [lam, h0])
  set g : ℤ := Finset.univ.gcd b with hg
  have hg_ne : g ≠ 0 := by
    rw [hg]
    intro h0
    rw [Finset.gcd_eq_zero_iff] at h0
    exact hb_ne (funext fun i => h0 i (Finset.mem_univ i))
  set b0 : Fin n → ℤ := fun i => b i / g with hb0
  have hb_eq : ∀ i, b i = g * b0 i := by
    intro i
    have hdvd : g ∣ b i := by rw [hg]; exact Finset.gcd_dvd (Finset.mem_univ i)
    rw [hb0]
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hb0_gcd : Finset.univ.gcd b0 = 1 := by
    have h1 : Finset.univ.gcd (fun i => g * b0 i) = g := by
      rw [show (fun i => g * b0 i) = b from funext fun i => (hb_eq i).symm, hg]
    have h2 : Finset.univ.gcd (fun i => g * b0 i) = normalize g * Finset.univ.gcd b0 :=
      Finset.gcd_mul_left
    rw [h1, Int.normalize_of_nonneg (bwLocal938_bw_gcd_nonneg _ _)] at h2
    exact mul_left_cancel₀ hg_ne (h2.symm.trans (by ring))
  have hb0_bound : ∀ i, (b0 i).natAbs ≤ B := by
    intro i
    have hg1 : 1 ≤ g.natAbs := Int.natAbs_pos.mpr hg_ne
    have hmul : (b i).natAbs = g.natAbs * (b0 i).natAbs := by
      rw [hb_eq i, Int.natAbs_mul]
    calc (b0 i).natAbs ≤ g.natAbs * (b0 i).natAbs := by
          have := Nat.mul_le_mul_right ((b0 i).natAbs) hg1
          simpa using this
      _ = (b i).natAbs := hmul.symm
      _ ≤ B := hbB i
  have hprod : lam φ α b = (g : ℂ) * lam φ α b0 := by
    simp only [lam]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_eq i]
    push_cast
    ring
  have hnorm : ‖lam φ α b0‖ ≤ ‖lam φ α b‖ := by
    rw [hprod, norm_mul]
    have hg1 : (1 : ℝ) ≤ ‖(g : ℂ)‖ := by
      have hgc : ‖(g : ℂ)‖ = (g.natAbs : ℝ) := by
        rw [Complex.norm_intCast]; simp
      rw [hgc]
      exact_mod_cast Int.natAbs_pos.mpr hg_ne
    calc ‖lam φ α b0‖ = 1 * ‖lam φ α b0‖ := (one_mul _).symm
      _ ≤ ‖(g : ℂ)‖ * ‖lam φ α b0‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)
  have hΛ0 : lam φ α b0 ≠ 0 := by
    intro h0
    apply hΛ
    rw [hprod, h0, mul_zero]
  have hmain := bwLocal938_bw_primitive_bound φ α hα b0 hb0_gcd hind IH hB hb0_bound hΛ0
  exact le_trans hmain (Real.log_le_log (norm_pos_iff.mpr hΛ0) hnorm)

end Work.BW

end

/- SOURCE: Submission.Work.BW.relation_lattice_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! ## Infrastructure for the relation lattice of a family of logarithms

For a number field `K`, an embedding `φ : K →+* ℂ`, non-zero `α : Fin m → K` and complex
logarithms `ℓ i` of `φ (α i)`, we study

  `Γ = {y : Fin m → ℤ | ∏ᵢ αᵢ^{yᵢ} ∈ μ(K)}`.

Everything in this file is *qualitative*: `Γ` is closed under `+`, `-`, `•`, and
`Γ = {y | θ(y) ∈ 2πiℚ}` where `θ(y) = ∑ᵢ yᵢℓᵢ`, with `Γ = ℤ^m ∩ Vrel ℓ` for the `ℚ`-subspace
`Vrel ℓ = {v ∈ ℚ^m | ∑ᵢ vᵢℓᵢ ∈ 2πiℚ}`.  The rank bound `dim_ℚ Vrel ℓ ≤ 2` (from the
non-degeneracy hypotheses) lives in `Submission.Work.BW.relation_lattice_Vrel_finrank_le_two`,
which imports this module. -/

/-- The log-form `θ(y) = ∑ᵢ yᵢ ℓᵢ`. -/
noncomputable def thetaC {m : ℕ} (ℓ : Fin m → ℂ) (y : Fin m → ℤ) : ℂ :=
  ∑ i, (y i : ℂ) * ℓ i

/-- `MuRelC α y` says `∏ᵢ αᵢ^{yᵢ}` is a root of unity, i.e. `y` lies in `Γ`. -/
def MuRelC {K : Type*} [Field K] {m : ℕ} (α : Fin m → K) (y : Fin m → ℤ) : Prop :=
  IsOfFinOrder (∏ i, α i ^ (y i : ℤ))

section ThetaAlg

variable {m : ℕ}

@[simp] lemma thetaC_zero (ℓ : Fin m → ℂ) : thetaC ℓ 0 = 0 := by
  simp [thetaC]

lemma thetaC_add (ℓ : Fin m → ℂ) (y z : Fin m → ℤ) :
    thetaC ℓ (y + z) = thetaC ℓ y + thetaC ℓ z := by
  simp only [thetaC, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma thetaC_neg (ℓ : Fin m → ℂ) (y : Fin m → ℤ) : thetaC ℓ (-y) = -thetaC ℓ y := by
  simp only [thetaC, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma thetaC_smul (ℓ : Fin m → ℂ) (k : ℤ) (y : Fin m → ℤ) :
    thetaC ℓ (k • y) = (k : ℂ) * thetaC ℓ y := by
  simp only [thetaC, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end ThetaAlg

section Structure

variable {K : Type*} [Field K] {m : ℕ}

/-- `0 ∈ Γ`. -/
lemma MuRelC_zero (α : Fin m → K) : MuRelC α 0 := by
  rw [MuRelC]
  simpa using isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩

/-- `Γ` is closed under addition. -/
lemma MuRelC_add {α : Fin m → K} (hα : ∀ i, α i ≠ 0) {y z : Fin m → ℤ}
    (hy : MuRelC α y) (hz : MuRelC α z) : MuRelC α (y + z) := by
  rw [MuRelC] at hy hz ⊢
  obtain ⟨n, hn, hny⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  obtain ⟨n', hn', hn'z⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨n * n', Nat.mul_pos hn hn', ?_⟩
  have hprod : (∏ i, α i ^ ((y + z) i : ℤ)) =
      (∏ i, α i ^ (y i : ℤ)) * (∏ i, α i ^ (z i : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hα i)]
  have key : (∏ i, α i ^ (y i : ℤ)) ^ (n * n') = 1 := by rw [pow_mul, hny, one_pow]
  have key' : (∏ i, α i ^ (z i : ℤ)) ^ (n * n') = 1 := by
    rw [mul_comm, pow_mul, hn'z, one_pow]
  rw [hprod, mul_pow, key, key', one_mul]

/-- `Γ` is closed under negation. -/
lemma MuRelC_neg {α : Fin m → K} (hα : ∀ i, α i ≠ 0) {y : Fin m → ℤ}
    (hy : MuRelC α y) : MuRelC α (-y) := by
  rw [MuRelC] at hy ⊢
  obtain ⟨n, hn, hny⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, ?_⟩
  have hprod : (∏ i, α i ^ ((-y) i : ℤ)) = (∏ i, α i ^ (y i : ℤ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]
  rw [hprod, inv_pow, hny, inv_one]

/-- `Γ` is closed under integer scaling. -/
lemma MuRelC_smul {α : Fin m → K} (hα : ∀ i, α i ≠ 0) (k : ℤ) {y : Fin m → ℤ}
    (hy : MuRelC α y) : MuRelC α (k • y) := by
  rw [MuRelC] at hy ⊢
  obtain ⟨n, hn, hny⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, ?_⟩
  have hprod : (∏ i, α i ^ ((k • y) i : ℤ)) = (∏ i, α i ^ (y i : ℤ)) ^ k := by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, zpow_mul']
  rw [hprod]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hny, one_zpow]

end Structure

section ExpChar

variable {K : Type*} [Field K] {m : ℕ}

/-- The exponential of the log-form is `φ` applied to the corresponding product. -/
lemma exp_thetaC (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (y : Fin m → ℤ) :
    Complex.exp (thetaC ℓ y) = φ (∏ i, α i ^ (y i : ℤ)) := by
  rw [thetaC, Complex.exp_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]

/-- `φ x` is a root of unity iff `x` is. -/
lemma isOfFinOrder_map_iff (φ : K →+* ℂ) (x : K) :
    IsOfFinOrder (φ x) ↔ IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, hxn⟩
    exact ⟨n, hn, φ.injective (by rw [map_pow, hxn, map_one])⟩
  · rintro ⟨n, hn, hxn⟩
    exact ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩

/-- `exp (2πi q)` is a root of unity for every rational `q`. -/
lemma isOfFinOrder_exp_rat_two_pi_I (q : ℚ) :
    IsOfFinOrder (Complex.exp ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨q.den, q.den_pos, ?_⟩
  have hnum : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
    have h : (q : ℚ) * (q.den : ℚ) = q.num := by
      have h2 := Rat.num_div_den q
      rw [div_eq_iff] at h2
      · linarith [h2]
      · exact_mod_cast q.den_nz
    exact_mod_cast h
  have hbase : Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
    simp
  calc Complex.exp ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ^ q.den
      = Complex.exp ((q.den : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
        (Complex.exp_nat_mul _ q.den).symm
    _ = Complex.exp (((q : ℂ) * (q.den : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by ring_nf
    _ = Complex.exp ((q.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by rw [hnum]
    _ = Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ^ q.num := by
        have hh := Complex.exp_int_mul ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) q.num
        rw [← hh]
    _ = 1 := by rw [hbase, one_zpow]

/-- `Γ`-membership is exactly the condition `θ(y) ∈ 2πiℚ`. -/
theorem muRelC_iff_exists_rat (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (y : Fin m → ℤ) :
    MuRelC α y ↔ ∃ q : ℚ, thetaC ℓ y = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  constructor
  · intro hy
    rw [MuRelC] at hy
    have hφ : IsOfFinOrder (φ (∏ i, α i ^ (y i : ℤ))) := (isOfFinOrder_map_iff φ _).mpr hy
    rw [← exp_thetaC φ α ℓ hℓ y] at hφ
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp hφ
    have hexp : Complex.exp ((n : ℂ) * thetaC ℓ y) = 1 := by
      rw [Complex.exp_nat_mul, hn1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨(k : ℚ) / n, ?_⟩
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : thetaC ℓ y * (n : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [mul_comm]; exact hk
    have hcast : (((k : ℚ) / n : ℚ) : ℂ) = (k : ℂ) / (n : ℂ) := by push_cast; ring
    rw [hcast, div_mul_eq_mul_div, eq_div_iff hnC]
    exact h2
  · rintro ⟨q, hq⟩
    rw [MuRelC]
    have h : Complex.exp (thetaC ℓ y) = φ (∏ i, α i ^ (y i : ℤ)) := exp_thetaC φ α ℓ hℓ y
    rw [hq] at h
    have hqru := isOfFinOrder_exp_rat_two_pi_I q
    rw [h] at hqru
    exact (isOfFinOrder_map_iff φ _).mp hqru

end ExpChar

section Vrel

variable {m : ℕ}

/-- The `ℚ`-subspace `V = {v ∈ ℚ^m | ∑ᵢ vᵢℓᵢ ∈ 2πiℚ}`; `Γ` is `ℤ^m ∩ V`. -/
noncomputable def Vrel (ℓ : Fin m → ℂ) : Submodule ℚ (Fin m → ℚ) where
  carrier := {v | ∃ q : ℚ, (∑ i, (v i : ℂ) * ℓ i) = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v w ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h1 : (∑ i, ((v + w) i : ℂ) * ℓ i)
        = (∑ i, (v i : ℂ) * ℓ i) + (∑ i, (w i : ℂ) * ℓ i) := by
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [h1, hq, hq']
    push_cast; ring
  smul_mem' := by
    rintro c v ⟨q, hq⟩
    refine ⟨c * q, ?_⟩
    have h1 : (∑ i, ((c • v) i : ℂ) * ℓ i) = (c : ℂ) * (∑ i, (v i : ℂ) * ℓ i) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [h1, hq]
    push_cast; ring

end Vrel

section Saturation

variable {K : Type*} [Field K] {m : ℕ}

/-- `Γ` is exactly the set of lattice points of `Vrel ℓ`. -/
theorem muRelC_iff_mem_Vrel (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (y : Fin m → ℤ) :
    MuRelC α y ↔ (fun i => (y i : ℚ)) ∈ Vrel ℓ := by
  rw [muRelC_iff_exists_rat φ α ℓ hℓ y]
  exact Iff.rfl

end Saturation

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_relation_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The scalar action of `ℚ` on `ℂ` agrees with multiplication by the cast. -/
private lemma bwLocal940_sum_smul_eq_sum_mul {m : ℕ} (f : Fin m → ℚ) (ℓ : Fin m → ℂ) :
    ∑ i, f i • ℓ i = ∑ i, (f i : ℂ) * ℓ i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def]
  simp

/-- If `ℓ : Fin m → ℂ` is a minimal dependent family over `ℚ` (dependent as a whole, but
every subfamily obtained by deleting one index is independent), then there is a rational
relation `r` on `ℓ` with some nonzero entry, and *every* rational relation on `ℓ` is a
scalar multiple of `r`. -/
theorem exists_relation_span {m : ℕ} (ℓ : Fin m → ℂ)
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j)) :
    ∃ r : Fin m → ℚ, (∃ i, r i ≠ 0) ∧ (∑ i, (r i : ℂ) * ℓ i) = 0 ∧
      ∀ v : Fin m → ℚ, (∑ i, (v i : ℂ) * ℓ i) = 0 → ∃ c : ℚ, v = c • r := by
  classical
  -- A nonzero rational relation `r` exists, since `ℓ` is linearly dependent over `ℚ`.
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨r, hr, j, hrj⟩ := hdep
  have hr0 : ∑ i, (r i : ℂ) * ℓ i = 0 := by
    rw [← bwLocal940_sum_smul_eq_sum_mul r ℓ]; exact hr
  refine ⟨r, ⟨j, hrj⟩, hr0, ?_⟩
  -- Every relation `v` is proportional to `r`.
  intro v hv
  have hv0 : ∑ i, v i • ℓ i = 0 := by rw [bwLocal940_sum_smul_eq_sum_mul v ℓ]; exact hv
  set c : ℚ := v j / r j with hc
  refine ⟨c, ?_⟩
  -- `w := v - c • r` is a relation vanishing at `j`; minimality forces `w = 0`.
  set w : Fin m → ℚ := fun i => v i - c * r i with hw
  have hwj : w j = 0 := by
    simp only [hw]
    rw [hc, div_mul_cancel₀ _ hrj, sub_self]
  have hsum_w : ∑ i, w i • ℓ i = 0 := by
    have hpt : ∀ i, w i • ℓ i = v i • ℓ i - c • (r i • ℓ i) := by
      intro i
      simp only [hw]
      rw [sub_smul, ← smul_smul]
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hv0, hr, smul_zero, sub_zero]
  have hsub : ∑ x : {x : Fin m // x ≠ j}, w x • ℓ x = 0 := by
    rw [← Finset.sum_subtype (Finset.univ.erase j) (p := fun x => x ≠ j)
          (fun x => by simp [Finset.mem_erase]) (fun x => w x • ℓ x)]
    rw [Finset.sum_erase Finset.univ (f := fun x => w x • ℓ x) (by simp [hwj])]
    exact hsum_w
  have hind : ∀ x : {x : Fin m // x ≠ j}, w x = 0 :=
    Fintype.linearIndependent_iff.mp (hmin j) (fun x => w x) hsub
  have hw0 : w = 0 := by
    funext i
    by_cases hi : i = j
    · subst hi; exact hwj
    · exact hind ⟨i, hi⟩
  funext i
  have hwi : v i - c * r i = 0 := by
    have := congr_fun hw0 i
    simpa [hw] using this
  rw [show v i = c * r i by linarith]
  simp [Pi.smul_apply]

end Work.BW

end

/- SOURCE: Submission.Work.BW.relation_lattice_Vrel_finrank_le_two -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Work.BW

open Complex

/-! ## The `ℚ`-dimension of `Vrel ℓ`

For a family of complex logarithms `ℓ : Fin m → ℂ` we study

  `Vrel ℓ = {v : Fin m → ℚ | ∑ᵢ vᵢℓᵢ ∈ 2πiℚ}`,

the `ℚ`-form of the relation lattice of `ℓ`.  If `ℓ` is `ℚ`-dependent but every one of its
`m - 1`-element subfamilies is `ℚ`-independent, then `dim_ℚ (Vrel ℓ) ≤ 2`:

* the kernel `K` of the linear form `v ↦ ∑ᵢ vᵢℓᵢ` is spanned by the (unique up to scalars)
  relation between the `ℓᵢ`, so `dim K ≤ 1` (`hmin`);
* modulo `K`, an element of `Vrel ℓ` is determined by the residue class of `∑ᵢ vᵢℓᵢ` in
  `ℂ ⧸ (2πiℚ)`, which is one-dimensional because `2πiℚ` is one-dimensional over `ℚ`.

Both bounds combine to `dim Vrel ℓ ≤ 1 + 1 = 2`. -/

/-- The `ℚ`-linear form `v ↦ ∑ᵢ vᵢℓᵢ` on rational exponent vectors. Its kernel is the space of
`ℚ`-linear relations between the `ℓᵢ`, and `Vrel ℓ` is the preimage of `2πiℚ` under it. -/
noncomputable def formQ {m : ℕ} (ℓ : Fin m → ℂ) : (Fin m → ℚ) →ₗ[ℚ] ℂ where
  toFun v := ∑ i, (v i : ℂ) * ℓ i
  map_add' v w := by simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, Rat.smul_def, Rat.cast_id]
    show (∑ i, ((c * v i : ℚ) : ℂ) * ℓ i) = (c : ℂ) * (∑ i, (v i : ℂ) * ℓ i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring

@[simp] lemma formQ_apply {m : ℕ} (ℓ : Fin m → ℂ) (v : Fin m → ℚ) :
    formQ ℓ v = ∑ i, (v i : ℂ) * ℓ i := rfl

/-- Membership in `Vrel ℓ`, transported to the linear form `formQ ℓ`. -/
@[simp] lemma mem_Vrel {m : ℕ} (ℓ : Fin m → ℂ) (v : Fin m → ℚ) :
    v ∈ Vrel ℓ ↔ ∃ q : ℚ, formQ ℓ v = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := Iff.rfl

theorem relation_lattice_Vrel_finrank_le_two {m : ℕ} (ℓ : Fin m → ℂ)
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j)) :
    Module.finrank ℚ (Vrel ℓ) ≤ 2 := by
  obtain ⟨r, -, hr0, hrel⟩ := exists_relation_span ℓ hdep hmin
  have hrs : formQ ℓ r = 0 := hr0
  -- the kernel of `formQ ℓ` is spanned by the single relation `r`
  have hker : (formQ ℓ).ker = Submodule.span ℚ ({r} : Set (Fin m → ℚ)) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [Submodule.mem_span_singleton]
      rw [LinearMap.mem_ker] at hv
      obtain ⟨c, hc⟩ := hrel v hv
      exact ⟨c, hc.symm⟩
    · intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, hc⟩ := hv
      rw [LinearMap.mem_ker, ← hc, map_smul, hrs, smul_zero]
  by_cases hA : ∀ v ∈ Vrel ℓ, formQ ℓ v = 0
  · -- `Vrel ℓ` is contained in the one-dimensional kernel
    have hle : Vrel ℓ ≤ (formQ ℓ).ker := fun v hv => by
      rw [LinearMap.mem_ker]; exact hA v hv
    calc Module.finrank ℚ (Vrel ℓ) ≤ Module.finrank ℚ ((formQ ℓ).ker) :=
          Submodule.finrank_mono hle
      _ = Module.finrank ℚ (Submodule.span ℚ ({r} : Set (Fin m → ℚ))) := by rw [hker]
      _ ≤ 1 := by
            have h := finrank_span_le_card (R := ℚ) ({r} : Set (Fin m → ℚ))
            simpa using h
      _ ≤ 2 := by norm_num
  · -- otherwise `Vrel ℓ` is contained in `span {w, r}` for a suitable `w`
    push Not at hA
    obtain ⟨v0, hv0, hv0ne⟩ := hA
    rw [mem_Vrel] at hv0
    obtain ⟨q, hq⟩ := hv0
    have hqne : q ≠ 0 := by
      rintro rfl
      simp at hq
      exact hv0ne hq
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqne
    set w : Fin m → ℚ := q⁻¹ • v0 with hw
    have hwV : formQ ℓ w = (1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hw, map_smul, hq, Rat.smul_def]
      rw [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
    have hVle : Vrel ℓ ≤ Submodule.span ℚ ({w, r} : Set (Fin m → ℚ)) := by
      intro u hu
      obtain ⟨qu, hqu⟩ := (mem_Vrel ℓ u).mp hu
      have hmem : u - qu • w ∈ (formQ ℓ).ker := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hqu, hwV, Rat.smul_def]
        ring
      rw [hker] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hueq : u = qu • w + c • r := by rw [hc]; abel
      rw [hueq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ qu (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
    calc Module.finrank ℚ (Vrel ℓ) ≤
            Module.finrank ℚ (Submodule.span ℚ ({w, r} : Set (Fin m → ℚ))) :=
          Submodule.finrank_mono hVle
      _ ≤ 2 := by
          refine le_trans (finrank_span_le_card (R := ℚ) ({w, r} : Set (Fin m → ℚ))) ?_
          simp only [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_le_two

end Work.BW

end

/- SOURCE: Submission.Work.BW.aligned_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The torsion-relation lattice and its weighted `ℓ¹`-norm

Structure theory for the torsion-relation lattice

`Γ = {y : Fin m → ℤ | IsOfFinOrder (∏ i, α i ^ (y i))}`

of a family `α : Fin m → K` in a number field, together with the weighted `ℓ¹`-norm
`F c y = ∑ i, |y i| · c i`.  Everything here is elementary (submodule/lattice algebra and real
arithmetic); the quantitative input (Waldschmidt's relation bound) lives elsewhere.
-/

namespace Work.BW

open Complex

variable {K : Type*} [Field K] [NumberField K]

/-- The torsion-relation lattice `Γ = {y | ∏ i, α i ^ (y i) ∈ μ(K)}` as a `ℤ`-submodule of `ℤ^m`. -/
def GammaSub {m : ℕ} (α : Fin m → K) (hα : ∀ i, α i ≠ 0) : Submodule ℤ (Fin m → ℤ) where
  carrier := {y | MuRelC α y}
  zero_mem' := MuRelC_zero α
  add_mem' := fun hy hz => MuRelC_add hα hy hz
  smul_mem' := fun k _ hy => MuRelC_smul hα k hy

@[simp] lemma mem_GammaSub {m : ℕ} {α : Fin m → K} {hα : ∀ i, α i ≠ 0} {y : Fin m → ℤ} :
    y ∈ GammaSub α hα ↔ MuRelC α y := Iff.rfl

/-- Membership in `Γ` is exactly `θ y ∈ 2πiℚ`. -/
lemma mem_GammaSub_iff_exists_rat {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K)
    (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (y : Fin m → ℤ) :
    y ∈ GammaSub α hα ↔ ∃ q : ℚ, thetaC ℓ y = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) :=
  muRelC_iff_exists_rat φ α ℓ hℓ y

/-- `Γ` consists of the lattice points of the rational subspace `Vrel ℓ`. -/
lemma GammaSub_mem_Vrel {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0)
    (ℓ : Fin m → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) {y : Fin m → ℤ}
    (hy : y ∈ GammaSub α hα) : (fun i => (y i : ℚ)) ∈ Vrel ℓ :=
  (muRelC_iff_mem_Vrel φ α ℓ hℓ y).mp hy

section WNorm

/-- The weighted `ℓ¹`-norm `F c y = ∑ i, |y i| * c i` on exponent vectors. -/
noncomputable def wn {m : ℕ} (c : Fin m → ℝ) (y : Fin m → ℤ) : ℝ :=
  ∑ i, |(y i : ℝ)| * c i

lemma wn_nonneg {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (y : Fin m → ℤ) :
    0 ≤ wn c y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hc i)

@[simp] lemma wn_zero {m : ℕ} (c : Fin m → ℝ) : wn c 0 = 0 := by
  simp [wn]

lemma wn_neg {m : ℕ} (c : Fin m → ℝ) (y : Fin m → ℤ) : wn c (-y) = wn c y := by
  simp [wn]

lemma wn_smul {m : ℕ} (c : Fin m → ℝ) (a : ℤ) (y : Fin m → ℤ) :
    wn c (a • y) = |(a : ℝ)| * wn c y := by
  simp only [wn, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma wn_add_le {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (y z : Fin m → ℤ) :
    wn c (y + z) ≤ wn c y + wn c z := by
  simp only [wn, Pi.add_apply, Int.cast_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    calc |(y i : ℝ) + (z i : ℝ)| * c i
        ≤ (|(y i : ℝ)| + |(z i : ℝ)|) * c i :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (hc i)
      _ = |(y i : ℝ)| * c i + |(z i : ℝ)| * c i := by ring

lemma wn_sub_le {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (y z : Fin m → ℤ) :
    wn c (y - z) ≤ wn c y + wn c z := by
  have h := wn_add_le c hc y (-z)
  simpa [sub_eq_add_neg, wn_neg] using h

lemma wn_single_le {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (y : Fin m → ℤ)
    (i : Fin m) : |(y i : ℝ)| * c i ≤ wn c y :=
  Finset.single_le_sum (f := fun i => |(y i : ℝ)| * c i)
    (fun i _ => mul_nonneg (abs_nonneg _) (hc i)) (Finset.mem_univ i)

end WNorm

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_primitive_kernel -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-!
# Existence of a primitive element of the torsion-relation kernel with bounded weight

Given logarithms `ℓ : Fin m → ℂ` and a nonzero integer vector `t` in the kernel of the
`ℤ`-linear form `θ y = ∑ i, y i * ℓ i`, we produce a *primitive* nonzero kernel element `r`
(i.e. `r ≠ k • y` for every kernel element `y` and every integer `k` with `|k| ≥ 2`, the
"division" order) whose weighted `ℓ¹`-weight `wn c r = ∑ i, |r i| * c i` does not exceed
that of `t`.

The mathematics is elementary: dividing a nonzero kernel element `y` by an integer `k` with
`|k| ≥ 2` strictly decreases the quantity `∑ i, |y i|` (it is divided by `|k|`), and does not
increase the nonnegative weight `wn c`.  Iterating this "division descent" terminates, and the
terminal element is exactly a primitive one.
-/

section Helpers

variable {m : ℕ}

/-- Dividing by `k` with `|k| ≥ 2` does not increase the (nonnegative) weighted weight. -/
private lemma bwLocal943_wn_le_wn_smul (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) {k : ℤ} (hk : 2 ≤ |k|)
    (y : Fin m → ℤ) : wn c y ≤ wn c (k • y) := by
  rw [wn_smul, ← Int.cast_abs]
  have h2 : (2 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast hk
  nlinarith [wn_nonneg c hc y]

/-- Dividing a nonzero vector by `k` with `|k| ≥ 2` strictly decreases `∑ i, |y i|`. -/
private lemma bwLocal943_sum_natAbs_lt_of_smul {k : ℤ} (hk : 2 ≤ |k|) {y y' : Fin m → ℤ}
    (hy : y = k • y') (hy' : y' ≠ 0) : ∑ i, (y' i).natAbs < ∑ i, (y i).natAbs := by
  have h1 : ∑ i, ((k • y') i).natAbs = k.natAbs * ∑ i, (y' i).natAbs := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    rw [Finset.mul_sum]
  rw [hy, h1]
  have hk' : 2 ≤ k.natAbs := by
    have : (2 : ℤ) ≤ (k.natAbs : ℤ) := by simpa [Int.natCast_natAbs] using hk
    omega
  have hex : ∃ i, y' i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy' (funext h)
  obtain ⟨i, hi⟩ := hex
  have hSpos : 1 ≤ ∑ i, (y' i).natAbs := by
    have hpos : 0 < (y' i).natAbs := Int.natAbs_pos.mpr hi
    have := Finset.single_le_sum (f := fun i => (y' i).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hle : 2 * (∑ i, (y' i).natAbs) ≤ k.natAbs * (∑ i, (y' i).natAbs) :=
    Nat.mul_le_mul_right _ hk'
  omega

/-- **Division descent.**  Any nonzero kernel element of weight at most `W` has a primitive
multiple-free representative (in the division order) of weight at most `W`. -/
private lemma bwLocal943_exists_primitive_of_weight_le (ℓ : Fin m → ℂ) (c : Fin m → ℝ)
    (hc : ∀ i, 0 ≤ c i) (W : ℝ) :
    ∀ y : Fin m → ℤ, thetaC ℓ y = 0 → y ≠ 0 → wn c y ≤ W →
      ∃ r : Fin m → ℤ, thetaC ℓ r = 0 ∧ r ≠ 0 ∧
        (∀ (k : ℤ) (y : Fin m → ℤ), thetaC ℓ y = 0 → 2 ≤ |k| → k • y ≠ r) ∧
        wn c r ≤ W := by
  have key : ∀ n : ℕ, ∀ y : Fin m → ℤ, (∑ i, (y i).natAbs) ≤ n → thetaC ℓ y = 0 →
      y ≠ 0 → wn c y ≤ W →
      ∃ r : Fin m → ℤ, thetaC ℓ r = 0 ∧ r ≠ 0 ∧
        (∀ (k : ℤ) (y : Fin m → ℤ), thetaC ℓ y = 0 → 2 ≤ |k| → k • y ≠ r) ∧
        wn c r ≤ W := by
    intro n
    induction n with
    | zero =>
      intro y hy0 _ hyne _
      exfalso
      have hsum : (∑ i, (y i).natAbs) = 0 := Nat.le_zero.mp hy0
      apply hyne
      funext i
      have h0 : (y i).natAbs = 0 := by
        have := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        simpa using this
      simpa using Int.natAbs_eq_zero.mp h0
    | succ n ih =>
      intro y hy hz0 hyne hW
      by_cases hprim : ∀ (k : ℤ) (z : Fin m → ℤ), thetaC ℓ z = 0 → 2 ≤ |k| → k • z ≠ y
      · exact ⟨y, hz0, hyne, hprim, hW⟩
      · push Not at hprim
        obtain ⟨k, z, hz, hk, hkz⟩ := hprim
        have hzne : z ≠ 0 := by
          intro hz0'
          apply hyne
          rw [← hkz, hz0', smul_zero]
        have hzW : wn c z ≤ W := by
          calc wn c z ≤ wn c (k • z) := bwLocal943_wn_le_wn_smul c hc hk z
            _ = wn c y := by rw [hkz]
            _ ≤ W := hW
        have hlt : (∑ i, (z i).natAbs) < (∑ i, (y i).natAbs) :=
          bwLocal943_sum_natAbs_lt_of_smul hk hkz.symm hzne
        have hsum_le : (∑ i, (z i).natAbs) ≤ n := by omega
        exact ih z hsum_le hz hzne hzW
  intro y hy hyne hW
  exact key (∑ i, (y i).natAbs) y le_rfl hy hyne hW

end Helpers

theorem exists_primitive_kernel {m : ℕ} (ℓ : Fin m → ℂ) (t : Fin m → ℤ) (ht : thetaC ℓ t = 0)
    (ht0 : t ≠ 0) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ r : Fin m → ℤ, thetaC ℓ r = 0 ∧ r ≠ 0 ∧
      (∀ (k : ℤ) (y : Fin m → ℤ), thetaC ℓ y = 0 → 2 ≤ |k| → k • y ≠ r) ∧
      wn c r ≤ wn c t :=
  bwLocal943_exists_primitive_of_weight_le ℓ c hc (wn c t) t ht ht0 le_rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic core of the "F" bound in the Baker--Wüstholz proof: for `d ≥ 1` and any `m`,
`m · d · (9(m-1)d^3)^{m-1} ≤ (9 m d^3)^m`. -/
theorem F_bound_arith (m : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (m : ℝ) * d * (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) ≤ (9 * (m : ℝ) * d ^ 3) ^ m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hd0 : (0 : ℝ) ≤ d := by linarith
    have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
    have hsub : (n + 1) - 1 = n := by omega
    rw [hcast, hsub]
    -- `9 n d^3 ≤ 9 (n+1) d^3`, so the `n`-th powers are comparable
    have hA0 : (0 : ℝ) ≤ 9 * (n : ℝ) * d ^ 3 := by positivity
    have hAB : 9 * (n : ℝ) * d ^ 3 ≤ 9 * ((n + 1 : ℕ) : ℝ) * d ^ 3 := by
      have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 9 * d ^ 3 by positivity)]
    have step1 : (9 * (n : ℝ) * d ^ 3) ^ n ≤ (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ n :=
      pow_le_pow_left₀ hA0 hAB n
    have hnd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * d := by positivity
    have step2 : ((n + 1 : ℕ) : ℝ) * d * (9 * (n : ℝ) * d ^ 3) ^ n ≤
                 ((n + 1 : ℕ) : ℝ) * d * (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ n :=
      mul_le_mul_of_nonneg_left step1 hnd
    -- the remaining factor: `d ≤ 9 d^3`
    have hd_le : d ≤ 9 * d ^ 3 := by
      have h1 : (1 : ℝ) ≤ d ^ 2 := by nlinarith [sq_nonneg (d - 1)]
      have h2 : d * 1 ≤ d * d ^ 2 := mul_le_mul_of_nonneg_left h1 hd0
      nlinarith [h2]
    have hle : ((n + 1 : ℕ) : ℝ) * d ≤ 9 * ((n + 1 : ℕ) : ℝ) * d ^ 3 := by
      have h2 : ((n + 1 : ℕ) : ℝ) * d ≤ ((n + 1 : ℕ) : ℝ) * (9 * d ^ 3) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
      linarith [h2]
    have hBpow : (0 : ℝ) ≤ (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ n := by positivity
    have step3 : ((n + 1 : ℕ) : ℝ) * d * (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ n ≤
                 (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ (n + 1) := by
      have h3 := mul_le_mul_of_nonneg_right hle hBpow
      have hp : (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ (n + 1)
          = 9 * ((n + 1 : ℕ) : ℝ) * d ^ 3 * (9 * ((n + 1 : ℕ) : ℝ) * d ^ 3) ^ n :=
        pow_succ' _ n
      rw [hp]
      exact h3
    exact le_trans step2 step3

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_mul_prod_erase -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

lemma sum_mul_prod_erase {m : ℕ} (h : Fin m → ℝ) :
    ∑ i, h i * ∏ j ∈ Finset.univ.erase i, h j = (m : ℝ) * ∏ i, h i := by
  have hterm : ∀ i : Fin m, h i * ∏ j ∈ Finset.univ.erase i, h j = ∏ i, h i := by
    intro i
    rw [Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_of_waldschmidt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The `F`-bound obtained from Waldschmidt's relation bound

BW §6 reduces the lower bound for a linear form in logarithms to a bound on the weighted
`ℓ¹`-norm `F c y = ∑ᵢ |yᵢ| cᵢ` of an integer relation `y`, with weights `cᵢ = d · h'(αᵢ, ℓᵢ)`
where `d = [K : ℚ]` and `h'` is the modified height `Defs.hmod`.

Waldschmidt's bound controls each *coordinate* of `y` separately:

  `|y_k| ≤ (9 (m-1) d³)^{m-1} · ∏_{j ≠ k} h'(α_j, ℓ_j)`,

(`y` is a rational relation whose *proper* subfamilies are independent, so `y` is determined up to
a scalar; the coordinate bounds are the input) and this file turns that coordinatewise statement
into the statement about `F`.

The mathematics is elementary.  Multiply the bound for `|t_k|` by the nonnegative weight
`d · h'(α_k, ℓ_k) ≥ 0` and sum over `k`: each summand is the same number,

  `d h_k · C · ∏_{j ≠ k} h_j = d · C · ∏_j h_j`  since  `h_k · ∏_{j ≠ k} h_j = ∏_j h_j`,

so the weighted sum is `m d C ∏_j h_j`.  The remaining scalar inequality
`m d (9(m-1)d³)^{m-1} ≤ (9 m d³)^m` (valid for `d ≥ 1`, and for `m = 0` as well) is
`Work.BW.F_bound_arith`; the product identity used is `Work.BW.sum_mul_prod_erase`.
-/

namespace Work.BW

open Complex

/-- The modified height `h'(α, ℓ) = max(h(α)/d, ‖ℓ‖/d, 1/d)` is nonnegative: it dominates the
last term `1/d ≥ 0`. -/
lemma hmod_nonneg_of_field {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    0 ≤ hmod β ℓ := by
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) := by
    rw [one_div_nonneg]
    exact hd
  unfold hmod
  exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **The `F`-bound from Waldschmidt's relation bound.**  If every coordinate `t k` of an
integer vector `t : Fin m → ℤ` satisfies
`|t k| ≤ (9 (m-1) d³)^{m-1} ∏_{j ≠ k} h'(α_j, ℓ_j)`, then the weighted `ℓ¹`-norm with weights
`d · h'(αᵢ, ℓᵢ)` is at most `(9 m d³)^m ∏ᵢ h'(αᵢ, ℓᵢ)`, where `d = [K : ℚ]`. -/
theorem F_bound_of_waldschmidt {K : Type*} [Field K] [NumberField K] {m : ℕ} (α : Fin m → K)
    (ℓ : Fin m → ℂ) (t : Fin m → ℤ)
    (ht : ∀ k : Fin m, |((t k : ℤ) : ℝ)| ≤
      (9 * ((m : ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (m - 1) *
        ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j)) :
    wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) t ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i) := by
  classical
  -- `d = [K : ℚ] ≥ 1`: `K` is a nontrivial field, so it is not the zero-dimensional `ℚ`-space.
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have hmod0 : ∀ i, 0 ≤ hmod (α i) (ℓ i) := fun i => hmod_nonneg_of_field (α i) (ℓ i)
  rw [wn]
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  set C : ℝ := (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) with hCdef
  set Pr : ℝ := ∏ i, hmod (α i) (ℓ i) with hPrdef
  have hd0 : (0 : ℝ) ≤ d := by rw [hddef]; exact Nat.cast_nonneg _
  have hd1' : (1 : ℝ) ≤ d := by rw [hddef]; exact hd1
  have hP0 : 0 ≤ Pr := by
    rw [hPrdef]
    exact Finset.prod_nonneg fun i _ => hmod0 i
  -- the one-omitted products sum to `m · ∏ h`
  have hsum : ∑ i, hmod (α i) (ℓ i) * ∏ j ∈ Finset.univ.erase i, hmod (α j) (ℓ j)
      = (m : ℝ) * Pr := by
    rw [sum_mul_prod_erase, ← hPrdef]
  calc ∑ i, |((t i : ℤ) : ℝ)| * (d * hmod (α i) (ℓ i))
      ≤ ∑ i, (C * ∏ j ∈ Finset.univ.erase i, hmod (α j) (ℓ j)) *
          (d * hmod (α i) (ℓ i)) := by
        -- multiply the coordinatewise Waldschmidt bound by the nonnegative weight `d · h'`
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (ht i) (mul_nonneg hd0 (hmod0 i))
    _ = (C * d) * ((m : ℝ) * Pr) := by
        -- every summand equals `(C * d) * ∏ h`
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = (m : ℝ) * ((C * d) * Pr) := by ring
    _ ≤ (9 * (m : ℝ) * d ^ 3) ^ m * Pr := by
        have harith : (m : ℝ) * d * C ≤ (9 * (m : ℝ) * d ^ 3) ^ m := by
          rw [hCdef]
          exact F_bound_arith m hd1'
        calc (m : ℝ) * ((C * d) * Pr) = ((m : ℝ) * d * C) * Pr := by ring
          _ ≤ (9 * (m : ℝ) * d ^ 3) ^ m * Pr := mul_le_mul_of_nonneg_right harith hP0

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_of_waldschmidt_sharp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The sharp `F`-bound from Waldschmidt's relation bound

## Status: the requested statement is FALSE as written (mis-parenthesised)

The requested lemma

```
wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) t ≤
  (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i) /
    (9 * (Module.finrank ℚ K : ℝ) ^ 2)
```

is parsed by Lean's big-operator notation with the trailing `/ (9 d²)` **inside** the `∏`-binder,
because a `∏ i, …` body extends as far to the right as possible.  That is, the right-hand side is

`(9 m d³)^m · ∏ i, (h'(αᵢ, ℓᵢ) / (9 d²)) = (9 m d³)^m · (∏ i, h'(αᵢ, ℓᵢ)) / (9 d²)^m`,

which is far *smaller* than the intended sharp bound

`(9 m d³)^m · (∏ i, h'(αᵢ, ℓᵢ)) / (9 d²)`.

The intended statement (division **outside** the product) is true, and is proved below as
`F_bound_of_waldschmidt_sharp_explicit`; the requested statement is refuted by a concrete
counterexample.

### Counterexample to the statement as parsed

Take `K = ℚ` (so `d = 1`), `m = 2`, `α = ![1, 1]`, `ℓ = ![0, 0]`, `t = ![9, 9]`.

* `h'(1, 0) = max(logHeight₁ 1, ‖0‖, 1) = 1`, so `∏_{j ≠ k} h'(α_j, ℓ_j) = 1` and the
  hypothesis `ht` reads `|t k| ≤ (9 · 1 · 1³)¹ · 1 = 9`, which holds with equality.
* The left-hand side is `wn ![9,9] = 9·1 + 9·1 = 18`.
* The right-hand side is `18² · (1/9)² = 324/81 = 4`.

So the conclusion would be `18 ≤ 4`, which is false.
-/

namespace Work.BW

open Complex

/-- Arithmetic core of the *intended* sharp `F`-bound: for `d > 0` and any `m : ℕ`,
`m · d · (9(m-1)d³)^{m-1} ≤ (9 m d³)^m / (9 d²)`. -/
lemma F_bound_arith_sharp (m : ℕ) {d : ℝ} (hd : 0 < d) :
    (m : ℝ) * d * (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) ≤
      (9 * (m : ℝ) * d ^ 3) ^ m / (9 * d ^ 2) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, Nat.zero_sub, pow_zero, mul_one, zero_mul]
    positivity
  · have hd2 : (0 : ℝ) < 9 * d ^ 2 := by positivity
    rw [le_div_iff₀ hd2]
    have hd3 : (0 : ℝ) ≤ d ^ 3 := by positivity
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbase0 : (0 : ℝ) ≤ 9 * ((m : ℝ) - 1) * d ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hd3
    have hbase_le : 9 * ((m : ℝ) - 1) * d ^ 3 ≤ 9 * (m : ℝ) * d ^ 3 := by
      have h1 : 9 * ((m : ℝ) - 1) ≤ 9 * (m : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h1 hd3
    have hpow : (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) ≤
        (9 * (m : ℝ) * d ^ 3) ^ (m - 1) :=
      pow_le_pow_left₀ hbase0 hbase_le (m - 1)
    have hstep : (m : ℝ) * d * (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) * (9 * d ^ 2) ≤
        (m : ℝ) * d * (9 * (m : ℝ) * d ^ 3) ^ (m - 1) * (9 * d ^ 2) := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) * d * (9 * d ^ 2) := by positivity
      nlinarith [hpow]
    calc (m : ℝ) * d * (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) * (9 * d ^ 2)
        ≤ (m : ℝ) * d * (9 * (m : ℝ) * d ^ 3) ^ (m - 1) * (9 * d ^ 2) := hstep
      _ = (9 * (m : ℝ) * d ^ 3) * (9 * (m : ℝ) * d ^ 3) ^ (m - 1) := by ring
      _ = (9 * (m : ℝ) * d ^ 3) ^ m := by
          rw [← pow_succ']
          congr 1
          omega

/-- The modified height `h'(α, ℓ)` is nonnegative, since it dominates `1 / [K : ℚ] ≥ 0`. -/
private lemma bwLocal947_hmod_nonneg_sharp {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    0 ≤ hmod β ℓ := by
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) := by
    rw [one_div_nonneg]
    exact hd
  unfold hmod
  exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **The (intended) sharp `F`-bound from Waldschmidt's relation bound.**  Note the explicit
parentheses around the product: the division by `9 d²` is *outside* the product.  If every
coordinate `t k` satisfies `|t k| ≤ (9 (m-1) d³)^{m-1} ∏_{j ≠ k} h'(α_j, ℓ_j)`, then the
weighted `ℓ¹`-norm with weights `d · h'(αᵢ, ℓᵢ)` is at most
`(9 m d³)^m · (∏ᵢ h'(αᵢ, ℓᵢ)) / (9 d²)`, where `d = [K : ℚ]`. -/
theorem F_bound_of_waldschmidt_sharp_explicit {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin m → K) (ℓ : Fin m → ℂ) (t : Fin m → ℤ)
    (ht : ∀ k : Fin m, |((t k : ℤ) : ℝ)| ≤
      (9 * ((m : ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (m - 1) *
        ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j)) :
    wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) t ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m *
        (∏ i, hmod (α i) (ℓ i)) / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
  classical
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  have hmod0 : ∀ i, 0 ≤ hmod (α i) (ℓ i) := fun i => bwLocal947_hmod_nonneg_sharp (α i) (ℓ i)
  rw [wn]
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  set C : ℝ := (9 * ((m : ℝ) - 1) * d ^ 3) ^ (m - 1) with hCdef
  have hP0 : 0 ≤ ∏ i, hmod (α i) (ℓ i) := Finset.prod_nonneg fun i _ => hmod0 i
  have hd0 : (0 : ℝ) ≤ d := hdpos.le
  -- the one-omitted products sum to `m · ∏ h`
  have hsum : ∑ i, hmod (α i) (ℓ i) * ∏ j ∈ Finset.univ.erase i, hmod (α j) (ℓ j)
      = (m : ℝ) * ∏ i, hmod (α i) (ℓ i) :=
    sum_mul_prod_erase (fun i => hmod (α i) (ℓ i))
  have harith : (m : ℝ) * d * C ≤ (9 * (m : ℝ) * d ^ 3) ^ m / (9 * d ^ 2) := by
    rw [hCdef]
    exact F_bound_arith_sharp m hdpos
  calc ∑ i, |((t i : ℤ) : ℝ)| * (d * hmod (α i) (ℓ i))
      ≤ ∑ i, (C * ∏ j ∈ Finset.univ.erase i, hmod (α j) (ℓ j)) *
          (d * hmod (α i) (ℓ i)) := by
        -- multiply the coordinatewise Waldschmidt bound by the nonnegative weight `d · h'`
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (ht i) (mul_nonneg hd0 (hmod0 i))
    _ = (C * d) * ((m : ℝ) * ∏ i, hmod (α i) (ℓ i)) := by
        -- every summand equals `(C * d) * ∏ h`
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ((m : ℝ) * d * C) * (∏ i, hmod (α i) (ℓ i)) := by ring
    _ ≤ (((9 * (m : ℝ) * d ^ 3) ^ m / (9 * d ^ 2)) * (∏ i, hmod (α i) (ℓ i))) :=
        mul_le_mul_of_nonneg_right harith hP0
    _ = (9 * (m : ℝ) * d ^ 3) ^ m * (∏ i, hmod (α i) (ℓ i)) / (9 * d ^ 2) := by
        rw [div_mul_eq_mul_div]

/-- **Formal refutation of the requested statement.**  With `K = ℚ` (`d = 1`), `m = 2`,
`α = ![1,1]`, `ℓ = ![0,0]`, `t = ![9,9]`: the hypothesis `ht` holds with equality, the left-hand
side is `18`, and the right-hand side *as parsed* is `4`, so the conclusion would demand
`18 ≤ 4`. -/
example :
    (∀ k : Fin 2, |(((![9,9] : Fin 2 → ℤ) k : ℤ) : ℝ)|
        ≤ (9 * ((2 : ℝ) - 1) * (Module.finrank ℚ ℚ : ℝ) ^ 3) ^ (2 - 1) *
            ∏ j ∈ Finset.univ.erase k, hmod (![1,1] j : ℚ) (![0,0] j : ℂ)) ∧
      wn (fun i : Fin 2 => (Module.finrank ℚ ℚ : ℝ) * hmod (![1,1] i : ℚ) (![0,0] i : ℂ))
          ![9,9] = 18 ∧
      (9 * (2 : ℝ) * (Module.finrank ℚ ℚ : ℝ) ^ 3) ^ 2 *
          ∏ i : Fin 2, hmod (![1,1] i : ℚ) (![0,0] i : ℂ) /
            (9 * (Module.finrank ℚ ℚ : ℝ) ^ 2) = 4 := by
  have h : ∀ j : Fin 2, hmod (![1,1] j : ℚ) (![0,0] j : ℂ) = 1 := by
    intro j
    fin_cases j <;> norm_num [hmod, Height.logHeight₁_one, Module.finrank_self]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp only [h, Module.finrank_self] <;> norm_num
  · simp only [h, Module.finrank_self]
    norm_num [wn]
  · simp only [h, Module.finrank_self]
    norm_num

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_wn_supported -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Purely numerical core of `F_bound_wn_supported`.

Given a vector `t : Fin m → ℤ` carried on the Finset `J`, weights `hc ≥ 0` on `J`, and a
positive `d`, if every coordinate is bounded by
`(9 |J| d³)^{|J|} · (2π/d) · ∏_{i ∈ J.erase j} hc i`, then the weighted `ℓ¹`-norm
`wn (d · hc) t = ∑ i, |t i| · d · hc i` is bounded by `4π |J| (9 |J| d³)^{|J|} · ∏_{i ∈ J} hc i`.
The two constants are in fact equal: the factor `2π/d` together with the outer `d` and the
`2` in front of `wn` reproduces the `4π` on the right. -/
lemma F_bound_wn_supported_aux {m : ℕ} (J : Finset (Fin m)) (t : Fin m → ℤ)
    (hc : Fin m → ℝ) {d : ℝ} (hd : 0 < d) (hhc : ∀ j ∈ J, 0 ≤ hc j)
    (hsupp : ∀ i, i ∉ J → t i = 0)
    (ht : ∀ j ∈ J, |((t j : ℤ) : ℝ)| ≤
      (9 * (J.card : ℝ) * d ^ 3) ^ (J.card) * (2 * Real.pi / d) *
        ∏ i ∈ J.erase j, hc i) :
    2 * wn (fun i => d * hc i) t ≤
      4 * Real.pi * (J.card : ℝ) * (9 * (J.card : ℝ) * d ^ 3) ^ (J.card) *
        ∏ i ∈ J, hc i := by
  classical
  set A : ℝ := (9 * (J.card : ℝ) * d ^ 3) ^ (J.card) with hA
  -- The weighted norm only sees the support `J`.
  have hwn : wn (fun i => d * hc i) t = ∑ j ∈ J, |((t j : ℤ) : ℝ)| * (d * hc j) := by
    simp only [wn]
    exact (Finset.sum_subset (Finset.subset_univ J) (fun x _ hx => by simp [hsupp x hx])).symm
  -- Each coordinate contributes at most `A · 2π · ∏_{i ∈ J} hc i`.
  have hterm : ∀ j ∈ J,
      |((t j : ℤ) : ℝ)| * (d * hc j) ≤ A * (2 * Real.pi) * ∏ i ∈ J, hc i := by
    intro j hj
    have h1 := mul_le_mul_of_nonneg_right (ht j hj) (mul_nonneg hd.le (hhc j hj))
    have h2 : (A * (2 * Real.pi / d) * ∏ i ∈ J.erase j, hc i) * (d * hc j)
        = A * (2 * Real.pi) * ∏ i ∈ J, hc i := by
      rw [← Finset.prod_erase_mul J hc hj]
      field_simp
    exact h1.trans (le_of_eq h2)
  have hsum : ∑ j ∈ J, |((t j : ℤ) : ℝ)| * (d * hc j) ≤
      A * (2 * Real.pi) * (J.card : ℝ) * ∏ i ∈ J, hc i := by
    calc ∑ j ∈ J, |((t j : ℤ) : ℝ)| * (d * hc j)
        ≤ ∑ j ∈ J, A * (2 * Real.pi) * ∏ i ∈ J, hc i := Finset.sum_le_sum hterm
      _ = A * (2 * Real.pi) * (J.card : ℝ) * ∏ i ∈ J, hc i := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  calc 2 * wn (fun i => d * hc i) t
      = 2 * ∑ j ∈ J, |((t j : ℤ) : ℝ)| * (d * hc j) := by rw [hwn]
    _ ≤ 2 * (A * (2 * Real.pi) * (J.card : ℝ) * ∏ i ∈ J, hc i) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 4 * Real.pi * (J.card : ℝ) * A * ∏ i ∈ J, hc i := by ring

lemma F_bound_wn_supported {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin m → K) (ℓ : Fin m → ℂ) (J : Finset (Fin m))
    (t : Fin m → ℤ) (hsupp : ∀ i, i ∉ J → t i = 0)
    (ht : ∀ j ∈ J, |((t j : ℤ) : ℝ)| ≤
      (9 * ((J.card : ℝ)) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (J.card) *
        (2 * Real.pi / (Module.finrank ℚ K : ℝ)) *
          ∏ i ∈ J.erase j, hmod (α i) (ℓ i)) :
    2 * wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) t ≤
      4 * Real.pi * ((J.card : ℝ)) * (9 * (J.card : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (J.card) *
        ∏ i ∈ J, hmod (α i) (ℓ i) := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine F_bound_wn_supported_aux J t (fun i => hmod (α i) (ℓ i)) hd ?_ hsupp ht
  intro j _
  -- `h(α j) ≥ 1/d > 0`, since the number field degree is positive.
  exact le_of_lt (lt_of_lt_of_le (div_pos one_pos hd)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_Q_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Lower bound for the product of modified heights over the complement of `J`: since every
factor `hmod (α i) (ℓ i)` is at least `1 / [K : ℚ]`, the product over the `m - J.card` indices
outside `J` dominates `(1 / [K : ℚ]) ^ (m - J.card)`. -/
lemma F_bound_Q_lower {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin m → K) (ℓ : Fin m → ℂ) (J : Finset (Fin m)) :
    (1 / (Module.finrank ℚ K : ℝ)) ^ (m - J.card) ≤
      ∏ i ∈ Finset.univ \ J, hmod (α i) (ℓ i) := by
  have hle : ∀ i, (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod (α i) (ℓ i) :=
    fun i => le_trans (le_max_right _ _) (le_max_right _ _)
  have hnn : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) := by positivity
  calc (1 / (Module.finrank ℚ K : ℝ)) ^ (m - J.card)
      = (1 / (Module.finrank ℚ K : ℝ)) ^ ((Finset.univ \ J).card) := by
        congr 1
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
          Finset.inter_eq_left.2 (Finset.subset_univ J)]
    _ = ∏ _i ∈ Finset.univ \ J, (1 / (Module.finrank ℚ K : ℝ)) := by
        rw [Finset.prod_const]
    _ ≤ ∏ i ∈ Finset.univ \ J, hmod (α i) (ℓ i) :=
        Finset.prod_le_prod (fun i _ => hnn) (fun i _ => hle i)

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_arith_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric core: `4 π n (9n)^n ≤ 7 · 9^n · (n+1)^{n+1}` for `n ≥ 1`.
This combines the numerical bound `π < 3.15` with the elementary Bernoulli
inequality `(1 + 1/n)^{n+1} ≥ 2`, i.e. `2 n^{n+1} ≤ (n+1)^{n+1}`. -/
lemma pi_pow_numeric_core (n : ℕ) (hn : 1 ≤ n) :
    4 * Real.pi * (n : ℝ) * (9 * (n : ℝ)) ^ n ≤ 7 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1) := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  have hp14 : 4 * Real.pi < 14 := by linarith [Real.pi_lt_d2]
  have h2x : 2 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
    have hinv : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hxpos
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (n : ℝ)) (n + 1)
    have h1x : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hxpos]
      push_cast
      linarith
    have hge2alt : (2 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by linarith
    have hge2 : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := le_trans hge2alt hbern
    have hxp : (0 : ℝ) ≤ (n : ℝ) ^ (n + 1) := (pow_pos hxpos (n + 1)).le
    calc 2 * (n : ℝ) ^ (n + 1) ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) * (n : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hge2 hxp
      _ = ((n : ℝ) + 1) ^ (n + 1) := by
            rw [← mul_pow]
            congr 1
            field_simp
  have hcore : 4 * Real.pi * (n : ℝ) ^ (n + 1) ≤ 7 * ((n : ℝ) + 1) ^ (n + 1) := by
    have hX : (0 : ℝ) ≤ (n : ℝ) ^ (n + 1) := (pow_pos hxpos (n + 1)).le
    have h1 : 4 * Real.pi * (n : ℝ) ^ (n + 1) ≤ 14 * (n : ℝ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hp14.le hX
    linarith [h2x]
  have h9 : (0 : ℝ) ≤ 9 ^ n := by positivity
  have key : 4 * Real.pi * (n : ℝ) * (9 * (n : ℝ)) ^ n
      = 9 ^ n * (4 * Real.pi * (n : ℝ) ^ (n + 1)) := by
    rw [mul_pow]
    rw [show (4 : ℝ) * Real.pi * (n : ℝ) * (9 ^ n * (n : ℝ) ^ n)
          = 9 ^ n * (4 * Real.pi * ((n : ℝ) * (n : ℝ) ^ n)) by ring]
    rw [← pow_succ' (n : ℝ) n]
  calc 4 * Real.pi * (n : ℝ) * (9 * (n : ℝ)) ^ n
      = 9 ^ n * (4 * Real.pi * (n : ℝ) ^ (n + 1)) := key
    _ ≤ 9 ^ n * (7 * ((n : ℝ) + 1) ^ (n + 1)) := mul_le_mul_of_nonneg_left hcore h9
    _ = 7 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1) := by ring

lemma F_bound_arith_core {m n : ℕ} {d Q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hnm : n ≤ m - 1)
    (hQ : (1 / d) ^ (m - n) ≤ Q) :
    4 * Real.pi * (n : ℝ) * (9 * (n : ℝ) * d ^ 3) ^ n ≤
      (9 * (m : ℝ) * d ^ 3) ^ m * Q * (1 - 2 / (9 * d ^ 2)) := by
  -- basic facts
  have hnm1 : n + 1 ≤ m := by omega
  have hk_eq : n + (m - n) = m := by omega
  have hm1nat : 1 ≤ m := by omega
  have dpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hd2 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
  have hdk : (1 : ℝ) ≤ (d ^ 2) ^ (m - n) := one_le_pow₀ hd2
  have hfrac : (2 : ℝ) / (9 * d ^ 2) ≤ 2 / 9 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 9 * d ^ 2)]
    nlinarith [hd2]
  have hZ : (7 : ℝ) / 9 ≤ 1 - 2 / (9 * d ^ 2) := by linarith
  have hZ0 : (0 : ℝ) ≤ 1 - 2 / (9 * d ^ 2) := by linarith
  -- monotonicity of `x ↦ (9x)^x` in base and exponent
  have hcast : ((n : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hnm1
  have hbase : (9 : ℝ) * ((n : ℝ) + 1) ≤ 9 * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcast (by norm_num : (0 : ℝ) ≤ 9)
    simpa using this
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1nat
  have hb2 : (1 : ℝ) ≤ 9 * (m : ℝ) := by linarith
  have hA : 9 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1) ≤ (9 * (m : ℝ)) ^ m := by
    have h1 : (9 * ((n : ℝ) + 1)) ^ (n + 1) ≤ (9 * (m : ℝ)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hbase (n + 1)
    have h2 : (9 * (m : ℝ)) ^ (n + 1) ≤ (9 * (m : ℝ)) ^ m :=
      pow_le_pow_right₀ hb2 hnm1
    have h3 : (9 * ((n : ℝ) + 1)) ^ (n + 1) = 9 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1) := by
      rw [mul_pow, pow_succ' 9 n]
    rw [h3] at h1
    exact le_trans h1 h2
  -- the numeric core
  have hnum := pi_pow_numeric_core n hn
  have hbig : 7 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1) ≤
      (9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) := by
    calc 7 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1)
        = (9 * 9 ^ n * ((n : ℝ) + 1) ^ (n + 1)) * 1 * ((7 : ℝ) / 9) := by ring
      _ ≤ (9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) := by
          apply mul_le_mul
          · exact mul_le_mul hA hdk (by norm_num) (by positivity)
          · exact hZ
          · norm_num
          · positivity
  have hred : 4 * Real.pi * (n : ℝ) * (9 * (n : ℝ)) ^ n ≤
      (9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) :=
    le_trans hnum hbig
  -- algebraic identity: absorb `(1/d)^(m-n)` and `(d^3)^n` into `(d^3)^m`
  have hmain : (9 * (m : ℝ) * d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2))
      = ((9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2))) * (d ^ 3) ^ n := by
    have h1 : (9 * (m : ℝ) * d ^ 3) ^ m = (9 * (m : ℝ)) ^ m * (d ^ 3) ^ m := by rw [mul_pow]
    have h2 : (d ^ 3) ^ m = (d ^ 3) ^ n * (d ^ 3) ^ (m - n) := by
      nth_rewrite 1 [← hk_eq]
      rw [pow_add]
    have h3 : (d ^ 3) ^ (m - n) * (1 / d) ^ (m - n) = (d ^ 2) ^ (m - n) := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc (9 * (m : ℝ) * d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2))
        = (9 * (m : ℝ)) ^ m * (d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) := by
          rw [h1]
      _ = (9 * (m : ℝ)) ^ m * ((d ^ 3) ^ n * (d ^ 3) ^ (m - n)) * (1 / d) ^ (m - n)
            * (1 - 2 / (9 * d ^ 2)) := by rw [h2]
      _ = (9 * (m : ℝ)) ^ m * (d ^ 3) ^ n * ((d ^ 3) ^ (m - n) * (1 / d) ^ (m - n))
            * (1 - 2 / (9 * d ^ 2)) := by ring
      _ = (9 * (m : ℝ)) ^ m * (d ^ 3) ^ n * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) := by
          rw [h3]
      _ = ((9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2))) * (d ^ 3) ^ n := by
          ring
  have h9md3 : (0 : ℝ) ≤ (9 * (m : ℝ) * d ^ 3) ^ m :=
    pow_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt dpos) 3)) m
  have hlhs : (9 * (n : ℝ) * d ^ 3) ^ n = (9 * (n : ℝ)) ^ n * (d ^ 3) ^ n := by rw [mul_pow]
  have hd3n : (0 : ℝ) ≤ (d ^ 3) ^ n := pow_nonneg (pow_nonneg (le_of_lt dpos) 3) n
  have hmul := mul_le_mul_of_nonneg_right hred hd3n
  -- core inequality with `Q` replaced by `(1/d)^(m-n)`
  have key : 4 * Real.pi * (n : ℝ) * (9 * (n : ℝ) * d ^ 3) ^ n ≤
      (9 * (m : ℝ) * d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) := by
    rw [hlhs, hmain]
    calc 4 * Real.pi * (n : ℝ) * ((9 * (n : ℝ)) ^ n * (d ^ 3) ^ n)
        = (4 * Real.pi * (n : ℝ) * (9 * (n : ℝ)) ^ n) * (d ^ 3) ^ n := by ring
      _ ≤ ((9 * (m : ℝ)) ^ m * (d ^ 2) ^ (m - n) * (1 - 2 / (9 * d ^ 2))) * (d ^ 3) ^ n :=
          hmul
  -- upgrade `(1/d)^(m-n)` to `Q`
  have hQstep : (9 * (m : ℝ) * d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2))
      ≤ (9 * (m : ℝ) * d ^ 3) ^ m * Q * (1 - 2 / (9 * d ^ 2)) := by
    have h1 : (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2)) ≤ Q * (1 - 2 / (9 * d ^ 2)) :=
      mul_le_mul_of_nonneg_right hQ hZ0
    have h2 : (9 * (m : ℝ) * d ^ 3) ^ m * ((1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2)))
        ≤ (9 * (m : ℝ) * d ^ 3) ^ m * (Q * (1 - 2 / (9 * d ^ 2))) :=
      mul_le_mul_of_nonneg_left h1 h9md3
    calc (9 * (m : ℝ) * d ^ 3) ^ m * (1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2))
        = (9 * (m : ℝ) * d ^ 3) ^ m * ((1 / d) ^ (m - n) * (1 - 2 / (9 * d ^ 2))) := by ring
      _ ≤ (9 * (m : ℝ) * d ^ 3) ^ m * (Q * (1 - 2 / (9 * d ^ 2))) := h2
      _ = (9 * (m : ℝ) * d ^ 3) ^ m * Q * (1 - 2 / (9 * d ^ 2)) := by ring
  exact le_trans key hQstep

end Work.BW

end

/- SOURCE: Submission.Work.BW.F_bound_of_waldschmidt_sub_fixed -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Each modified height is at least `1 / [K : ℚ]`, hence positive. -/
private lemma bwLocal951_hmod_pos_fixed {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    0 < hmod β ℓ := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have h1 : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by positivity
  refine lt_of_lt_of_le h1 ?_
  rw [hmod]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem F_bound_of_waldschmidt_sub_fixed {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin m → K) (ℓ : Fin m → ℂ) (J : Finset (Fin m)) (hJ : J.Nonempty)
    (hJm : J.card ≤ m - 1)
    (t : Fin m → ℤ) (hsupp : ∀ i, i ∉ J → t i = 0)
    (ht : ∀ j ∈ J, |((t j : ℤ) : ℝ)| ≤
      (9 * ((J.card : ℝ)) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (J.card) *
        (2 * Real.pi / (Module.finrank ℚ K : ℝ)) *
          ∏ i ∈ J.erase j, hmod (α i) (ℓ i))
    (r : Fin m → ℤ)
    (hr : wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m *
        (∏ i, hmod (α i) (ℓ i)) / (9 * (Module.finrank ℚ K : ℝ) ^ 2)) :
    2 * wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) t +
      2 * wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i) := by
  classical
  let d : ℝ := (Module.finrank ℚ K : ℝ)
  let P : ℝ := ∏ i ∈ J, hmod (α i) (ℓ i)
  let Q : ℝ := ∏ i ∈ Finset.univ \ J, hmod (α i) (ℓ i)
  let R : ℝ := ∏ i, hmod (α i) (ℓ i)
  let A : ℝ := (9 * (m : ℝ) * d ^ 3) ^ m
  let c : ℝ := 9 * d ^ 2
  have hd1 : 1 ≤ d := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h2 : (1 : ℕ) ≤ Module.finrank ℚ K := by omega
    have h3 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast h2
    exact h3
  have hcpos : 0 < c := by
    have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd1
    show 0 < 9 * d ^ 2
    positivity
  have hn : 1 ≤ J.card := by
    have h := Finset.card_pos.mpr hJ
    omega
  have hQ' : (1 / d) ^ (m - J.card) ≤ Q := by
    show (1 / (Module.finrank ℚ K : ℝ)) ^ (m - J.card) ≤
      ∏ i ∈ Finset.univ \ J, hmod (α i) (ℓ i)
    exact F_bound_Q_lower α ℓ J
  have hpq : Q * P = R := by
    show (∏ i ∈ Finset.univ \ J, hmod (α i) (ℓ i)) * (∏ i ∈ J, hmod (α i) (ℓ i)) =
      ∏ i, hmod (α i) (ℓ i)
    exact Finset.prod_sdiff (Finset.subset_univ J)
  have hPnn : 0 ≤ P := by
    show 0 ≤ ∏ i ∈ J, hmod (α i) (ℓ i)
    exact Finset.prod_nonneg (fun i _ => (bwLocal951_hmod_pos_fixed (α i) (ℓ i)).le)
  have hcore : 4 * Real.pi * (J.card : ℝ) * (9 * (J.card : ℝ) * d ^ 3) ^ (J.card) ≤
      A * Q * (1 - 2 / c) :=
    F_bound_arith_core (m := m) (n := J.card) (d := d) (Q := Q) hd1 hn hJm hQ'
  have hwns : 2 * wn (fun i => d * hmod (α i) (ℓ i)) t ≤
      4 * Real.pi * (J.card : ℝ) * (9 * (J.card : ℝ) * d ^ 3) ^ (J.card) * P :=
    F_bound_wn_supported α ℓ J t hsupp ht
  have hrr : wn (fun i => d * hmod (α i) (ℓ i)) r ≤ A * R / c := by
    show wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m *
        (∏ i, hmod (α i) (ℓ i)) / (9 * (Module.finrank ℚ K : ℝ) ^ 2)
    exact hr
  have h1 : 2 * wn (fun i => d * hmod (α i) (ℓ i)) t ≤ A * R * (1 - 2 / c) := by
    have hmul := mul_le_mul_of_nonneg_right hcore hPnn
    have heq : A * Q * (1 - 2 / c) * P = A * R * (1 - 2 / c) := by
      calc A * Q * (1 - 2 / c) * P = A * (Q * P) * (1 - 2 / c) := by ring
        _ = A * R * (1 - 2 / c) := by rw [hpq]
    linarith [hwns, hmul, heq]
  have h2 : 2 * wn (fun i => d * hmod (α i) (ℓ i)) r ≤ 2 * (A * R / c) :=
    mul_le_mul_of_nonneg_left hrr (by norm_num)
  have hkey : A * R * (1 - 2 / c) + 2 * (A * R / c) = A * R := by
    have hc : c ≠ 0 := hcpos.ne'
    field_simp
    ring
  calc 2 * wn (fun i => d * hmod (α i) (ℓ i)) t + 2 * wn (fun i => d * hmod (α i) (ℓ i)) r
      ≤ A * R * (1 - 2 / c) + 2 * (A * R / c) := add_le_add h1 h2
    _ = A * R := hkey

end Work.BW

end

/- SOURCE: Submission.Work.BW.relation_lattice_generating_pair -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

set_option maxHeartbeats 800000

/-- Two distinct elements of a basis are `R`-linearly independent as a pair. -/
private lemma bwLocal952_basis_pair_independent {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) {i j : ι} (hij : i ≠ j) {a c : R}
    (hac : a • b i + c • b j = 0) : a = 0 ∧ c = 0 := by
  have h := congrArg b.repr hac
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self] at h
  constructor
  · have h' := congrArg (fun f : ι →₀ R => f i) h
    simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, smul_eq_mul] using h'
  · have h' := congrArg (fun f : ι →₀ R => f j) h
    simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hij), smul_eq_mul] using h'

/-- A `ℤ`-submodule of `ℤ^m` of rank at most two is generated by at most two elements, and the
generators may be chosen so that the second is either `0` or independent from the first. -/
private theorem bwLocal952_exists_pair_generators_of_finrank_le_two {m : ℕ}
    (N : Submodule ℤ (Fin m → ℤ)) (hN : Module.finrank ℤ N ≤ 2) :
    ∃ e : Fin 2 → (Fin m → ℤ),
      (∀ y : Fin m → ℤ, y ∈ N ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1) ∧
      (e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0)) := by
  classical
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) N
  have hn : n ≤ 2 := by
    have h1 : Module.finrank ℤ N = n := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    omega
  have hspan : Submodule.span ℤ (Set.range (fun j : Fin n => (b j : Fin m → ℤ))) = N := by
    have h1 : Set.range (fun j : Fin n => (b j : Fin m → ℤ)) = N.subtype '' (Set.range b) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨b j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨j, rfl⟩, hyx⟩; exact ⟨j, hyx⟩
    rw [h1, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top]
  set e : Fin 2 → (Fin m → ℤ) :=
    fun j => if h : (j : ℕ) < n then (b ⟨(j : ℕ), h⟩ : Fin m → ℤ) else 0 with he
  have he_eq : ∀ (j : Fin 2) (h : (j : ℕ) < n), e j = (b ⟨(j : ℕ), h⟩ : Fin m → ℤ) := by
    intro j h
    change (if h' : (j : ℕ) < n then (b ⟨(j : ℕ), h'⟩ : Fin m → ℤ) else 0)
      = (b ⟨(j : ℕ), h⟩ : Fin m → ℤ)
    rw [dif_pos h]
  have he_eq2 : ∀ (j : Fin 2) (h : 2 ≤ n), e j = (b (Fin.castLE h j) : Fin m → ℤ) := by
    intro j h
    have hj : (j : ℕ) < n := by omega
    rw [he_eq j hj]
    exact congrArg (fun k : Fin n => (b k : Fin m → ℤ)) (Fin.ext (by simp [Fin.val_castLE]))
  have he_mem : ∀ j : Fin 2, e j ∈ N := by
    intro j
    by_cases h : (j : ℕ) < n
    · rw [he_eq j h]; exact (b ⟨(j : ℕ), h⟩).2
    · have h0 : e j = 0 := by rw [he]; dsimp only; rw [dif_neg h]
      rw [h0]; exact N.zero_mem
  have he_span : ∀ j : Fin 2, e j ∈ Submodule.span ℤ ({e 0, e 1} : Set (Fin m → ℤ)) := by
    intro j
    fin_cases j
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hsub : Set.range (fun j : Fin n => (b j : Fin m → ℤ)) ⊆
      Submodule.span ℤ ({e 0, e 1} : Set (Fin m → ℤ)) := by
    rintro x ⟨j, rfl⟩
    dsimp only
    have hbj : (b j : Fin m → ℤ) = e (Fin.castLE hn j) := by
      rw [he]; dsimp only
      rw [Fin.val_castLE, dif_pos j.isLt]
    rw [hbj]
    exact he_span _
  have hspan2 : Submodule.span ℤ ({e 0, e 1} : Set (Fin m → ℤ)) = N := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with hx | hx
      · rw [hx]; exact he_mem 0
      · rw [hx]; exact he_mem 1
    · rw [← hspan]
      exact Submodule.span_le.mpr hsub
  refine ⟨e, ?_, ?_⟩
  · intro y
    rw [← hspan2, Submodule.mem_span_pair]
    constructor <;> rintro ⟨a, c, h⟩ <;> exact ⟨a, c, h.symm⟩
  · intro _
    by_cases h2n : 1 < n
    · right
      have hn2 : 2 ≤ n := by omega
      have hLI : LinearIndependent ℤ (fun i : Fin 2 => b (Fin.castLE hn2 i)) :=
        b.linearIndependent.comp (Fin.castLE hn2) (Fin.castLE_injective hn2)
      intro a c hac
      have hN0 : a • b (Fin.castLE hn2 0) + c • b (Fin.castLE hn2 1) = 0 := by
        apply Subtype.val_injective
        change a • (b (Fin.castLE hn2 0) : Fin m → ℤ) + c • (b (Fin.castLE hn2 1) : Fin m → ℤ) = 0
        rw [← he_eq2 0 hn2, ← he_eq2 1 hn2, hac]
      have h01 : (Fin.castLE hn2 0 : Fin n) ≠ (Fin.castLE hn2 1) := by
        intro hc; have hv := congrArg Fin.val hc; simp at hv
      exact bwLocal952_basis_pair_independent b h01 hN0
    · left
      have h0 : e 1 = 0 := by
        rw [he]; dsimp only
        exact dif_neg (show ¬ ((1 : Fin 2) : ℕ) < n by simpa using h2n)
      exact h0

theorem relation_lattice_generating_pair {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j)) :
    ∃ e : Fin 2 → Fin m → ℤ,
      (∀ y : Fin m → ℤ, y ∈ GammaSub α hα ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1) ∧
      (e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0)) := by
  classical
  have hW : Module.finrank ℚ (Vrel ℓ) ≤ 2 := relation_lattice_Vrel_finrank_le_two ℓ hdep hmin
  have hfin : Module.finrank ℤ (GammaSub α hα) ≤ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) (GammaSub α hα)
    have hn : Module.finrank ℤ (GammaSub α hα) = n := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [hn] at hcon
    have hLI1 : LinearIndependent ℤ (fun i : Fin 3 => b (Fin.castLE hcon i)) :=
      b.linearIndependent.comp (Fin.castLE hcon) (Fin.castLE_injective hcon)
    have hLI2 : LinearIndependent ℤ
        (fun i : Fin 3 => (b (Fin.castLE hcon i) : Fin m → ℤ)) := by
      have hcomp : ((Submodule.subtype (GammaSub α hα)) ∘ (fun i : Fin 3 => b (Fin.castLE hcon i)))
          = (fun i : Fin 3 => (b (Fin.castLE hcon i) : Fin m → ℤ)) := by
        funext i; rfl
      rw [← hcomp]
      exact hLI1.map (f := Submodule.subtype (GammaSub α hα))
        (by rw [Submodule.ker_subtype]; exact disjoint_bot_right)
    have hLI3 : LinearIndependent ℚ
        (fun i : Fin 3 => fun r => ((b (Fin.castLE hcon i) : Fin m → ℤ) r : ℚ)) :=
      (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ)).mpr hLI2
    have hmem : ∀ i : Fin 3,
        (fun r => ((b (Fin.castLE hcon i) : Fin m → ℤ) r : ℚ)) ∈ Vrel ℓ := by
      intro i
      exact GammaSub_mem_Vrel φ α hα ℓ hℓ (b (Fin.castLE hcon i)).2
    let u : Fin 3 → (Vrel ℓ) :=
      fun i => ⟨fun r => ((b (Fin.castLE hcon i) : Fin m → ℤ) r : ℚ), hmem i⟩
    have hu : LinearIndependent ℚ u := by
      have hcomp : ((Submodule.subtype (Vrel ℓ)) ∘ u)
          = (fun i : Fin 3 => fun r => ((b (Fin.castLE hcon i) : Fin m → ℤ) r : ℚ)) := by
        funext i r; rfl
      refine LinearIndependent.of_comp (Submodule.subtype (Vrel ℓ)) ?_
      rw [hcomp]
      exact hLI3
    have := LinearIndependent.fintype_card_le_finrank hu
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨e, he, hind⟩ := bwLocal952_exists_pair_generators_of_finrank_le_two (GammaSub α hα) hfin
  exact ⟨e, he, hind⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.prim_pure_span_singleton -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A primitive vector `r` in a submodule `L ≤ ℤ^m` (meaning `r` is not a
non-trivial multiple of any element of `L`) spans a *saturated* cyclic
submodule: if `c • x ∈ ℤ·r` with `c ≠ 0` and `x ∈ L`, then already `x ∈ ℤ·r`.

The proof reduces `c • x = a • r` by the gcd `g = gcd a c` to the coprime
relation `c₁ • x = a₁ • r`; a Bézout combination then produces `y ∈ L` with
`x = a₁ • y` and `r = c₁ • y`, and primitivity forces `c₁ = ±1`. -/
theorem prim_pure_span_singleton {m : ℕ} {L : Submodule ℤ (Fin m → ℤ)} {r : Fin m → ℤ}
    (hr : r ∈ L)
    (hprim : ∀ (k : ℤ) (y : Fin m → ℤ), y ∈ L → 2 ≤ |k| → k • y ≠ r) :
    ∀ (c : ℤ) (x : Fin m → ℤ), x ∈ L → c ≠ 0 →
      c • x ∈ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) →
        x ∈ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) := by
  intro c x hxL hc hcx
  rw [Submodule.mem_span_singleton] at hcx ⊢
  obtain ⟨a, ha⟩ := hcx
  by_cases ha0 : a = 0
  · have h0 : c • x = 0 := by rw [← ha, ha0, zero_smul]
    have hx0 : x = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact absurd h hc
      · exact h
    exact ⟨0, by rw [zero_smul, hx0]⟩
  · have hgpos : 0 < a.gcd c := Int.gcd_pos_of_ne_zero_left c ha0
    set g : ℤ := (a.gcd c : ℤ) with hg
    have hgne : g ≠ 0 := by rw [hg]; exact_mod_cast hgpos.ne'
    set a1 : ℤ := a / g with ha1
    set c1 : ℤ := c / g with hc1
    have ha_eq : g * a1 = a := by
      rw [ha1]; exact Int.mul_ediv_cancel' (by rw [hg]; exact Int.gcd_dvd_left a c)
    have hc_eq : g * c1 = c := by
      rw [hc1]; exact Int.mul_ediv_cancel' (by rw [hg]; exact Int.gcd_dvd_right a c)
    have hcop : a1.gcd c1 = 1 := by
      rw [ha1, hc1, hg]; exact Int.gcd_div_gcd_div_gcd hgpos
    set A : ℤ := a1.gcdA c1 with hA
    set B : ℤ := a1.gcdB c1 with hB
    have hBez : a1 * A + c1 * B = 1 := by
      rw [hA, hB]
      have h := Int.gcd_eq_gcd_ab a1 c1
      rw [hcop, Nat.cast_one] at h
      linarith
    have hrel : c1 • x = a1 • r := by
      have h1 : g • (c1 • x) = g • (a1 • r) := by
        simp only [smul_smul]
        rw [hc_eq, ha_eq, ha]
      exact smul_right_injective (Fin m → ℤ) hgne h1
    set y : Fin m → ℤ := A • x + B • r with hy
    have hyL : y ∈ L := by
      rw [hy]; exact L.add_mem (L.smul_mem A hxL) (L.smul_mem B hr)
    have hxy1 : a1 • y = x := by
      rw [hy]
      have h2 : (a1 * B) • r = (c1 * B) • x := by
        conv_lhs => rw [mul_comm a1 B, ← smul_smul, ← hrel, smul_smul, mul_comm B c1]
      simp only [smul_add, smul_smul]
      rw [h2, ← add_smul, hBez, one_smul]
    have hry1 : c1 • y = r := by
      rw [hy]
      have h2 : (c1 * A) • x = (a1 * A) • r := by
        conv_lhs => rw [mul_comm c1 A, ← smul_smul, hrel, smul_smul, mul_comm A a1]
      simp only [smul_add, smul_smul]
      rw [h2, ← add_smul, hBez, one_smul]
    have hc1ne : c1 ≠ 0 := by
      intro h; apply hc; rw [← hc_eq, h, mul_zero]
    have hsmall : ¬ (2 ≤ |c1|) := by
      intro h2; exact hprim c1 y hyL h2 hry1
    have hle : |c1| ≤ 1 := by omega
    have hc1sq : c1 * c1 = 1 := by
      rcases Int.abs_le_one_iff.mp hle with h | h | h
      · exact absurd h hc1ne
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hyr : y = c1 • r := by
      have h : c1 • (c1 • y) = c1 • r := by rw [hry1]
      rwa [smul_smul, hc1sq, one_smul] at h
    exact ⟨a1 * c1, by rw [← hxy1, hyr, mul_smul]⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.aligned_from_basis_partner -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Rounding to the nearest integer: every real number is within `1/2` of an integer. -/
lemma exists_int_abs_sub_le_half (x : ℝ) : ∃ b : ℤ, |x - (b : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  have h1 : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < ((⌊x + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Nearest-integer approximation of the rational number `mm / d` by an integer `b`:
`|mm - b * d| ≤ |d| / 2`. -/
lemma near_mul_real (d mm : ℤ) (hd : d ≠ 0) :
    ∃ b : ℤ, |(mm : ℝ) - (b : ℝ) * (d : ℝ)| ≤ |(d : ℝ)| / 2 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨b, hb⟩ : ∃ b : ℤ, |((mm : ℝ) / (d : ℝ)) - (b : ℝ)| ≤ 1 / 2 := by
    refine ⟨⌊(mm : ℝ) / (d : ℝ) + 1 / 2⌋, ?_⟩
    have h1 : ((⌊(mm : ℝ) / (d : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ (mm : ℝ) / (d : ℝ) + 1 / 2 :=
      Int.floor_le _
    have h2 : (mm : ℝ) / (d : ℝ) + 1 / 2 < ((⌊(mm : ℝ) / (d : ℝ) + 1 / 2⌋ : ℤ) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨b, ?_⟩
  have hdecomp : (mm : ℝ) - (b : ℝ) * (d : ℝ) =
      (d : ℝ) * ((mm : ℝ) / (d : ℝ) - (b : ℝ)) := by
    field_simp
  rw [hdecomp, abs_mul]
  calc |(d : ℝ)| * |(mm : ℝ) / (d : ℝ) - (b : ℝ)| ≤ |(d : ℝ)| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |(d : ℝ)| / 2 := by ring

theorem aligned_from_basis_partner {m : ℕ} (L : Submodule ℤ (Fin m → ℤ))
    (A r u : Fin m → ℤ) (hA : A ∈ L) (hr : r ∈ L)
    (hgenA : ∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • A + b • r)
    (hindA : ∀ a b : ℤ, a • A + b • r = 0 → a = 0 ∧ b = 0)
    (θ : (Fin m → ℤ) → ℂ)
    (hθ : ∀ (a b : ℤ) (y z : Fin m → ℤ), θ (a • y + b • z) = (a : ℂ) * θ y + (b : ℂ) * θ z)
    (hrker : θ r = 0)
    (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (T : ℝ) (hT : 0 ≤ T)
    (huθ : θ u ≠ 0)
    (hdec : ∃ d mm : ℤ, d ≠ 0 ∧ u = d • A + mm • r)
    (hub : Work.BW.wn c u + Work.BW.wn c r ≤ T / 2) :
    ∃ e' : Fin 2 → Fin m → ℤ,
      (∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • e' 0 + b • e' 1) ∧
      (e' 0 ≠ 0 → (e' 1 = 0 ∨ ∀ a b : ℤ, a • e' 0 + b • e' 1 = 0 → a = 0 ∧ b = 0)) ∧
      (e' 1 = 0 → Work.BW.wn c (e' 0) ≤ T) ∧
      (e' 1 ≠ 0 → θ (e' 0) + θ (e' 1) = 0 ∧ Work.BW.wn c (e' 0) + Work.BW.wn c (e' 1) ≤ T) := by
  obtain ⟨d, mm, hd, hu⟩ := hdec
  obtain ⟨b₀, hb₀⟩ := near_mul_real d mm hd
  -- The aligned pair: `e' 0 = A + b₀ • r`, `e' 1 = -(A + (b₀ - 1) • r)`, so that
  -- `e' 0 + e' 1 = r` and `{e' 0, e' 1}` is a unimodular change of basis from `{A, r}`.
  let e' : Fin 2 → Fin m → ℤ :=
    fun i => if i = (0 : Fin 2) then A + b₀ • r else -(A + (b₀ - 1) • r)
  have he'0 : e' 0 = A + b₀ • r := by simp [e']
  have he'1 : e' 1 = -(A + (b₀ - 1) • r) := by simp [e']
  have hsum : e' 0 + e' 1 = r := by
    rw [he'0, he'1]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hth : θ (e' 0) + θ (e' 1) = 0 := by
    have h := hθ 1 1 (e' 0) (e' 1)
    simp only [one_smul] at h
    rw [hsum, hrker] at h
    simpa using h.symm
  have he'1_ne : e' 1 ≠ 0 := by
    intro h
    rw [he'1] at h
    have hz : A + (b₀ - 1) • r = 0 := neg_eq_zero.mp h
    have hcon := hindA 1 (b₀ - 1) (by simpa using hz)
    exact one_ne_zero hcon.1
  have hbnd : Work.BW.wn c (e' 0) + Work.BW.wn c (e' 1) ≤ T := by
    have hD : 0 < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    have hDn : |(d : ℝ)| ≠ 0 := ne_of_gt hD
    have hD1 : 1 ≤ |(d : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast h1
        _ = |(d : ℝ)| := Int.cast_abs
    have hUnn : 0 ≤ Work.BW.wn c u := wn_nonneg c hc u
    have hRnn : 0 ≤ Work.BW.wn c r := wn_nonneg c hc r
    have hmul : d • (A + b₀ • r) = u - (mm - b₀ * d) • r := by
      rw [hu]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hDm : |(d : ℝ)| * Work.BW.wn c (A + b₀ • r) ≤
        Work.BW.wn c u + |((mm - b₀ * d : ℤ) : ℝ)| * Work.BW.wn c r := by
      calc |(d : ℝ)| * Work.BW.wn c (A + b₀ • r) = wn c (d • (A + b₀ • r)) := by
            rw [wn_smul]
        _ = wn c (u - (mm - b₀ * d) • r) := by rw [hmul]
        _ ≤ wn c u + wn c ((mm - b₀ * d) • r) := wn_sub_le c hc u _
        _ = wn c u + |((mm - b₀ * d : ℤ) : ℝ)| * wn c r := by rw [wn_smul]
    have hX : |((mm - b₀ * d : ℤ) : ℝ)| ≤ |(d : ℝ)| / 2 := by simpa using hb₀
    have hstep : |(d : ℝ)| * wn c (A + b₀ • r) ≤
        wn c u + (|(d : ℝ)| / 2) * wn c r := by
      have h := mul_le_mul_of_nonneg_right hX hRnn
      linarith [hDm, h]
    have hg1 : wn c (A + (b₀ - 1) • r) ≤ wn c (A + b₀ • r) + wn c r := by
      have hsub : A + (b₀ - 1) • r = (A + b₀ • r) - r := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      calc wn c (A + (b₀ - 1) • r) = wn c ((A + b₀ • r) - r) := by rw [hsub]
        _ ≤ wn c (A + b₀ • r) + wn c r := wn_sub_le c hc _ _
    have he0 : wn c (e' 0) = wn c (A + b₀ • r) := by rw [he'0]
    have he1 : wn c (e' 1) = wn c (A + (b₀ - 1) • r) := by rw [he'1, wn_neg]
    have hg0 : wn c (A + b₀ • r) ≤ wn c u / |(d : ℝ)| + wn c r / 2 := by
      have hkey : wn c (A + b₀ • r) ≤
          (wn c u + (|(d : ℝ)| / 2) * wn c r) / |(d : ℝ)| := by
        rw [le_div_iff₀ hD]
        calc wn c (A + b₀ • r) * |(d : ℝ)| = |(d : ℝ)| * wn c (A + b₀ • r) := by ring
          _ ≤ wn c u + (|(d : ℝ)| / 2) * wn c r := hstep
      have hsplit : (wn c u + (|(d : ℝ)| / 2) * wn c r) / |(d : ℝ)| =
          wn c u / |(d : ℝ)| + wn c r / 2 := by
        field_simp
      rwa [hsplit] at hkey
    have hdiv : wn c u / |(d : ℝ)| ≤ wn c u := by
      rw [div_le_iff₀ hD]
      nlinarith [hD1, hUnn]
    have hT2 : 2 * wn c u + 2 * wn c r ≤ T := by linarith [hub]
    rw [he0, he1]
    linarith [hg1, hg0, hdiv, hT2]
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨a, b, h⟩ := (hgenA y).mp hy
      refine ⟨a * (1 - b₀) + b, b - a * b₀, ?_⟩
      rw [h, he'0, he'1]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨a, b, rfl⟩
      rw [hgenA]
      refine ⟨a - b, a * b₀ + b * (1 - b₀), ?_⟩
      rw [he'0, he'1]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · intro _
    right
    intro a b hab
    have h2 : (a - b) • A + (a * b₀ + b * (1 - b₀)) • r = 0 := by
      rw [← hab, he'0, he'1]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨h1, h2'⟩ := hindA (a - b) (a * b₀ + b * (1 - b₀)) h2
    have hab' : a = b := by linarith
    have ha0 : a = 0 := by
      rw [← hab'] at h2'
      ring_nf at h2'
      exact h2'
    exact ⟨ha0, by rw [← hab', ha0]⟩
  · intro h
    exact absurd h he'1_ne
  · intro _
    exact ⟨hth, hbnd⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.aligned_basis_of_short_element -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Producing an aligned basis of `L` from a short element

Given a `ℤ`-submodule `L ⊆ ℤ^m` generated by two elements, a primitive element `r ∈ L` lying in
`ker θ` and an element `u ∈ L` with `θ u ≠ 0` whose weighted `ℓ¹`-length together with that of `r`
is at most `T/2`, this file produces generators `e' 0, e' 1` of `L` which are *aligned*
(`θ (e' 0) + θ (e' 1) = 0`) and short (`F (e' 0) + F (e' 1) ≤ T`).

The lattice-theoretic content is assembled here from two independent pieces:
* `Work.BW.prim_pure_span_singleton` : `hprim` makes `ℤr` *pure* in `L`;
* `Work.BW.aligned_from_basis_partner` : the final construction given a basis partner.

The splitting `L = ℤA ⊕ ℤr` used to obtain the basis partner is proved locally
(`exists_split_step_pure`, the pure-in-`O` variant of `Work.BW.Minkowski2.exists_split_step`),
as is the rank computation `finrank ℤ L = 2`.
-/

namespace Work.BW

open Module

/-! ## A pure-submodule splitting lemma

`Work.BW.Minkowski2.exists_split_step` asks for purity of `N` inside the whole ambient `ℤ^m`,
which is too strong for an application where `N = ℤr` is only primitive inside `O = L`.  The
proof is identical: purity in `O` is all that is used. -/
theorem exists_split_step_pure {m : ℕ} (N O : Submodule ℤ (Fin m → ℤ)) (hNO : N ≤ O)
    (hpure : ∀ (c : ℤ) (x : Fin m → ℤ), x ∈ O → c ≠ 0 → c • x ∈ N → x ∈ N)
    (hrank : Module.finrank ℤ O = Module.finrank ℤ N + 1) :
    ∃ y : Fin m → ℤ, y ∈ O ∧
      (∀ (c : ℤ) (x : Fin m → ℤ), x ∈ N → c • y + x = 0 → c = 0) ∧
      (∀ z ∈ O, ∃ c : ℤ, z + c • y ∈ N) := by
  let Ñ : Submodule ℤ O := N.comap O.subtype
  have hfinrank_Ñ : Module.finrank ℤ Ñ = Module.finrank ℤ N :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (p := N) (q := O) hNO)
  have hq : Module.finrank ℤ (O ⧸ Ñ) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (R := ℤ) Ñ
    omega
  haveI htf : Module.IsTorsionFree ℤ (O ⧸ Ñ) :=
    Module.IsTorsionFree.of_smul_eq_zero fun c q hcq => by
      revert hcq
      refine Submodule.Quotient.induction_on Ñ q fun z => ?_
      intro hz
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hz
      by_cases hc : c = 0
      · exact Or.inl hc
      · refine Or.inr ?_
        rw [Submodule.Quotient.mk_eq_zero]
        have h2 : O.subtype (c • z) ∈ N := (Submodule.mem_comap (f := O.subtype) (p := N)).mp hz
        exact hpure c (z : Fin m → ℤ) z.2 hc (by simpa using h2)
  haveI hfree : Module.Free ℤ (O ⧸ Ñ) := Module.free_of_finite_type_torsion_free'
  let b : Module.Basis (Fin 1) ℤ (O ⧸ Ñ) := Module.finBasisOfFinrankEq ℤ (O ⧸ Ñ) hq
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective Ñ (b 0)
  refine ⟨(y₀ : Fin m → ℤ), y₀.2, ?_, ?_⟩
  · intro c x hxN hsum
    have hw0 : (c • y₀ + ⟨x, hNO hxN⟩ : O) = 0 := by
      apply Subtype.ext
      simpa using hsum
    have hcb : c • b 0 = 0 := by
      have h1 : (Submodule.Quotient.mk (p := Ñ) (c • y₀ + ⟨x, hNO hxN⟩) : O ⧸ Ñ) = 0 := by
        rw [hw0]; simp
      have hx0 : (Submodule.Quotient.mk (p := Ñ) (⟨x, hNO hxN⟩ : O) : O ⧸ Ñ) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]; exact hxN
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hy₀, hx0, add_zero] at h1
      exact h1
    have hb0 : b 0 ≠ 0 := b.ne_zero 0
    rcases smul_eq_zero.mp hcb with hc | hb
    · exact hc
    · exact absurd hb hb0
  · intro z hzO
    let z₀ : O := ⟨z, hzO⟩
    let c : ℤ := (b.repr (Submodule.Quotient.mk (p := Ñ) z₀)) 0
    refine ⟨-c, ?_⟩
    have hmk : (Submodule.Quotient.mk (p := Ñ) z₀ : O ⧸ Ñ) = c • b 0 := by
      have := b.sum_repr (Submodule.Quotient.mk (p := Ñ) z₀)
      rw [Fin.sum_univ_one] at this
      exact this.symm
    have hzero : (Submodule.Quotient.mk (p := Ñ) (z₀ - c • y₀) : O ⧸ Ñ) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hy₀, hmk, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    have h2 : O.subtype (z₀ - c • y₀) ∈ N :=
      (Submodule.mem_comap (f := O.subtype) (p := N)).mp hzero
    simpa [z₀, sub_eq_add_neg, neg_smul] using h2

/-! ## The rank of `L` and of `ℤr` -/

/-- Under the standing hypotheses, `L` is a free `ℤ`-module of rank `2` (it is generated by the
two vectors `e 0, e 1`, and `r, u ∈ L` with `θ r = 0 ≠ θ u` are `ℤ`-linearly independent). -/
lemma finrank_L_eq_two {m : ℕ} (L : Submodule ℤ (Fin m → ℤ)) (e : Fin 2 → Fin m → ℤ)
    (hgen : ∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1)
    (θ : (Fin m → ℤ) → ℂ)
    (hθ : ∀ (a b : ℤ) (y z : Fin m → ℤ), θ (a • y + b • z) = (a : ℂ) * θ y + (b : ℂ) * θ z)
    (r u : Fin m → ℤ) (hr : r ∈ L) (hrker : θ r = 0)
    (hprim : ∀ (k : ℤ) (y : Fin m → ℤ), y ∈ L → 2 ≤ |k| → k • y ≠ r)
    (hu : u ∈ L) (huθ : θ u ≠ 0) :
    Module.finrank ℤ L = 2 := by
  have hrne : r ≠ 0 := by
    intro h
    exact hprim 2 0 (L.zero_mem) (by norm_num) (by simp [h])
  have hind : LinearIndependent ℤ ![r, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • r + g 1 • u = 0 := by
      have := hg; rwa [Fin.sum_univ_two] at this
    have hkey : (g 1 : ℂ) * θ u = 0 := by
      have h1 := hθ (g 0) (g 1) r u
      rw [hsum] at h1
      have hzero : θ (0 : Fin m → ℤ) = 0 := by have := hθ 0 0 0 0; simpa using this
      rw [hzero, hrker, mul_zero, zero_add] at h1
      exact h1.symm
    have hg1 : g 1 = 0 := by
      have h : (g 1 : ℂ) = 0 := (mul_eq_zero.mp hkey).resolve_right huθ
      exact_mod_cast h
    intro i
    fin_cases i
    · have h : g 0 • r = 0 := by rw [hg1, zero_smul, add_zero] at hsum; exact hsum
      rcases smul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hrne
    · exact hg1
  have he_mem : ∀ i, e i ∈ L := by
    intro i
    rw [hgen]
    fin_cases i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  have hspan_top : Submodule.span ℤ
      (Set.range (fun i : Fin 2 => (⟨e i, he_mem i⟩ : ↥L))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨y, hy⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    rw [hgen] at hy
    obtain ⟨a, b, hab⟩ := hy
    refine ⟨![a, b], ?_⟩
    have hsum2 : (∑ i : Fin 2, (![a, b] : Fin 2 → ℤ) i • (⟨e i, he_mem i⟩ : ↥L))
        = a • (⟨e 0, he_mem 0⟩ : ↥L) + b • (⟨e 1, he_mem 1⟩ : ↥L) := by
      rw [Fin.sum_univ_two]; simp
    rw [hsum2]
    apply Subtype.ext
    simpa using hab.symm
  have hfin_le : Module.finrank ℤ ↥L ≤ 2 := by
    have h := finrank_le_of_span_eq_top (R := ℤ) (M := ↥L)
      (v := fun i : Fin 2 => (⟨e i, he_mem i⟩ : ↥L)) hspan_top
    simpa using h
  have hsp_le : Submodule.span ℤ (Set.range ![r, u]) ≤ L := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hr
    · exact hu
  have h2 : Module.finrank ℤ (Submodule.span ℤ (Set.range ![r, u])) = 2 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  haveI : Module.Finite ℤ ↥L := by
    haveI : IsNoetherian ℤ (Fin m → ℤ) := inferInstance
    exact IsNoetherian.finite ℤ ↥L
  have hmono := Submodule.finrank_mono hsp_le
  omega

/-- `ℤr` has `ℤ`-rank one when `r ≠ 0`. -/
lemma finrank_span_singleton_eq_one {m : ℕ} {r : Fin m → ℤ} (hrne : r ≠ 0) :
    Module.finrank ℤ (Submodule.span ℤ ({r} : Set (Fin m → ℤ))) = 1 := by
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => r) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with h | h
    · exact h
    · exact absurd h hrne
  have hrange : Set.range (fun _ : Fin 1 => r) = ({r} : Set (Fin m → ℤ)) := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-! ## The target theorem -/

theorem aligned_basis_of_short_element {m : ℕ} (L : Submodule ℤ (Fin m → ℤ))
    (e : Fin 2 → Fin m → ℤ)
    (hgen : ∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1)
    (hind : e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0))
    (θ : (Fin m → ℤ) → ℂ)
    (hθ : ∀ (a b : ℤ) (y z : Fin m → ℤ), θ (a • y + b • z) = (a : ℂ) * θ y + (b : ℂ) * θ z)
    (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (T : ℝ) (hT : 0 ≤ T)
    (r u : Fin m → ℤ) (hr : r ∈ L) (hrker : θ r = 0)
    (hprim : ∀ (k : ℤ) (y : Fin m → ℤ), y ∈ L → 2 ≤ |k| → k • y ≠ r)
    (hu : u ∈ L) (huθ : θ u ≠ 0)
    (hub : wn c u + wn c r ≤ T / 2) (hrb : wn c r ≤ T / 2) :
    ∃ e' : Fin 2 → Fin m → ℤ,
      (∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • e' 0 + b • e' 1) ∧
      (e' 0 ≠ 0 → (e' 1 = 0 ∨ ∀ a b : ℤ, a • e' 0 + b • e' 1 = 0 → a = 0 ∧ b = 0)) ∧
      (e' 1 = 0 → wn c (e' 0) ≤ T) ∧
      (e' 1 ≠ 0 → θ (e' 0) + θ (e' 1) = 0 ∧ wn c (e' 0) + wn c (e' 1) ≤ T) := by
  have hrne : r ≠ 0 := by
    intro h
    exact hprim 2 0 (L.zero_mem) (by norm_num) (by simp [h])
  -- `u` is not a multiple of `r`, since `θ r = 0 ≠ θ u`
  have hu_notMem : u ∉ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h1 : θ (a • r) = (a : ℂ) * θ r := by
      have := hθ a 0 r r
      simpa using this
    have h2 : θ (a • r) = 0 := by rw [h1, hrker, mul_zero]
    rw [ha] at h2
    exact huθ h2
  -- the lattice data
  have hfin : Module.finrank ℤ L = 2 := finrank_L_eq_two L e hgen θ hθ r u hr hrker hprim hu huθ
  have hfinr : Module.finrank ℤ (Submodule.span ℤ ({r} : Set (Fin m → ℤ))) = 1 :=
    finrank_span_singleton_eq_one hrne
  have hrank : Module.finrank ℤ L
      = Module.finrank ℤ (Submodule.span ℤ ({r} : Set (Fin m → ℤ))) + 1 := by
    rw [hfin, hfinr]
  have hspan_le : Submodule.span ℤ ({r} : Set (Fin m → ℤ)) ≤ L :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr)
  have hpure : ∀ (c' : ℤ) (x : Fin m → ℤ), x ∈ L → c' ≠ 0 →
      c' • x ∈ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) →
        x ∈ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) :=
    prim_pure_span_singleton hr hprim
  obtain ⟨A, hA, hind', hgen'⟩ := exists_split_step_pure _ _ hspan_le hpure hrank
  -- `{A, r}` generates `L`
  have hgenA : ∀ y : Fin m → ℤ, y ∈ L ↔ ∃ a b : ℤ, y = a • A + b • r := by
    intro y
    constructor
    · intro hy
      obtain ⟨c', hc'⟩ := hgen' y hy
      rw [Submodule.mem_span_singleton] at hc'
      obtain ⟨mm, hmm⟩ := hc'
      refine ⟨-c', mm, ?_⟩
      have h1 : y = mm • r - c' • A := by rw [eq_sub_iff_add_eq]; exact hmm.symm
      rw [h1]
      simp only [neg_smul]
      abel
    · rintro ⟨a, b, rfl⟩
      exact L.add_mem (L.smul_mem a hA) (L.smul_mem b hr)
  -- `{A, r}` is independent
  have hmemr : r ∈ Submodule.span ℤ ({r} : Set (Fin m → ℤ)) :=
    Submodule.subset_span (Set.mem_singleton r)
  have hindA : ∀ a b : ℤ, a • A + b • r = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have ha : a = 0 := hind' a (b • r) (Submodule.smul_mem _ b hmemr) hab
    refine ⟨ha, ?_⟩
    have hbr : b • r = 0 := by rw [ha, zero_smul, zero_add] at hab; exact hab
    rcases smul_eq_zero.mp hbr with h | h
    · exact h
    · exact absurd h hrne
  -- the decomposition of `u` in the basis `(A, r)`
  have hdec : ∃ d mm : ℤ, d ≠ 0 ∧ u = d • A + mm • r := by
    obtain ⟨c', hc'⟩ := hgen' u hu
    rw [Submodule.mem_span_singleton] at hc'
    obtain ⟨mm, hmm⟩ := hc'
    refine ⟨-c', mm, ?_, ?_⟩
    · intro hneg
      apply hu_notMem
      have hc0 : c' = 0 := by omega
      rw [hc0, zero_smul, add_zero] at hmm
      rw [← hmm]
      exact Submodule.smul_mem _ mm hmemr
    · have h1 : u = mm • r - c' • A := by rw [eq_sub_iff_add_eq]; exact hmm.symm
      rw [h1]
      simp only [neg_smul]
      abel
  exact aligned_from_basis_partner L A r u hA hr hgenA hindA θ hθ hrker c hc T hT huθ hdec hub

end Work.BW

end

/- SOURCE: Submission.Work.BW.minimal_dependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Extraction of a *minimal* linearly dependent subfamily: if a finite family
`ℓ : Fin n → ℂ` is linearly dependent over `ℚ`, then it contains a subfamily,
indexed by `Fin m` with `m ≥ 1` through an injective `e`, which is dependent while
every subfamily obtained by deleting a single element is independent.

This is the standard "minimal counterexample / minimal support" step used to
reduce a linear dependence of logarithms to one in which every proper subfamily
is independent. -/
theorem minimal_dependent {n : ℕ} (ℓ : Fin n → ℂ)
    (hdep : ¬ LinearIndependent ℚ ℓ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (e : Fin m → Fin n), Function.Injective e ∧
      (¬ LinearIndependent ℚ (fun j => ℓ (e j))) ∧
      (∀ j : Fin m, LinearIndependent ℚ (fun i : {i : Fin m // i ≠ j} => ℓ (e i))) := by
  classical
  -- A linear dependence gives a finite subset `s₀` which is already dependent.
  obtain ⟨s₀, g, hsum, i₀, hi₀, hgi₀⟩ := not_linearIndependent_iff.mp hdep
  -- Among the nonempty dependent finite subsets choose one of least cardinality.
  have hex : ∃ k : ℕ, ∃ s : Finset (Fin n), s.card = k ∧ s.Nonempty ∧
      ¬ LinearIndepOn ℚ ℓ (s : Set (Fin n)) :=
    ⟨s₀.card, s₀, rfl, ⟨i₀, hi₀⟩,
      (not_linearIndepOn_finset_iff).mpr ⟨g, hsum, i₀, hi₀, hgi₀⟩⟩
  obtain ⟨s, hscard, hsne, hsdep⟩ := Nat.find_spec hex
  -- The empty set is independent, so a strictly smaller dependent set would be nonempty.
  have hempty : LinearIndepOn ℚ ℓ ((∅ : Finset (Fin n)) : Set (Fin n)) := by
    by_contra hcon
    obtain ⟨f, -, i, hi, -⟩ := (not_linearIndepOn_finset_iff).mp hcon
    exact absurd hi (Finset.notMem_empty i)
  -- Minimality: every finite subset of smaller cardinality is independent.
  have hsmin : ∀ t : Finset (Fin n), t.card < s.card →
      LinearIndepOn ℚ ℓ (t : Set (Fin n)) := by
    intro t ht
    rcases Finset.eq_empty_or_nonempty t with ht0 | htne
    · rw [ht0]; exact hempty
    · by_contra hcon
      exact Nat.find_min hex (by rw [← hscard]; exact ht) ⟨t, rfl, htne, hcon⟩
  have hm : 1 ≤ s.card := Finset.card_pos.mpr hsne
  -- Enumerate `s` by `Fin s.card`.
  let E : s ≃ Fin s.card := Finset.equivFinOfCardEq rfl
  let e : Fin s.card → Fin n := fun j => ((E.symm j : s) : Fin n)
  have hinj : Function.Injective e := by
    intro x y hxy
    have h1 : E.symm x = E.symm y := Subtype.ext hxy
    exact E.symm.injective h1
  have hrange : Set.range e = (s : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (E.symm j).2
    · intro hy
      exact ⟨E ⟨y, hy⟩, by simp [e]⟩
  refine ⟨s.card, hm, e, hinj, ?_, ?_⟩
  -- The whole family is dependent.
  · intro hcon
    exact hsdep (by rw [← hrange]; exact (linearIndepOn_range_iff hinj ℓ).mpr hcon)
  -- Deleting any element leaves an independent family.
  · intro j
    have hlt : (s.erase (e j)).card < s.card := Finset.card_erase_lt_of_mem (E.symm j).2
    have hli := hsmin (s.erase (e j)) hlt
    have hinj' : Function.Injective (fun i : {i : Fin s.card // i ≠ j} => e i) := by
      intro x y hxy
      exact Subtype.ext (hinj hxy)
    have hrange' : Set.range (fun i : {i : Fin s.card // i ≠ j} => e i) =
        (s.erase (e j) : Set (Fin n)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨fun h => i.2 (hinj h), (E.symm i.1).2⟩
      · intro hy
        rw [Finset.mem_coe, Finset.mem_erase] at hy
        obtain ⟨hne, hmem⟩ := hy
        refine ⟨⟨E ⟨y, hmem⟩, ?_⟩, ?_⟩
        · intro hj; exact hne (by rw [← hj]; simp [e])
        · simp [e]
    exact (linearIndepOn_range_iff hinj' ℓ).mp (by rw [hrange']; exact hli)

end Work.BW

end

/- SOURCE: Submission.Work.BW.thetaC_exists_relation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Work.BW

open Complex

/-- Elementary denominateur-clearing step: a `ℚ`-linear dependence among the `ℓᵢ` yields a
nonzero **integer** relation `∑ᵢ yᵢ ℓᵢ = 0`.  Concretely, for `g : Fin m → ℚ` with
`∑ᵢ gᵢ • ℓᵢ = 0`, taking `D = ∏ᵢ (gᵢ).den` and `yᵢ = (gᵢ).num · (D / (gᵢ).den)` gives an integer
vector with `∑ᵢ yᵢ ℓᵢ = D · ∑ᵢ gᵢ ℓᵢ = 0`. -/
theorem thetaC_exists_relation {m : ℕ} (ℓ : Fin m → ℂ) (hdep : ¬ LinearIndependent ℚ ℓ) :
    ∃ y : Fin m → ℤ, y ≠ 0 ∧ thetaC ℓ y = 0 := by
  classical
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let D : ℕ := ∏ i, (g i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (g i).den_pos
  let y : Fin m → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
  -- `y` is (up to the common factor `D`) the rational vector `g`.
  have hkey : ∀ i, (y i : ℚ) = (D : ℚ) * g i := by
    intro i
    show (((g i).num * ((D / (g i).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * g i
    rw [Int.cast_mul, Int.cast_natCast]
    have hden : (g i).den ∣ D := by
      dsimp only [D]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdiv : ((D / (g i).den : ℕ) : ℚ) = (D : ℚ) / ((g i).den : ℚ) :=
      Nat.cast_div hden (by exact_mod_cast (g i).den_nz)
    have hden0 : ((g i).den : ℚ) ≠ 0 := by exact_mod_cast (g i).den_nz
    rw [hdiv, mul_div_assoc', div_eq_iff hden0]
    rw [mul_assoc, Rat.mul_den_eq_num (g i)]
    ring
  refine ⟨y, ?_, ?_⟩
  · -- `y` is nonzero because `g` is nonzero.
    intro hy0
    have hyi : y i₀ = 0 := congrFun hy0 i₀
    have h := hkey i₀
    rw [hyi, Int.cast_zero] at h
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact hi₀ ((mul_eq_zero.mp h.symm).resolve_left hD0)
  · rw [thetaC]
    have hyic : ∀ i, (y i : ℂ) = (D : ℂ) * (g i : ℂ) := fun i => by
      exact_mod_cast hkey i
    calc ∑ i, (y i : ℂ) * ℓ i
        = ∑ i, ((D : ℂ) * (g i : ℂ)) * ℓ i := Finset.sum_congr rfl fun i _ => by rw [hyic i]
      _ = (D : ℂ) * ∑ i, (g i : ℂ) * ℓ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
            have hg' : ∑ i, (g i : ℂ) * ℓ i = 0 := by
              rw [← hg]
              exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; simp
            rw [hg', mul_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_one_le_of_finite -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A single finite-place contribution `log⁺(v x)` is at most the full logarithmic height
`logHeight₁ x`: the height is the sum of all `log⁺` contributions (finite places and, with
multiplicity, infinite places), each of them nonnegative. -/
theorem logHeight_one_le_of_finite {K : Type*} [Field K] [NumberField K] (x : K)
    (v : NumberField.FinitePlace K) : (v x).posLog ≤ Height.logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  -- The infinite-place part is a sum of nonnegative terms.
  have hinf : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  -- It remains to compare the single finite-place term with the finite-place sum.
  suffices hfin : (v x).posLog ≤ ∑ᶠ w : NumberField.FinitePlace K, (w x).posLog by linarith
  by_cases hx : x = 0
  · subst hx
    simp
  · -- `log⁺ (w x)` has finite support, being contained in the finite support of `w x - 1`.
    have hsupp : Function.HasFiniteSupport (fun w : NumberField.FinitePlace K => (w x).posLog) := by
      refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hx) ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h
      exact hw (by rw [h]; simp)
    -- The function supported only at `v` is finitely supported.
    have hsingle : Function.HasFiniteSupport
        (fun w : NumberField.FinitePlace K => if w = v then (v x).posLog else 0) := by
      rw [Function.HasFiniteSupport]
      refine (Set.finite_singleton v).subset ?_
      intro w hw
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hw (by simp [h])
    have hle : (fun w : NumberField.FinitePlace K => if w = v then (v x).posLog else 0)
        ≤ (fun w : NumberField.FinitePlace K => (w x).posLog) := by
      intro w
      change (if w = v then (v x).posLog else 0) ≤ (w x).posLog
      by_cases h : w = v
      · subst h; simp
      · have : (if w = v then (v x).posLog else 0) = 0 := by simp [h]
        rw [this]; exact Real.posLog_nonneg
    calc (v x).posLog
        = ∑ᶠ w : NumberField.FinitePlace K, (if w = v then (v x).posLog else 0) := by
          rw [finsum_eq_single
            (fun w : NumberField.FinitePlace K => if w = v then (v x).posLog else 0) v
            (fun w hw => by simp [hw])]
          simp
      _ ≤ ∑ᶠ w : NumberField.FinitePlace K, (w x).posLog := finsum_le_finsum' hsingle hsupp hle

end Work.BW

end

/- SOURCE: Submission.Work.BW.wsb_helpers -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Helpers for Waldschmidt's Lemma 4.1 (import-cycle-free layer)

`Submission.Work.BW.relation_lattice_aligned_basis` imports the target theorem
`Work.BW.waldschmidt_relation_bound`, and `Submission.Work.BW.small_relation` imports
`relation_lattice_aligned_basis`.  Hence the target may **not** import `small_relation` (that would
be an import cycle).  The few facts of that file which the target needs are therefore restated
here, in a module whose import closure is `Defs`/`relation_lattice_defs`/`thetaC_exists_relation`
only:

* the `hmod` elementary bounds (`wsb_hmod_pos`, `wsb_div_d_le_hmod`, `wsb_norm_le_d_mul_hmod`);
* `wsb_coords_ne_zero`: a nonzero integer relation `∑ yᵢ ℓᵢ = 0` has all coordinates nonzero when
  every `m - 1` of the `ℓᵢ` are `ℚ`-independent;
* `wsb_exists_generator_ker`: the kernel of the log-form is generated by one element;
* `smul_theta_eq_zero_of_exp_eq_one`: a small multiple of `2πi` forces zero.
-/

namespace Work.BW

open NumberField

open Complex

/-! ## Local bounds for the logarithmic height -/

/-- A single infinite-place contribution `log⁺(v x)` is at most the full logarithmic height. -/
theorem logHeight_one_le_of_infinite {K : Type*} [Field K] [NumberField K] (x : K)
    (v : InfinitePlace K) :
    (v x).posLog ≤ Height.logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  have hsingle := Finset.single_le_sum
    (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  have hm : (1:ℝ) ≤ (v.mult : ℝ) := InfinitePlace.one_le_mult
  have hsub : (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    le_trans (by nlinarith [Real.posLog_nonneg (x := v x), hm]) hsingle
  have h2 : (0:ℝ) ≤ ∑ᶠ w : FinitePlace K, (w x).posLog :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  calc (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog := hsub
    _ ≤ Height.logHeight₁ x := by rw [h]; exact le_add_of_nonneg_right h2

/-- For a nonzero element and an archimedean place, the logarithm of its absolute value is
bounded in absolute value by the logarithmic height. -/
theorem abs_log_le_of_infinite {K : Type*} [Field K] [NumberField K] (x : K)
    (v : InfinitePlace K) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  have hh : (v x).posLog ≤ Height.logHeight₁ x := logHeight_one_le_of_infinite x v
  have hpinv : (v x⁻¹).posLog ≤ Height.logHeight₁ x⁻¹ := logHeight_one_le_of_infinite x⁻¹ v
  rw [Height.logHeight₁_inv, map_inv₀] at hpinv
  have hlog₁ : Real.log (v x) ≤ Height.logHeight₁ x := by
    have hh' := hh
    conv at hh' => lhs; rw [Real.posLog_apply]
    exact (max_le_iff.mp hh').2
  have hlog₂ : -Real.log (v x) ≤ Height.logHeight₁ x := by
    have hh' := hpinv
    conv at hh' => lhs; rw [Real.posLog_apply, Real.log_inv]
    exact (max_le_iff.mp hh').2
  rw [abs_le]
  exact ⟨by linarith, hlog₁⟩

/-- Same bound at a finite place. -/
theorem abs_log_le_of_finite {K : Type*} [Field K] [NumberField K] (x : K)
    (v : FinitePlace K) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  have hh : (v x).posLog ≤ Height.logHeight₁ x := logHeight_one_le_of_finite x v
  have hpinv : (v x⁻¹).posLog ≤ Height.logHeight₁ x⁻¹ := logHeight_one_le_of_finite x⁻¹ v
  rw [Height.logHeight₁_inv, map_inv₀] at hpinv
  have hlog₁ : Real.log (v x) ≤ Height.logHeight₁ x := by
    have hh' := hh
    conv at hh' => lhs; rw [Real.posLog_apply]
    exact (max_le_iff.mp hh').2
  have hlog₂ : -Real.log (v x) ≤ Height.logHeight₁ x := by
    have hh' := hpinv
    conv at hh' => lhs; rw [Real.posLog_apply, Real.log_inv]
    exact (max_le_iff.mp hh').2
  rw [abs_le]
  exact ⟨by linarith, hlog₁⟩

/-! ## Elementary bounds for the modified height (`hmod`) -/

lemma wsb_hmod_pos {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) : 0 < hmod β ℓ := by
  have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact lt_of_lt_of_le (div_pos one_pos hd) (le_max_right _ _)

lemma wsb_div_d_le_hmod {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) ≤ hmod β ℓ := le_max_left _ _

lemma wsb_norm_le_d_mul_hmod {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    ‖ℓ‖ ≤ (Module.finrank ℚ K : ℝ) * hmod β ℓ := by
  have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h : ‖ℓ‖ / (Module.finrank ℚ K : ℝ) ≤ hmod β ℓ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  rw [div_le_iff₀ hd] at h
  linarith

/-! ## The kernel of the log-form -/

/-- A nonzero integer relation among the `ℓᵢ` has all coordinates nonzero, when every `m - 1`
of the `ℓᵢ` are `ℚ`-independent.  (Restatement of `Work.BW.coords_ne_zero_of_relation`, which
lives in `Submission.Work.BW.small_relation` and hence cannot be imported here.) -/
lemma wsb_coords_ne_zero {m : ℕ} {ℓ : Fin m → ℂ}
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    {y : Fin m → ℤ} (hne : y ≠ 0) (hy : thetaC ℓ y = 0) (i : Fin m) : y i ≠ 0 := by
  intro hi
  have hfull : ∑ j : Fin m, (y j : ℂ) * ℓ j = 0 := hy
  have hsplit : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (y j : ℂ) * ℓ j = 0 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
      (fun j => (y j : ℂ) * ℓ j) (Finset.mem_univ i)
    have h2 : ∑ j : Fin m, (y j : ℂ) * ℓ j = 0 := hfull
    have hi' : (y i : ℂ) * ℓ i = 0 := by rw [hi]; simp
    rw [h2, hi'] at h1
    simpa using h1
  have hsub : ∑ j : {j : Fin m // j ≠ i}, ((y j.1 : ℚ) • ℓ j.1) = 0 := by
    have h := hsplit
    rw [Finset.sum_subtype (s := (Finset.univ : Finset (Fin m)).erase i)
      (p := fun j => j ≠ i) (h := fun j => by simp [Finset.mem_erase])
      (f := fun j => (y j : ℂ) * ℓ j)] at h
    simpa only [Rat.smul_def, Rat.cast_intCast] using h
  have hall := (linearIndependent_iff'.mp (hmin i)) Finset.univ
    (fun j => (y j.1 : ℚ)) hsub
  apply hne
  funext j
  by_cases hj : j = i
  · rw [hj]; exact hi
  · have := hall ⟨j, hj⟩ (Finset.mem_univ _)
    exact_mod_cast this

/-- `IsRelAbs ℓ k n` says: there is a nonzero integer relation `∑ yᵢ ℓᵢ = 0` whose `k`-th
coordinate has absolute value `n`. -/
def IsRelAbs {m : ℕ} (ℓ : Fin m → ℂ) (k : Fin m) (n : ℕ) : Prop :=
  ∃ y : Fin m → ℤ, thetaC ℓ y = 0 ∧ y ≠ 0 ∧ (y k).natAbs = n

/-- **The kernel of the log-form is generated by one element.**  If the `ℓᵢ` are `ℚ`-dependent
but every `m - 1` of them are `ℚ`-independent, then there is `t ≠ 0` with `θ t = 0` and
`ker θ = ℤ · t`.  (Restatement of the intended content of
`Work.BW.exists_generator_ker_theta`, which lives in a module that cannot be imported here.) -/
theorem wsb_exists_generator_ker {m : ℕ} (ℓ : Fin m → ℂ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    (hdep : ¬ LinearIndependent ℚ ℓ) :
    ∃ t : Fin m → ℤ, t ≠ 0 ∧ thetaC ℓ t = 0 ∧
      ∀ y : Fin m → ℤ, thetaC ℓ y = 0 → ∃ a : ℤ, y = a • t := by
  classical
  obtain ⟨z, hz0, hzθ⟩ := thetaC_exists_relation ℓ hdep
  have hzk : ∃ k : Fin m, z k ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (funext h)
  obtain ⟨k, hzk⟩ := hzk
  have hne : ∃ n, IsRelAbs ℓ k n := ⟨(z k).natAbs, z, hzθ, hz0, rfl⟩
  have hspec := Nat.find_spec hne
  simp only [IsRelAbs] at hspec
  obtain ⟨t, htθ, ht0, htn⟩ := hspec
  have htk : t k ≠ 0 := wsb_coords_ne_zero hmin ht0 htθ k
  -- normalise so that `t k > 0`
  set t' : Fin m → ℤ := if 0 < t k then t else -t with ht'def
  have ht'θ : thetaC ℓ t' = 0 := by
    rw [ht'def]; split_ifs with h
    · exact htθ
    · rw [thetaC_neg, htθ, neg_zero]
  have ht'0 : t' ≠ 0 := by
    rw [ht'def]; split_ifs with h
    · exact ht0
    · intro hcon
      exact ht0 (by rw [← neg_neg t, hcon, neg_zero])
  have ht'pos : 0 < t' k := by
    rw [ht'def]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply]
      omega
  have ht'abs : (t' k).natAbs = Nat.find hne := by
    have : (t' k).natAbs = (t k).natAbs := by
      rw [ht'def]; split_ifs with h
      · rfl
      · rw [Pi.neg_apply, Int.natAbs_neg]
    rw [this, htn]
  have ht'min : ∀ y : Fin m → ℤ, thetaC ℓ y = 0 → y ≠ 0 →
      (t' k).natAbs ≤ (y k).natAbs := by
    intro y hy0 hyne
    have h := Nat.find_min' hne (show IsRelAbs ℓ k ((y k).natAbs) from ⟨y, hy0, hyne, rfl⟩)
    rw [ht'abs]
    exact h
  refine ⟨t', ht'0, ht'θ, fun y hy0 => ?_⟩
  have hT : 0 < t' k := ht'pos
  set q : ℤ := y k / t' k with hq
  set r : ℤ := y k % t' k with hr
  have hr_eq : y k = q * t' k + r := by
    have h := Int.emod_add_mul_ediv (y k) (t' k)
    rw [← hq, ← hr] at h
    linarith [h]
  have hrmod : 0 ≤ r ∧ r < t' k :=
    ⟨Int.emod_nonneg _ (ne_of_gt hT), Int.emod_lt_of_pos _ hT⟩
  have hy' : thetaC ℓ (y - q • t') = 0 := by
    rw [sub_eq_add_neg, thetaC_add, thetaC_neg, thetaC_smul, ht'θ, mul_zero, neg_zero, hy0,
      add_zero]
  have hy'k : (y - q • t') k = r := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hr_eq]
  have hr_zero : r = 0 := by
    by_contra hrne
    have hy'ne : y - q • t' ≠ 0 := fun h => hrne (by rw [← hy'k, h]; rfl)
    have h := ht'min (y - q • t') hy' hy'ne
    rw [hy'k] at h
    have hlt : r.natAbs < (t' k).natAbs := by
      have h3 : ((r.natAbs : ℕ) : ℤ) < (((t' k).natAbs : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hrmod.1, Int.natAbs_of_nonneg (le_of_lt hT)]
        exact hrmod.2
      exact_mod_cast h3
    omega
  have hyz : y - q • t' = 0 := by
    by_contra h
    have hk' := wsb_coords_ne_zero hmin h hy' k
    rw [hy'k, hr_zero] at hk'
    exact hk' rfl
  refine ⟨q, ?_⟩
  funext j
  have hthis := congr_fun hyz j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hthis
  simpa only [Pi.smul_apply, smul_eq_mul] using hthis

/-! ## A small multiple of `2πi` vanishes -/

/-- If `exp (q θ) = 1`, `0 < q` and `q ‖θ‖ < 2π`, then `θ = 0`. -/
lemma smul_theta_eq_zero_of_exp_eq_one (q : ℕ) (θ : ℂ) (hq : 0 < q)
    (hexp : Complex.exp ((q : ℂ) * θ) = 1) (hb : (q : ℝ) * ‖θ‖ < 2 * Real.pi) : θ = 0 := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hR : ‖(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ = |(m:ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, Complex.norm_intCast]
    congr 1
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = (((2 * Real.pi : ℝ)) : ℂ) * Complex.I by
      push_cast; ring]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  have hL : ‖(q : ℂ) * θ‖ = (q : ℝ) * ‖θ‖ := by rw [norm_mul, Complex.norm_natCast]
  have h2 : (q : ℝ) * ‖θ‖ = |(m:ℝ)| * (2 * Real.pi) := by
    have h3 : ‖(q : ℂ) * θ‖ = ‖(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := by rw [hm]
    rwa [hL, hR] at h3
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1:ℝ) ≤ |(m:ℝ)| := by
      have h1' : (1:ℤ) ≤ |m| := by
        have hpos : (0:ℤ) < |m| := abs_pos.mpr hne
        omega
      calc (1:ℝ) = ((1:ℤ):ℝ) := by norm_num
        _ ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1'
        _ = |((m:ℤ):ℝ)| := by simp
    have hpos : (0:ℝ) < 2 * Real.pi := by positivity
    have hle : 2 * Real.pi ≤ (q:ℝ) * ‖θ‖ := by
      rw [h2]
      calc 2 * Real.pi = 1 * (2 * Real.pi) := by ring
        _ ≤ |(m:ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    linarith [hb]
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  rcases mul_eq_zero.mp hm with h | h
  · exact absurd h (by exact_mod_cast (ne_of_gt hq))
  · exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.minkowski_relation_vector_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Minkowski's relation vector, non-strict form

`Work.BW.minkowski_relation_vector` gives, for `∏ i, c i > 1`, a nonzero integer vector `s`
with `|s k| ≤ c k` and `|t k · s j − s k · t j| ≤ |t k| · c j` for `j ≠ k`.  Here we prove the
boundary case `∏ i, c i ≥ 1` (the form actually consumed by `Work.BW.waldschmidt_relation_bound`).

The starting point is the compact (i.e. non-strict) Minkowski convex body theorem
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure`: the body
`A⁻¹(∏ᵢ [−cᵢ, cᵢ])` is convex, symmetric, **compact**, and has volume `2ⁿ ∏ cᵢ / |det A|`,
which is `≥ 2ⁿ` as soon as `|det A| ≤ ∏ cᵢ`.  The relation statement is then the special case
`A = 1 + w ⊗ e k` (determinant `1`), exactly as in the strict file.
-/

namespace Work.BW

open MeasureTheory Module Matrix

/-- Volume of the closed box `∏ᵢ [−cᵢ, cᵢ]` in `ℝⁿ`. -/
lemma bwBoxVolume_closed {n : ℕ} (c : Fin n → ℝ) :
    volume (Set.pi Set.univ (fun i => Set.Icc (-(c i)) (c i)))
      = ∏ i, ENNReal.ofReal (2 * c i) := by
  rw [volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [Real.volume_Icc, show c i - -(c i) = 2 * c i by ring])

/-- The numerical inequality underlying the non-strict Minkowski linear forms theorem:
if `0 < cᵢ` and `|d| ≤ ∏ cᵢ` then `2ⁿ ≤ |d⁻¹| · ∏ (2 cᵢ)` (in `ENNReal`). -/
lemma bwEnnrealIneq_le {n : ℕ} (d : ℝ) (c : Fin n → ℝ) (hd : d ≠ 0)
    (hc : ∀ i, 0 < c i) (hprod : |d| ≤ ∏ i, c i) :
    (2 : ENNReal) ^ n ≤ ENNReal.ofReal |d⁻¹| * ∏ i, ENNReal.ofReal (2 * c i) := by
  have hmulprod : ∏ i : Fin n, (2 * c i) = (2:ℝ)^n * ∏ i, c i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdabs : 0 < |d| := abs_pos.mpr hd
  have hA : 0 < (2:ℝ)^n := by positivity
  have hnn : 0 ≤ |d⁻¹| * ∏ i : Fin n, (2 * c i) :=
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun i _ => by linarith [hc i]))
  have hmain : (2:ℝ)^n ≤ |d⁻¹| * ∏ i : Fin n, (2 * c i) := by
    rw [abs_inv, hmulprod,
        show |d|⁻¹ * ((2:ℝ)^n * ∏ i, c i) = (2:ℝ)^n * (|d|⁻¹ * ∏ i, c i) by ring]
    rw [le_mul_iff_one_le_right hA, inv_mul_eq_div, one_le_div hdabs]
    exact hprod
  calc (2 : ENNReal) ^ n
      = ENNReal.ofReal ((2:ℝ)^n) := by
        rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]; simp
    _ ≤ ENNReal.ofReal (|d⁻¹| * ∏ i : Fin n, (2 * c i)) := by
        rw [ENNReal.ofReal_le_ofReal_iff hnn]
        exact hmain
    _ = ENNReal.ofReal |d⁻¹| * ∏ i, ENNReal.ofReal (2 * c i) := by
        rw [ENNReal.ofReal_mul (abs_nonneg _),
            ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hc i])]

/-- **Minkowski's theorem on linear forms, non-strict form.**  For a nonsingular real `n × n`
matrix `A` and positive reals `c i` with `|det A| ≤ ∏ i, c i`, there is a nonzero integer
vector `x` with `|∑ j, A i j * x j| ≤ c i` for every `i`. -/
theorem minkowski_linear_forms_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hprod : |A.det| ≤ ∏ i, c i) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |∑ j, A i j * (x j : ℝ)| ≤ c i := by
  classical
  -- The lattice `ℤⁿ ⊆ ℝⁿ` and its unit fundamental domain.
  haveI : Countable ↥((Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup) :=
    inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))))
  haveI : DiscreteTopology ↥((Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup) := inferInstance
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  haveI : Nontrivial (Fin n → ℝ) := inferInstance
  have hFvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  -- The linear map defined by `A` and the symmetric convex body.
  set f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A with hf
  have hfdet : LinearMap.det f = A.det := by rw [hf, LinearMap.det_toLin']
  have hfne : LinearMap.det f ≠ 0 := by rw [hfdet]; exact hA
  set s : Set (Fin n → ℝ) := {x | ∀ i, |(f x) i| ≤ c i} with hsd
  have hs_eq : s = f ⁻¹' (Set.pi Set.univ (fun i => Set.Icc (-(c i)) (c i))) := by
    ext x
    simp only [hsd, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, abs_le]
  -- Symmetry.
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hsd, Set.mem_ofPred_eq] at hx ⊢
    intro i
    rw [map_neg, Pi.neg_apply, abs_neg]
    exact hx i
  -- Convexity.
  have hconv : Convex ℝ s := by
    rw [hs_eq]
    exact (convex_pi (fun i _ => convex_Icc (-(c i)) (c i))).linear_preimage f
  -- Compactness (the new ingredient compared with the strict version).
  have hcpt : IsCompact s := by
    rw [hs_eq]
    have hker : LinearMap.ker f = ⊥ := by
      by_contra h
      exact hfne ((LinearMap.det_eq_zero_iff_ker_ne_bot).mpr h)
    exact (LinearMap.isClosedEmbedding_of_injective (f := f) hker).isCompact_preimage
      (isCompact_univ_pi (fun i => isCompact_Icc))
  -- Volume of the body.
  have hvol : volume s = ENNReal.ofReal |(A.det)⁻¹| * ∏ i, ENNReal.ofReal (2 * c i) := by
    have hpre : volume (f ⁻¹' (Set.pi Set.univ (fun i => Set.Icc (-(c i)) (c i))))
        = ENNReal.ofReal |(A.det)⁻¹| * ∏ i, ENNReal.ofReal (2 * c i) := by
      rw [Measure.addHaar_preimage_linearMap volume hfne
            (Set.pi Set.univ (fun i => Set.Icc (-(c i)) (c i))), hfdet, bwBoxVolume_closed]
    rw [hs_eq, hpre]
  -- The Minkowski volume inequality.
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n)))
      * 2 ^ Module.finrank ℝ (Fin n → ℝ) ≤ volume s := by
    rw [hFvol, one_mul, hvol, Module.finrank_fin_fun]
    exact bwEnnrealIneq_le A.det c hA hc hprod
  -- Minkowski's (non-strict) convex body theorem.
  obtain ⟨x0, hx0ne, hx0mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume) hsymm hconv hcpt hineq
  -- Extract the integer coordinates of `x0`.
  have hcoord : ∀ i, ∃ z : ℤ, (x0 : Fin n → ℝ) i = (z : ℝ) := by
    intro i
    have hmem : (x0 : Fin n → ℝ)
        ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) := by
      simpa using x0.2
    have h := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin n))
        (x0 : Fin n → ℝ)).mp hmem i
    obtain ⟨z, hz⟩ := h
    refine ⟨z, ?_⟩
    rw [Pi.basisFun_repr] at hz
    simpa using hz.symm
  choose z hz using hcoord
  refine ⟨z, ?_, ?_⟩
  · -- `z ≠ 0`
    intro hz0
    exact hx0ne (by
      apply Subtype.ext
      funext i
      rw [hz i, hz0]
      simp)
  · -- the size estimates
    intro i
    have hmem : ∀ i, |(f (x0 : Fin n → ℝ)) i| ≤ c i := by
      simpa [hsd, Set.mem_ofPred_eq] using hx0mem
    have hfi : (f (x0 : Fin n → ℝ)) i = ∑ j, A i j * (x0 : Fin n → ℝ) j := by
      rw [hf, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
    calc |∑ j, A i j * (z j : ℝ)|
        = |∑ j, A i j * (x0 : Fin n → ℝ) j| := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => by rw [← hz j])
      _ = |(f (x0 : Fin n → ℝ)) i| := by rw [hfi]
      _ ≤ c i := hmem i

/-- **Minkowski's relation vector, non-strict form** (`Work.BW.minkowski_relation_vector_le`).

Given integers `t : Fin M → ℤ` with `t k ≠ 0` and positive reals `c` with `∏ i, c i ≥ 1`,
there is a nonzero integer vector `s` with

* `|s k| ≤ c k`, and
* `|t k · s j − s k · t j| ≤ |t k| · c j` for every `j ≠ k`. -/
theorem minkowski_relation_vector_le {M : ℕ} (t : Fin M → ℤ) (k : Fin M) (htk : t k ≠ 0)
    (c : Fin M → ℝ) (hc : ∀ i, 0 < c i) (hprod : 1 ≤ ∏ i, c i) :
    ∃ s : Fin M → ℤ, s ≠ 0 ∧ |(s k : ℝ)| ≤ c k ∧
      ∀ j : Fin M, j ≠ k →
        |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)|
          ≤ |((t k : ℤ) : ℝ)| * c j := by
  classical
  -- The rank-one vector `u` (equal to `t i / t k` off `k`, and `0` at `k`),
  -- and the elementary vector `r = e k`.
  let r : Fin M → ℝ := fun j => if j = k then 1 else 0
  let w : Fin M → ℝ := fun i => -(if i = k then 0 else ((t i : ℤ) : ℝ) / ((t k : ℤ) : ℝ))
  -- The matrix `A = 1 - u ⊗ e k`: row `k` is `e k`, row `i ≠ k` is `e i − (t i / t k) e k`.
  let A : Matrix (Fin M) (Fin M) ℝ := 1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit r
  -- Its determinant is `1`.
  have hdet : A.det = 1 := by
    show (1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit r).det = 1
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hdot : r ⬝ᵥ w = 0 := by
      rw [dotProduct]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h : x = k
      · subst h; simp [r, w]
      · simp [r, w, h]
    rw [hdot]; norm_num
  have hAne : A.det ≠ 0 := by rw [hdet]; norm_num
  have hprod' : |A.det| ≤ ∏ i, c i := by rw [hdet]; simpa using hprod
  -- Minkowski's linear forms theorem (non-strict).
  obtain ⟨x, hx0, hx⟩ := minkowski_linear_forms_le k.pos A hAne c hc hprod'
  -- Entries of `A`.
  have hAij : ∀ i j : Fin M, A i j = (if i = j then (1:ℝ) else 0) + w i * r j := by
    intro i j
    simp [A, Matrix.mul_apply, Matrix.one_apply]
  have hwk : w k = 0 := by simp [w]
  have hwj : ∀ j : Fin M, j ≠ k → w j = -(((t j : ℤ):ℝ) / ((t k:ℤ):ℝ)) := by
    intro j hj; simp [w, hj]
  -- Evaluation of the linear forms on `x`.
  have hsum : ∀ i, ∑ j, A i j * (x j : ℝ) = (x i : ℝ) + w i * (x k : ℝ) := by
    intro i
    have h1 : ∑ j, A i j * (x j : ℝ)
        = ∑ j, ((if i = j then (1:ℝ) else 0) * (x j : ℝ)) + ∑ j, w i * r j * (x j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hAij i j]; ring
    rw [h1]
    have h2 : ∑ j, (if i = j then (1:ℝ) else 0) * (x j : ℝ) = (x i : ℝ) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]; simp
    have h3 : ∑ j, w i * r j * (x j : ℝ) = w i * (x k : ℝ) := by
      have h3a : ∑ j, w i * r j * (x j : ℝ) = ∑ j, w i * (r j * (x j : ℝ)) := by
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h3a, ← Finset.mul_sum]
      congr 1
      simp only [r, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']; simp
    rw [h2, h3]
  refine ⟨x, hx0, ?_, ?_⟩
  · -- `|x k| ≤ c k`
    have hk := hx k
    rw [hsum k] at hk
    rw [hwk] at hk
    simpa using hk
  · -- the determinant-type bound
    intro j hj
    have hj' := hx j
    rw [hsum j, hwj j hj] at hj'
    have hT : ((t k : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr htk
    have hkey : ((t k : ℤ) : ℝ) * (x j : ℝ) - (x k : ℝ) * ((t j : ℤ) : ℝ)
        = ((t k : ℤ) : ℝ) * ((x j : ℝ) - (((t j : ℤ) : ℝ) / ((t k : ℤ) : ℝ)) * (x k : ℝ)) := by
      field_simp
    rw [hkey, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    convert hj' using 1 <;> first | rfl | ring_nf

end Work.BW

end

/- SOURCE: Submission.Work.BW.isIntegral_of_forall_finitePlace_le_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- At a finite place `v` (a non-zero prime ideal of `𝓞 K`), the `v`-adic absolute value of `x`
is `≤ 1` if and only if the `v`-adic valuation of `x` is `≤ 1`. This is the dictionary between
the absolute-value formulation of the finite places and the `ℤᵐ⁰`-valued valuation attached to a
maximal ideal. -/
lemma adicAbv_le_one_iff_valuation_le_one {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : K) :
    NumberField.HeightOneSpectrum.adicAbv K v x ≤ 1 ↔
      (IsDedekindDomain.HeightOneSpectrum.valuation K v) x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)]

/-- A number field element whose finite places all have `v`-adic absolute value `≤ 1` is an
algebraic integer. This is the "local" (non-archimedean) half of the product formula
characterisation of `𝓞 K` as the intersection of the valuation rings of the finite places. -/
theorem isIntegral_of_forall_finitePlace_le_one {K : Type*} [Field K] [NumberField K] (β : K)
    (h : ∀ v : NumberField.FinitePlace K, v β ≤ 1) : IsIntegral ℤ β := by
  refine (IsIntegralClosure.isIntegral_iff (A := NumberField.RingOfIntegers K) (R := ℤ)
    (B := K)).mpr ?_
  have key : β ∈ (algebraMap (NumberField.RingOfIntegers K) K).range :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := NumberField.RingOfIntegers K) K β (fun v => ?_)
  · obtain ⟨y, hy⟩ := key
    exact ⟨y, hy⟩
  · have hle : NumberField.HeightOneSpectrum.adicAbv K v β ≤ 1 := by
      have h1 := h (NumberField.FinitePlace.mk v)
      rwa [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding] at h1
    exact (adicAbv_le_one_iff_valuation_le_one v β).mp hle

end Work.BW

end

/- SOURCE: Submission.Work.BW.valuation_eq_exp_neg_count -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open IsDedekindDomain FractionalIdeal

/-- The `v`-adic valuation of a nonzero `x : K` is the exponential of minus the exponent of the
prime `v` in the principal fractional ideal generated by `x`. -/
theorem valuation_eq_exp_neg_count {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp
      (-(FractionalIdeal.count K v (FractionalIdeal.spanSingleton
        (nonZeroDivisors (NumberField.RingOfIntegers K)) x))) := by
  classical
  obtain ⟨r, s, hrs⟩ :=
    IsLocalization.exists_mk'_eq (nonZeroDivisors (NumberField.RingOfIntegers K)) x
  have hs_ne : (s : NumberField.RingOfIntegers K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hr_ne : r ≠ 0 := by
    intro hr
    apply hx
    rw [← hrs, hr, IsLocalization.mk'_eq_zero_iff]
    exact ⟨s, Subtype.ext (mul_zero _)⟩
  rw [← hrs]
  have hspanr : (Ideal.span {r} : Ideal (NumberField.RingOfIntegers K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hr_ne
  have hspans :
      (Ideal.span {(s : NumberField.RingOfIntegers K)} : Ideal (NumberField.RingOfIntegers K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hs_ne
  have h_aJ : FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K))
        (IsLocalization.mk' K r s) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K))
          ((algebraMap (NumberField.RingOfIntegers K) K) (s : NumberField.RingOfIntegers K))⁻¹ *
        ↑(Ideal.span {r} : Ideal (NumberField.RingOfIntegers K)) := by
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.coeIdeal_span_singleton r, mul_comm]
  have hI : FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K))
      (IsLocalization.mk' K r s) ≠ 0 := by
    rw [hrs]; exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hcount : FractionalIdeal.count K v (FractionalIdeal.spanSingleton
        (nonZeroDivisors (NumberField.RingOfIntegers K)) (IsLocalization.mk' K r s))
      = FractionalIdeal.count K v (↑(Ideal.span {r}) :
            FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)
        - FractionalIdeal.count K v (↑(Ideal.span {(s : NumberField.RingOfIntegers K)}) :
            FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
    rw [FractionalIdeal.count_well_defined K v hI h_aJ, ← FractionalIdeal.count_coe K v hspanr,
      ← FractionalIdeal.count_coe K v hspans]
  have hint_r : v.intValuation r = WithZero.exp (-(FractionalIdeal.count K v
      (↑(Ideal.span {r}) : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K))) := by
    rw [v.intValuation_if_neg hr_ne, ← FractionalIdeal.count_coe K v hspanr]
  have hint_s : v.intValuation (s : NumberField.RingOfIntegers K) = WithZero.exp
      (-(FractionalIdeal.count K v
      (↑(Ideal.span {(s : NumberField.RingOfIntegers K)}) :
        FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K))) := by
    rw [v.intValuation_if_neg hs_ne, ← FractionalIdeal.count_coe K v hspans]
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_mk', hint_r, hint_s, hcount,
    ← WithZero.exp_sub]
  congr 1
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.finitePlace_posLog_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The positive logarithm of a finite place is the valuation times `log` of the norm

For a nonzero `β` in a number field `L` and a finite place `v` of `L`, the positive part of the
logarithm of the value `v β` is exactly

`max 0 (- val_v(β)) · log N(v)`,

where `val_v(β) = FractionalIdeal.count L v.maximalIdeal (spanSingleton _ β)` is the valuation
attached to `v` and `N(v) = Ideal.absNorm v.maximalIdeal.asIdeal` is the norm of the place.

Equivalently `v β = N(v) ^ (- val_v(β))`, which is `FinitePlace.norm_embedding'` combined with
`Work.BW.valuation_eq_exp_neg_count`; the statement below is its logarithm, using the elementary
identity `(n * L)⁺ = (max 0 n).toNat * L` for `0 ≤ L`.
-/

namespace Work.BW

open scoped nonZeroDivisors

/-- `WithZeroMulInt.toNNReal` evaluated at `WithZero.exp n` is the `n`-th power of the base. -/
lemma toNNReal_exp {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he (WithZero.exp_ne_zero (a := n))]
  congr 1

/-- The positive part of an integer multiple of a nonnegative real number. -/
lemma posLog_int_mul (n : ℤ) {L : ℝ} (hL : 0 ≤ L) :
    (n * L)⁺ = ((max 0 n).toNat : ℝ) * L := by
  rcases lt_or_ge n 0 with h | h
  · have hn : ((n : ℤ) : ℝ) * L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) hL
    rw [max_eq_left h.le, Int.toNat_zero, Nat.cast_zero, zero_mul, posPart_eq_zero.mpr hn]
  · have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [max_eq_right h, hcast]
    exact posPart_eq_self.mpr (mul_nonneg (by exact_mod_cast h) hL)

theorem finitePlace_posLog_eq {L : Type*} [Field L] [NumberField L] (β : L) (hβ : β ≠ 0)
    (v : NumberField.FinitePlace L) :
    (Real.log (v β))⁺ =
      (((max 0 (-(FractionalIdeal.count L v.maximalIdeal
        (FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers L)) β)))).toNat : ℕ) : ℝ) *
      Real.log ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) := by
  have hval := valuation_eq_exp_neg_count v.maximalIdeal hβ
  have hvβ : v β = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ)) ^
      (-(FractionalIdeal.count L v.maximalIdeal (FractionalIdeal.spanSingleton
        (nonZeroDivisors (NumberField.RingOfIntegers L)) β))) := by
    rw [← NumberField.FinitePlace.norm_embedding_eq v β,
      NumberField.FinitePlace.norm_embedding', hval, toNNReal_exp,
      NNReal.coe_zpow, NNReal.coe_natCast]
  rw [hvβ, Real.log_zpow, posLog_int_mul _ (Real.log_nonneg (by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))]

end Work.BW

end

/- SOURCE: Submission.Work.BW.finitePlace_eq_one_of_abs_log_lt_log_two -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A finite place takes the value `1` when `|log| < log 2`

For a nonzero `x` in a number field `K` and a finite place `v`, the value `v x` is a power
`q ^ n` where `q = N(v) ≥ 2` is the norm of the place and `n : ℤ`.  Hence if
`|log (v x)| < log 2`, then `|n| · log q < log 2 ≤ log q`, forcing `n = 0`, i.e. `v x = 1`.
-/

namespace Work.BW

open scoped nonZeroDivisors

/-- Auxiliary arithmetic fact: a power `q ^ n` (`q ≥ 2`, `n : ℤ`) whose logarithm has absolute
value `< log 2` must be `1`. -/
lemma zpow_eq_one_of_abs_log_lt {q : ℕ} (hq : 2 ≤ q) {n : ℤ}
    (h : |Real.log ((q : ℝ) ^ n)| < Real.log 2) : (q : ℝ) ^ n = 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlog2_le : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  rw [Real.log_zpow] at h
  have hlt := (abs_lt.mp h).2
  have hgt := (abs_lt.mp h).1
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have hn1 : n ≤ -1 := by omega
      have hnn : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
      have hle : (n : ℝ) * Real.log (q : ℝ) ≤ -Real.log 2 := by
        have h1 : (n : ℝ) * Real.log (q : ℝ) ≤ (-1 : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hnn hlogq_pos.le
        nlinarith [h1, hlog2_le]
      linarith
    · exact hn
    · have hn1 : 1 ≤ n := by omega
      have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hle : Real.log 2 ≤ (n : ℝ) * Real.log (q : ℝ) := by
        have h1 : (1 : ℝ) * Real.log (q : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hnn hlogq_pos.le
        nlinarith [h1, hlog2_le]
      linarith
  rw [hn0, zpow_zero]

theorem finitePlace_eq_one_of_abs_log_lt_log_two {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {x : K} (hx : x ≠ 0)
    (h : |Real.log (v x)| < Real.log 2) : v x = 1 := by
  have hvx : v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) ^
      (-(FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton
        (nonZeroDivisors (NumberField.RingOfIntegers K)) x))) := by
    rw [← NumberField.FinitePlace.norm_embedding_eq v x,
      NumberField.FinitePlace.norm_embedding', valuation_eq_exp_neg_count v.maximalIdeal hx,
      toNNReal_exp, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [hvx] at h ⊢
  have hq2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    omega
  exact zpow_eq_one_of_abs_log_lt hq2 h

end Work.BW

end

/- SOURCE: Submission.Work.BW.mvFrobenius_diff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

/-!
# The Frobenius difference `(∑ Xᵢᵏ)^p - ∑ Xᵢ^(kp)` is `p` times a symmetric polynomial

For a prime `p` and natural numbers `n`, `k`, the polynomial

  `(∑ i, X i ^ k) ^ p - ∑ i, X i ^ (k * p)`

has all of its integer coefficients divisible by `p`, and is symmetric.  Hence
it equals `p • Ψ` for a symmetric polynomial `Ψ` with integer coefficients.
This is the elementary "Freshman's dream" input used for the Frobenius–MvPolynomial
step in the Baker–Wüstholz argument.

The proof goes through reduction modulo `p`: the Frobenius endomorphism of
`MvPolynomial (Fin n) (ZMod p)` sends the first summand to the second, so the whole
difference maps to `0`, i.e. every coefficient is divisible by `p`.  Symmetry of the
quotient `Ψ` is deduced from symmetry of the difference by cancelling the (nonzero)
scalar `p`.
-/

namespace Work.BW

/-- If every coefficient of `H : MvPolynomial σ ℤ` is divisible by `p`, then `H` is
`p` times an explicit polynomial obtained by dividing each coefficient by `p`. -/
lemma exists_zsmul_eq_of_coeff_dvd {σ : Type*} [DecidableEq σ] (p : ℕ) (H : MvPolynomial σ ℤ)
    (h : ∀ m, (p : ℤ) ∣ H.coeff m) : ∃ Ψ : MvPolynomial σ ℤ, (p : ℤ) • Ψ = H := by
  refine ⟨∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m / (p : ℤ)), ?_⟩
  rw [MvPolynomial.smul_eq_C_mul]
  rw [Finset.mul_sum]
  trans ∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m)
  · refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [MvPolynomial.C_mul_monomial, Int.mul_ediv_cancel' (h m)]
  · exact MvPolynomial.support_sum_monomial_coeff H

/-- `map` commutes with the power sum `∑ i, X i ^ k`. -/
lemma map_X_pow_sum (n k p : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p))
        (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k)
      = ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ k := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_pow, MvPolynomial.map_X]

/-- Frobenius ("Freshman's dream") in characteristic `p`. -/
lemma frobenius_sum_pow_X (n k p : ℕ) (hp : p.Prime) :
    (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ k) ^ p
      = ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (k * p) := by
  haveI : ExpChar (ZMod p) p := ExpChar.prime hp
  rw [sum_pow_char p Finset.univ
    (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ k)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← pow_mul]

/-- Reduction of the Frobenius difference modulo `p` vanishes. -/
lemma map_intCast_zmod_frobenius (n k p : ℕ) (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p))
      ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k) ^ p
        - ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (k * p)) = 0 := by
  rw [map_sub, map_pow, map_X_pow_sum n k p, map_X_pow_sum n (k * p) p,
      frobenius_sum_pow_X n k p hp, sub_self]

/-- `rename` commutes with integer scalar multiplication. -/
lemma rename_int_smul {σ τ : Type*} (e : σ ≃ τ) (c : ℤ) (x : MvPolynomial σ ℤ) :
    MvPolynomial.rename e (c • x) = c • MvPolynomial.rename e x := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C]

/-- Multiplication by a nonzero integer is injective on `MvPolynomial σ ℤ`. -/
lemma zsmul_int_injective {σ : Type*} (p : ℕ) (hp : p ≠ 0) {x y : MvPolynomial σ ℤ}
    (h : (p : ℤ) • x = (p : ℤ) • y) : x = y := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul] at h
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp)) h

theorem mvFrobenius_diff (n k p : ℕ) (hp : p.Prime) :
    ∃ Ψ : MvPolynomial (Fin n) ℤ, MvPolynomial.IsSymmetric Ψ ∧
      (p : ℤ) • Ψ = (∑ i, MvPolynomial.X i ^ k) ^ p - ∑ i, MvPolynomial.X i ^ (k * p) := by
  -- The Frobenius difference is symmetric.
  have hsymm : MvPolynomial.IsSymmetric
      ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k) ^ p
        - ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (k * p)) := by
    have hF : MvPolynomial.IsSymmetric
        (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k) := by
      have h := MvPolynomial.psum_isSymmetric (Fin n) ℤ k
      simpa only [MvPolynomial.psum] using h
    have hG : MvPolynomial.IsSymmetric
        (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (k * p)) := by
      have h := MvPolynomial.psum_isSymmetric (Fin n) ℤ (k * p)
      simpa only [MvPolynomial.psum] using h
    refine MvPolynomial.IsSymmetric.sub ?_ hG
    intro e
    rw [map_pow, hF e]
  -- Every coefficient of the Frobenius difference is divisible by `p`.
  have hcoeff : ∀ m : Fin n →₀ ℕ,
      (p : ℤ) ∣ ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k) ^ p
        - ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (k * p)).coeff m := by
    intro m
    have h2 : (MvPolynomial.map (Int.castRingHom (ZMod p))
        ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k) ^ p
          - ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (k * p))).coeff m = 0 := by
      rw [map_intCast_zmod_frobenius n k p hp]
      simp
    rw [MvPolynomial.coeff_map] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨Ψ, hΨ⟩ := exists_zsmul_eq_of_coeff_dvd p _ hcoeff
  refine ⟨Ψ, ?_, hΨ⟩
  -- Symmetry of the quotient, by cancelling `p`.
  intro e
  have key : (p : ℤ) • MvPolynomial.rename e Ψ = (p : ℤ) • Ψ := by
    rw [← rename_int_smul e (p : ℤ) Ψ, hΨ]
    exact hsymm e
  exact zsmul_int_injective p hp.ne_zero key

end Work.BW

end

/- SOURCE: Submission.Work.BW.powSum_norm_sub_lt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The norm of a sum of a multiset of elements of a seminormed additive commutative group is
bounded by the sum of the norms. -/
theorem multiset_norm_sum_le {α : Type*} {E : Type*} [SeminormedAddCommGroup E]
    (s : Multiset α) (f : α → E) :
    ‖(s.map f).sum‖ ≤ (s.map (fun x => ‖f x‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le (f a) (Multiset.map f s).sum).trans (add_le_add le_rfl ih)

theorem powSum_norm_sub_lt (P : Polynomial ℤ) (hP : P.Monic) (p k : ℕ) {H : ℝ}
    (hroot : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ H)
    (hbig : (P.natDegree : ℝ) * H ^ (k * p) + (P.natDegree : ℝ) * H ^ k < (p : ℝ)) :
    ‖((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ (k * p))).sum
      - ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k)).sum‖ < (p : ℝ) := by
  classical
  set R : Multiset ℂ := (P.map (Int.castRingHom ℂ)).roots with hR
  set c : ℝ := H ^ (k * p) + H ^ k with hc
  have hQne : (P.map (Int.castRingHom ℂ)) ≠ 0 := (hP.map (Int.castRingHom ℂ)).ne_zero
  have hcard : R.card = P.natDegree := by
    rw [hR]
    exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective P (RingHom.injective_int _)
  have hbigc : (P.natDegree : ℝ) * c < (p : ℝ) := by
    rw [hc, mul_add]
    exact hbig
  by_cases hR0 : R = 0
  · -- the multiset of roots is empty: both sums vanish, and `p > 0`
    have hcard0 : R.card = 0 := by rw [hR0]; simp
    have hnd : P.natDegree = 0 := by rw [← hcard]; exact hcard0
    have hp0 : (0 : ℝ) < (p : ℝ) := by
      have h' : (P.natDegree : ℝ) * H ^ (k * p) + (P.natDegree : ℝ) * H ^ k = 0 := by
        rw [hnd]; simp
      rw [h'] at hbig
      exact hbig
    have h1 : (R.map (fun z => z ^ (k * p))).sum = 0 := by rw [hR0]; simp
    have h2 : (R.map (fun z => z ^ k)).sum = 0 := by rw [hR0]; simp
    simpa [h1, h2] using hp0
  · -- there is at least one root, hence `H ≥ 0`
    obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hR0
    have hz0mem : z0 ∈ (P.map (Int.castRingHom ℂ)).roots := by rw [← hR]; exact hz0
    have hz0root : (P.map (Int.castRingHom ℂ)).IsRoot z0 :=
      (Polynomial.mem_roots hQne).mp hz0mem
    have hH0 : 0 ≤ H := le_trans (norm_nonneg z0) (hroot z0 hz0root)
    have hcpos : 0 ≤ c := by
      rw [hc]
      exact add_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _)
    have hbound : (R.map (fun z => ‖z ^ (k * p) - z ^ k‖)).sum ≤ (R.card : ℝ) * c := by
      have hpoint : ∀ x ∈ R.map (fun z => ‖z ^ (k * p) - z ^ k‖), x ≤ c := by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        have hzmem : z ∈ (P.map (Int.castRingHom ℂ)).roots := by rw [← hR]; exact hz
        have hzroot : (P.map (Int.castRingHom ℂ)).IsRoot z :=
          (Polynomial.mem_roots hQne).mp hzmem
        have hzH : ‖z‖ ≤ H := hroot z hzroot
        rw [hc]
        calc ‖z ^ (k * p) - z ^ k‖ ≤ ‖z ^ (k * p)‖ + ‖z ^ k‖ := norm_sub_le _ _
          _ = ‖z‖ ^ (k * p) + ‖z‖ ^ k := by rw [norm_pow, norm_pow]
          _ ≤ H ^ (k * p) + H ^ k :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg z) hzH _)
                (pow_le_pow_left₀ (norm_nonneg z) hzH _)
      have := Multiset.sum_le_card_nsmul (R.map (fun z => ‖z ^ (k * p) - z ^ k‖)) c hpoint
      simpa [Multiset.card_map, nsmul_eq_mul] using this
    calc ‖(R.map (fun z => z ^ (k * p))).sum - (R.map (fun z => z ^ k)).sum‖
        = ‖(R.map (fun z => z ^ (k * p) - z ^ k)).sum‖ := by rw [Multiset.sum_map_sub]
      _ ≤ (R.map (fun z => ‖z ^ (k * p) - z ^ k‖)).sum := multiset_norm_sum_le R (fun z => z ^ (k * p) - z ^ k)
      _ ≤ (R.card : ℝ) * c := hbound
      _ ≤ (P.natDegree : ℝ) * c := by
          apply mul_le_mul_of_nonneg_right _ hcpos
          rw [hcard]
      _ < (p : ℝ) := hbigc

end Work.BW

end

/- SOURCE: Submission.Work.BW.powSum_eq_of_small_house -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

open Polynomial

/-- **The power sums of a polynomial of small house are "Frobenius-periodic".**  If every complex
root of the monic `P` has norm at most `H`, and `p` is a prime with
`n·H^{kp} + n·H^k < p` (`n = P.natDegree`), then the `kp`-th and `k`-th power sums coincide. -/
theorem powSum_eq_of_small_house (P : Polynomial ℤ) (hP : P.Monic)
    (p : ℕ) (hp : p.Prime) (k : ℕ) {H : ℝ}
    (hroot : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ H)
    (hbig : (P.natDegree : ℝ) * H ^ (k * p) + (P.natDegree : ℝ) * H ^ k < (p : ℝ)) :
    ∃ c : ℤ,
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ (k * p))).sum = (c : ℂ) ∧
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k)).sum = (c : ℂ) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- The two power sums are integers (Newton's identities / symmetric functions over `ℤ`).
  obtain ⟨ck, hck⟩ := Work.BW.pow_sum_roots_int P hP k
  obtain ⟨ckp, hckp⟩ := Work.BW.pow_sum_roots_int P hP (k * p)
  set m : Multiset ℂ := (P.map (Int.castRingHom ℂ)).roots with hm
  have hck' : (m.map (fun z => z ^ k)).sum = (ck : ℂ) := by rw [hm]; exact hck
  have hckp' : (m.map (fun z => z ^ (k * p))).sum = (ckp : ℂ) := by rw [hm]; exact hckp
  -- ### Congruence `ckp ≡ ck (mod p)`
  -- Freshman's dream in `MvPolynomial (Fin n) ℤ`: `(∑ Xᵢ^k)^p - ∑ Xᵢ^{kp}` is `p` times a
  -- symmetric integral polynomial `Ψ`.
  have hcong : (p : ℤ) ∣ (ckp - ck) := by
    have hcard : m.card = P.natDegree := by
      rw [hm, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), hP.natDegree_map]
    obtain ⟨Ψ, hΨsym, hΨeq⟩ := Work.BW.mvFrobenius_diff P.natDegree k p hp
    -- Evaluation of symmetric polynomials at the roots, as an algebra homomorphism `ℤ → ℂ`.
    let e : MvPolynomial.symmetricSubalgebra (Fin P.natDegree) ℤ →ₐ[ℤ] ℂ :=
      MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin P.natDegree) ℤ m
    let S : MvPolynomial.symmetricSubalgebra (Fin P.natDegree) ℤ :=
      MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin P.natDegree) (Polynomial.X ^ k)
    let T : MvPolynomial.symmetricSubalgebra (Fin P.natDegree) ℤ :=
      MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin P.natDegree)
        (Polynomial.X ^ (k * p))
    have heS : e S = (ck : ℂ) := by
      have h := MvPolynomial.symmetricSubalgebra.aevalMultiset_sumPolynomial
        (σ := Fin P.natDegree) (R := ℤ) (S := ℂ) (m := m) (p := Polynomial.X ^ k)
        (by simpa using hcard)
      simp only [Polynomial.aeval_X, map_pow] at h
      exact h.trans hck'
    have heT : e T = (ckp : ℂ) := by
      have h := MvPolynomial.symmetricSubalgebra.aevalMultiset_sumPolynomial
        (σ := Fin P.natDegree) (R := ℤ) (S := ℂ) (m := m) (p := Polynomial.X ^ (k * p))
        (by simpa using hcard)
      simp only [Polynomial.aeval_X, map_pow] at h
      exact h.trans hckp'
    have hcoS : (S : MvPolynomial (Fin P.natDegree) ℤ) = ∑ i, MvPolynomial.X i ^ k := by
      have h := MvPolynomial.symmetricSubalgebra.coe_sumPolynomial
        (σ := Fin P.natDegree) (R := ℤ) (p := Polynomial.X ^ k)
      simpa [S] using h
    have hcoT : (T : MvPolynomial (Fin P.natDegree) ℤ) = ∑ i, MvPolynomial.X i ^ (k * p) := by
      have h := MvPolynomial.symmetricSubalgebra.coe_sumPolynomial
        (σ := Fin P.natDegree) (R := ℤ) (p := Polynomial.X ^ (k * p))
      simpa [T] using h
    have hcoST : ((S ^ p - T : MvPolynomial.symmetricSubalgebra (Fin P.natDegree) ℤ)
        : MvPolynomial (Fin P.natDegree) ℤ) = (p : ℤ) • Ψ := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_pow, hcoS, hcoT, hΨeq]
    have heq : (S ^ p - T : MvPolynomial.symmetricSubalgebra (Fin P.natDegree) ℤ)
        = (p : ℤ) • ⟨Ψ, hΨsym⟩ := by
      apply Subtype.ext
      rw [hcoST]
      simp
    have hev : e (S ^ p - T) = (p : ℤ) • e ⟨Ψ, hΨsym⟩ := by
      rw [heq, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
    -- `Ψ` takes an *integer* value at the roots: the image of the subalgebra is `ℤ`.
    have hm' : Multiset.map (fun x => P.leadingCoeff • x) (P.aroots ℂ) = m := by
      rw [hm, Polynomial.aroots_def, algebraMap_int_eq, hP.leadingCoeff]
      simp
    have hmem : e ⟨Ψ, hΨsym⟩ ∈ Set.range (algebraMap ℤ ℂ) := by
      have h := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
        (σ := Fin P.natDegree) (R := ℤ) (S := ℤ) (A := ℂ) (q := P) (p := ⟨Ψ, hΨsym⟩)
        (IsAlgClosed.splits _)
      rw [hm'] at h
      exact h
    obtain ⟨r, hr⟩ := hmem
    have hr' : e ⟨Ψ, hΨsym⟩ = (r : ℂ) := by
      rw [← hr, algebraMap_int_eq]
      rfl
    -- Hence `ck^p - ckp = p · r`.
    have hkey : ((ck ^ p - ckp : ℤ) : ℂ) = ((p * r : ℤ) : ℂ) := by
      have h1 : e (S ^ p - T) = ((ck ^ p - ckp : ℤ) : ℂ) := by
        rw [map_sub, map_pow, heS, heT]
        push_cast
        ring
      have h2 : e (S ^ p - T) = ((p * r : ℤ) : ℂ) := by
        rw [hev, hr', zsmul_eq_mul]
        push_cast
        ring
      exact h1.symm.trans h2
    have hdiv : (p : ℤ) ∣ (ck ^ p - ckp) := ⟨r, Int.cast_injective hkey⟩
    -- Fermat: `ck^p ≡ ck (mod p)`; combine.
    have h1z : (ck : ZMod p) ^ p = (ck : ZMod p) := ZMod.pow_card (ck : ZMod p)
    have hcong' : ((ckp : ℤ) : ZMod p) = ((ck : ℤ) : ZMod p) := by
      have h0 : ((ck ^ p - ckp : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      push_cast at h0
      have h0' : (ck : ZMod p) ^ p = (ckp : ZMod p) := sub_eq_zero.mp h0
      rw [← h0', h1z]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (ckp - ck) p]
    push_cast
    rw [hcong']
    ring
  -- ### The size bound: `|ckp - ck| < p`
  have hbound : ‖(ckp : ℂ) - (ck : ℂ)‖ < (p : ℝ) := by
    have h := Work.BW.powSum_norm_sub_lt P hP p k hroot hbig
    rw [hckp', hck'] at h
    exact h
  have hd0 : ckp - ck = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hcong
    have h : ‖((ckp - ck : ℤ) : ℂ)‖ < (p : ℝ) := by
      rw [Int.cast_sub]; exact hbound
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    have h2 : (ckp - ck).natAbs < p := by exact_mod_cast h
    simpa using h2
  -- ### Conclusion
  refine ⟨ck, ?_, hck'⟩
  rw [show ckp = ck from sub_eq_zero.mp hd0] at hckp'
  exact hckp'

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_prime_house_condition -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `s ≥ 0`, `exp s - 1 ≤ s * exp s`. -/
lemma exp_sub_one_le_mul_exp (s : ℝ) (_hs : 0 ≤ s) :
    Real.exp s - 1 ≤ s * Real.exp s := by
  have h1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 1 - Real.exp (-s) ≤ s := by
    have := Real.add_one_le_exp (-s); linarith
  calc Real.exp s - 1 = Real.exp s * (1 - Real.exp (-s)) := by rw [mul_sub, mul_one, h1]
    _ ≤ Real.exp s * s := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg s)
    _ = s * Real.exp s := by ring

lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul (1:ℝ) 2
  rw [hsq]; nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

lemma exp_half_lt_two : Real.exp (1/2) < 2 := by
  have hsq : Real.exp (1/2)^2 = Real.exp 1 := by
    simpa using (Real.exp_nat_mul (1/2) 2).symm
  have hlt : Real.exp (1/2)^2 < 4 := by rw [hsq]; linarith [Real.exp_one_lt_three]
  have := Real.exp_pos (1/2); nlinarith [hlt, this]

/-- The function `t ↦ t*M - exp t` is increasing on `[1/2, 2]` when `9 ≤ M`. -/
lemma half_le_of_mem (M t : ℝ) (hM : 9 ≤ M) (h1 : 1/2 ≤ t) (h2 : t ≤ 2) :
    (1/2) * M - Real.exp (1/2) ≤ t * M - Real.exp t := by
  set s : ℝ := t - 1/2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have ht : t = 1/2 + s := by rw [hs]; ring
  have hexp : Real.exp t = Real.exp (1/2) * Real.exp s := by rw [ht, Real.exp_add]
  have hMs : Real.exp t < M := by
    have hle : Real.exp t ≤ Real.exp 2 := Real.exp_le_exp_of_le h2
    linarith [exp_two_lt_nine]
  have hkey := exp_sub_one_le_mul_exp s hs0
  have hstep : Real.exp t - Real.exp (1/2) ≤ s * M := by
    calc Real.exp t - Real.exp (1/2)
        = Real.exp (1/2) * (Real.exp s - 1) := by rw [hexp]; ring
      _ ≤ Real.exp (1/2) * (s * Real.exp s) :=
            mul_le_mul_of_nonneg_left hkey (Real.exp_nonneg (1/2))
      _ = s * Real.exp t := by rw [hexp]; ring
      _ ≤ s * M := mul_le_mul_of_nonneg_left hMs.le hs0
  nlinarith [hstep, ht]

/--
Given positive naturals `n ≤ D`, there is a prime `p` such that for every
`1 ≤ k ≤ n`, `n * exp(1/(9 D^2))^(k p) + n * exp(1/(9 D^2))^k < p`.
-/
theorem exists_prime_house_condition (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (hnD : n ≤ D) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (n : ℝ) * (Real.exp (1 / (9 * (D : ℝ) ^ 2))) ^ (k * p)
        + (n : ℝ) * (Real.exp (1 / (9 * (D : ℝ) ^ 2))) ^ k < (p : ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hnD' : (n:ℝ) ≤ D := by exact_mod_cast hnD
  set a : ℝ := 1 / (9 * (D:ℝ)^2) with ha
  set L : ℝ := (n:ℝ) / (9 * (D:ℝ)^2) with hL
  set p0 : ℝ := 9 * (D:ℝ)^2 / (n:ℝ) with hp0
  set X : ℝ := p0 / 2 with hX
  set m : ℕ := Nat.ceil X with hm
  -- p0 ≥ 9, hence X ≥ 1 and m ≥ 1
  have hp0_ge9 : 9 ≤ p0 := by
    rw [hp0, le_div_iff₀ hn0]
    have hnn : (n:ℝ) ≤ (D:ℝ)^2 := by nlinarith [hnD', hD1]
    nlinarith
  have hp0_pos : 0 < p0 := by linarith
  have hX_ge1 : (1:ℝ) ≤ X := by rw [hX]; linarith
  have hm_ge1 : (1:ℝ) ≤ (m:ℝ) := by rw [hm]; exact le_trans hX_ge1 (Nat.le_ceil X)
  have hm0 : m ≠ 0 := by
    have : (0:ℕ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hm_ge1
    omega
  -- Bertrand's postulate: a prime strictly above `m` and at most `2m`
  obtain ⟨p, hprime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  refine ⟨p, hprime, ?_⟩
  set M : ℝ := 9 * (D:ℝ)^2 / (n:ℝ)^2 with hM
  set u : ℝ := L * (p:ℝ) with hu
  -- `u = p/p0`
  have hu_eq : u = (p:ℝ) / p0 := by
    rw [hu, hL, hp0]; field_simp
  have hM9 : 9 ≤ M := by
    rw [hM, le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
    have : (n:ℝ)^2 ≤ (D:ℝ)^2 := by nlinarith [hnD', hn0]
    nlinarith
  -- bounds on `u`
  have hp_gt_halfp0 : p0 / 2 < (p:ℝ) := by
    have hmc := Nat.le_ceil X
    have : X < (p:ℝ) := lt_of_le_of_lt hmc (by exact_mod_cast hmp)
    rwa [hX] at this
  have hp_lt_2p0 : (p:ℝ) < 2 * p0 := by
    have hm_lt : (m:ℝ) < X + 1 := by
      rw [hm]; exact Nat.ceil_lt_add_one (by rw [hX]; linarith)
    have hp2 : (p:ℝ) ≤ 2 * (m:ℝ) := by exact_mod_cast hp2m
    calc (p:ℝ) ≤ 2*(m:ℝ) := hp2
      _ < 2*(X+1) := by linarith
      _ = p0 + 2 := by rw [hX]; ring
      _ ≤ 2*p0 := by linarith
  have hu_ge : 1/2 ≤ u := by
    rw [hu_eq, le_div_iff₀ hp0_pos]; linarith
  have hu_le : u ≤ 2 := by
    rw [hu_eq, div_le_iff₀ hp0_pos]; linarith [hp_lt_2p0.le]
  -- `L ≤ 1/2`, so `exp L < 2`
  have hLle : L ≤ 1/2 := by
    rw [hL, div_le_iff₀ (by positivity : (0:ℝ) < 9*(D:ℝ)^2)]
    nlinarith [hnD', hD1]
  have hExpL : Real.exp L < 2 := lt_of_le_of_lt (Real.exp_le_exp_of_le hLle) exp_half_lt_two
  -- core estimate  exp u + exp L < u * M
  have hF : (1/2) * M - Real.exp (1/2) ≤ u * M - Real.exp u :=
    half_le_of_mem M u hM9 hu_ge hu_le
  have hBig : (5/2:ℝ) < u * M - Real.exp u := by
    have hb : (5/2:ℝ) < (1/2)*M - Real.exp (1/2) := by linarith [hM9, exp_half_lt_two]
    linarith
  have hexpineq : Real.exp u + Real.exp L < u * M := by linarith
  have huM : u * M = (p:ℝ)/(n:ℝ) := by
    rw [hu_eq, hM, hp0]; field_simp
  have hexpineq' : Real.exp u + Real.exp L < (p:ℝ)/(n:ℝ) := by rw [← huM]; exact hexpineq
  have hfinal : (n:ℝ) * Real.exp u + (n:ℝ) * Real.exp L < (p:ℝ) := by
    have := mul_lt_mul_of_pos_left hexpineq' hn0
    rw [mul_add] at this
    rwa [mul_div_cancel₀ _ (ne_of_gt hn0)] at this
  -- transfer to arbitrary `k`
  intro k _hk_pos hk_le
  have hkn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk_le
  have hk1b : (Real.exp a)^(k*p) ≤ Real.exp u := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hu, hL, ha]
    push_cast
    have hpos : (0:ℝ) ≤ (p:ℝ) * (1/(9*(D:ℝ)^2)) := by positivity
    calc ((k:ℝ) * (p:ℝ)) * (1/(9*(D:ℝ)^2))
        = (k:ℝ) * ((p:ℝ) * (1/(9*(D:ℝ)^2))) := by ring
      _ ≤ (n:ℝ) * ((p:ℝ) * (1/(9*(D:ℝ)^2))) := mul_le_mul_of_nonneg_right hkn hpos
      _ = ((n:ℝ)/(9*(D:ℝ)^2)) * (p:ℝ) := by ring
  have hk2b : (Real.exp a)^k ≤ Real.exp L := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hL, ha]
    have hpos : (0:ℝ) ≤ 1/(9*(D:ℝ)^2) := by positivity
    calc (k:ℝ) * (1/(9*(D:ℝ)^2)) ≤ (n:ℝ) * (1/(9*(D:ℝ)^2)) :=
          mul_le_mul_of_nonneg_right hkn hpos
      _ = (n:ℝ)/(9*(D:ℝ)^2) := by ring
  calc (n:ℝ) * (Real.exp a)^(k*p) + (n:ℝ)*(Real.exp a)^k
      ≤ (n:ℝ) * Real.exp u + (n:ℝ) * Real.exp L := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hk1b (by positivity)
        · exact mul_le_mul_of_nonneg_left hk2b (by positivity)
    _ < (p:ℝ) := hfinal

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_pow_eq_one_of_multiset_map_pow_eq_self -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem exists_pow_eq_one_of_multiset_map_pow_eq_self {t : Multiset ℂ} {p : ℕ} (hp : 1 < p)
    (h : t.map (fun z => z ^ p) = t) {z : ℂ} (hz : z ∈ t) (hz0 : z ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  classical
  -- if an element lies in t then so does its p-th power
  have hclos : ∀ a ∈ t, a ^ p ∈ t := by
    intro a ha
    rw [← h]
    exact Multiset.mem_map.mpr ⟨a, ha, rfl⟩
  -- all iterates of the p-th power map applied to z remain in t
  have hmem : ∀ k : ℕ, z ^ (p ^ k) ∈ t := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have heq : z ^ (p ^ (k + 1)) = (z ^ (p ^ k)) ^ p := by
        rw [pow_succ, pow_mul]
      rw [heq]
      exact hclos _ ih
  -- finiteness: two distinct iterates coincide
  obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (t.card + 1)) (t := t.toFinset)
      (f := fun k => z ^ (p ^ k))
      (by rw [Finset.card_range]
          exact lt_of_le_of_lt (Multiset.toFinset_card_le t) (Nat.lt_succ_self t.card))
      (fun k _ => Multiset.mem_toFinset.mpr (hmem k))
  have hij : min x y < max x y := min_lt_max.mpr hxy
  have hfij : z ^ (p ^ min x y) = z ^ (p ^ max x y) := by
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact hf
    · rw [min_eq_right hle, max_eq_left hle]; exact hf.symm
  refine ⟨p ^ max x y - p ^ min x y, Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp hij), ?_⟩
  have hle : p ^ min x y ≤ p ^ max x y :=
    Nat.pow_le_pow_right (by omega) min_le_max
  have key : z ^ (p ^ max x y) = z ^ (p ^ min x y) * z ^ (p ^ max x y - p ^ min x y) := by
    rw [← pow_add]
    congr 1
    exact (Nat.add_sub_cancel' hle).symm
  have ha : z ^ (p ^ min x y) ≠ 0 := pow_ne_zero _ hz0
  have hmul : z ^ (p ^ min x y) * z ^ (p ^ max x y - p ^ min x y) =
      z ^ (p ^ min x y) * 1 := by
    rw [← key, mul_one]
    exact hfij.symm
  exact mul_left_cancel₀ ha hmul

end Work.BW

end

/- SOURCE: Submission.Work.BW.isOfFinOrder_of_forall_abs_log_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The quantitative Kronecker lemma for a small house

If `β ≠ 0` is an algebraic integer in a number field `K` all of whose archimedean conjugates
satisfy `|log ‖σ β‖| ≤ 1/(9 [K : ℚ]²)`, then `β` is a root of unity.

The proof is the elementary "Frobenius" argument.  Let `P = minpoly ℤ β` have degree `n ≤ d`,
let `z ↦ z ^ p` act on the multiset of complex roots of `P` (`p` a prime chosen so that
`n H^{kp} + n H^k < p` for every `k ≤ n`, `H = exp (1/(9d²))` the house bound).  Then the
`kp`-th power sum of the roots equals the `k`-th one, so Newton's identities (Mathlib:
`Work.BW.powSum_eq_of_small_house` + `Work.BW.multiset_eq_of_powSum_eq`) show that the multiset
of roots is invariant under `z ↦ z ^ p`; hence every root is a root of unity.  Applying this to
`σ β` for an embedding `σ` and pulling back along the injective `σ` gives the claim.
-/

namespace Work.BW

open Polynomial

section Helpers

variable {K : Type*} [Field K] [NumberField K]

/-- The `ℤ`-minimal polynomial and the `ℚ`-minimal polynomial of `β` have the same image in
`ℂ[X]`. -/
private lemma bwLocal970_map_minpoly_int_eq_map_minpoly_rat (β : K) (hint : IsIntegral ℤ β) :
    (minpoly ℤ β).map (Int.castRingHom ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
  have hQ : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [hQ, Polynomial.map_map]
  congr 1

/-- Membership of a complex number in the root multiset of the `ℤ`-minimal polynomial of `β` is
the same as being a root of the `ℚ`-minimal polynomial. -/
private lemma bwLocal970_isRoot_map_minpoly_int_iff (β : K) (hint : IsIntegral ℤ β) (z : ℂ) :
    ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z ↔
      (Polynomial.aeval z) (minpoly ℚ β) = 0 := by
  rw [bwLocal970_map_minpoly_int_eq_map_minpoly_rat β hint, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def]

/-- `σ β` is a root of the image of the `ℤ`-minimal polynomial for every embedding
`σ : K →+* ℂ`. -/
private lemma bwLocal970_isRoot_map_minpoly_int_of_embedding (β : K) (hint : IsIntegral ℤ β)
    (σ : K →+* ℂ) :
    ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot (σ β) := by
  rw [bwLocal970_isRoot_map_minpoly_int_iff β hint]
  have hmem : σ β ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β]
    exact ⟨σ, rfl⟩
  exact (Polynomial.mem_rootSet.mp hmem).2

/-- Every complex root of the image of the `ℤ`-minimal polynomial of `β` is `σ β` for some
embedding `σ`. -/
private lemma bwLocal970_exists_embedding_of_isRoot_map_minpoly_int (β : K) (hint : IsIntegral ℤ β) {z : ℂ}
    (hz : ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z) : ∃ σ : K →+* ℂ, σ β = z := by
  have haz : (Polynomial.aeval z) (minpoly ℚ β) = 0 :=
    (bwLocal970_isRoot_map_minpoly_int_iff β hint z).mp hz
  have hintQ : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hmem : z ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨(minpoly.monic hintQ).ne_zero, haz⟩
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β] at hmem
  exact hmem

/-- The degree of the `ℤ`-minimal polynomial is at most the degree of the number field. -/
private lemma bwLocal970_natDegree_minpoly_int_le_finrank (β : K) (hint : IsIntegral ℤ β) :
    (minpoly ℤ β).natDegree ≤ Module.finrank ℚ K := by
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (S := K) ℚ hint
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int (minpoly ℤ β),
    ← h]
  exact minpoly.natDegree_le β

end Helpers

/-- Finiteness of order is detected by an injective ring homomorphism. -/
private lemma bwLocal970_isOfFinOrder_of_isOfFinOrder_map {K : Type*} [Field K] (σ : K →+* ℂ) {x : K}
    (h : IsOfFinOrder (σ x)) : IsOfFinOrder x := by
  obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm0, σ.injective (by rw [map_pow, hm, map_one])⟩

theorem isOfFinOrder_of_forall_abs_log_le {K : Type*} [Field K] [NumberField K] (β : K)
    (hβ : β ≠ 0) (hint : IsIntegral ℤ β)
    (hlog : ∀ σ : K →+* ℂ,
      |Real.log ‖σ β‖| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2)) :
    IsOfFinOrder β := by
  classical
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (K →+* ℂ))
  -- Notation for the degree `n` of `minpoly ℤ β` and the field degree `D`.
  set n : ℕ := (minpoly ℤ β).natDegree with hn_def
  have hn : (minpoly ℤ β).natDegree = n := hn_def.symm
  have hnpos : 0 < n := minpoly.natDegree_pos hint
  set D : ℕ := Module.finrank ℚ K with hD_def
  have hDcast : (D : ℝ) = (Module.finrank ℚ K : ℝ) := by rw [hD_def]
  have hDpos : 0 < D := by rw [hD_def]; exact Module.finrank_pos
  have hnD : n ≤ D := bwLocal970_natDegree_minpoly_int_le_finrank β hint
  -- The house bound `H = exp (1/(9D²))`.
  set ε : ℝ := 1 / (9 * (D : ℝ) ^ 2) with hε_def
  have hε : ε = 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by rw [hε_def, hDcast]
  set H : ℝ := Real.exp ε with hH_def
  -- Every complex root of `P = minpoly ℤ β` has norm at most `H`.
  have hroot : ∀ z : ℂ, ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ H := by
    intro z hz
    obtain ⟨σ, rfl⟩ := bwLocal970_exists_embedding_of_isRoot_map_minpoly_int β hint hz
    have hne : σ β ≠ 0 := fun h => hβ (σ.injective (by rw [h, map_zero]))
    have hle : Real.log ‖σ β‖ ≤ ε := by
      have h := (abs_le.mp (hlog σ)).2
      rwa [hε] at h
    rw [hH_def]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp hle
  -- The auxiliary prime.
  obtain ⟨p, hpprime, hpc⟩ := exists_prime_house_condition D n hDpos hnpos hnD
  have hp1 : 1 < p := hpprime.one_lt
  -- Power sums of the roots agree at `k` and `k * p` for all `k ≤ n`.
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ (k * p))).sum =
        (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k)).sum := by
    intro k hk1 hkn
    have hbig : ((minpoly ℤ β).natDegree : ℝ) * H ^ (k * p)
        + ((minpoly ℤ β).natDegree : ℝ) * H ^ k < (p : ℝ) := by
      rw [hn, hH_def, hε_def]
      exact hpc k hk1 hkn
    obtain ⟨c, hc1, hc2⟩ :=
      powSum_eq_of_small_house (minpoly ℤ β) (minpoly.monic hint) p hpprime k (H := H) hroot hbig
    rw [hc1, hc2]
  -- Hence the multiset of roots is invariant under `z ↦ z ^ p`.
  have hinv : (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ p)) =
      ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots := by
    have hcard : (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.card) = n := by
      rw [IsAlgClosed.card_roots_map_eq_natDegree_of_injective (minpoly ℤ β)
        (RingHom.injective_int (Int.castRingHom ℂ)), hn]
    apply multiset_eq_of_powSum_eq (t := ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots)
    · simp
    · intro m hm1 hmcard
      have hmn : m ≤ n := by
        rw [Multiset.card_map] at hmcard
        rwa [hcard] at hmcard
      rw [Multiset.map_map]
      have h := hpow m hm1 hmn
      simpa only [Function.comp_apply, pow_mul, Nat.mul_comm] using h
  -- `σ₀ β` is a root of `minpoly ℤ β`, hence a root of unity; pull back along `σ₀`.
  have hmem : σ₀ β ∈ ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots ((minpoly.monic hint).map (Int.castRingHom ℂ)).ne_zero).mpr
      (bwLocal970_isRoot_map_minpoly_int_of_embedding β hint σ₀)
  have hne : σ₀ β ≠ 0 := fun h => hβ (σ₀.injective (by rw [h, map_zero]))
  obtain ⟨m, hm0, hm⟩ := exists_pow_eq_one_of_multiset_map_pow_eq_self hp1 hinv hmem hne
  exact bwLocal970_isOfFinOrder_of_isOfFinOrder_map σ₀
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, hm⟩)

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_prod_zpow_deviation_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Deviation form of the subadditivity bound for `logHeight₁` over a product with integer
exponents.  If the exponents `t k * s i - s k * t i` deviate from zero only by a multiple of
`|t k|` controlled by the coefficients `c j`, the height of the resulting product is bounded
by `|t k|` times the corresponding weighted sum of the heights of the factors. -/
theorem logHeight_prod_zpow_deviation_le {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin m → K) (t s : Fin m → ℤ) (k : Fin m) (c : Fin m → ℝ)
    (hdev : ∀ j : Fin m, j ≠ k →
      |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)| ≤ |((t k : ℤ) : ℝ)| * c j) :
    Height.logHeight₁ (∏ i, α i ^ (t k * s i - s k * t i : ℤ)) ≤
      |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j) := by
  refine (logHeight_prod_zpow_le α (fun i => t k * s i - s k * t i)).trans ?_
  have hk : ((t k * s k - s k * t k).natAbs : ℝ) * Height.logHeight₁ (α k) = 0 := by
    have : t k * s k - s k * t k = 0 := by ring
    rw [this]; simp
  calc ∑ i, ((t k * s i - s k * t i).natAbs : ℝ) * Height.logHeight₁ (α i)
      = ∑ j ∈ Finset.univ.erase k,
          ((t k * s j - s k * t j).natAbs : ℝ) * Height.logHeight₁ (α j) :=
        (Finset.sum_erase (s := Finset.univ) (a := k) hk).symm
    _ ≤ ∑ j ∈ Finset.univ.erase k, (|((t k : ℤ) : ℝ)| * c j) * Height.logHeight₁ (α j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
        apply mul_le_mul_of_nonneg_right _ (Height.zero_le_logHeight₁ (α j))
        have hcast : ((t k * s j - s k * t j : ℤ) : ℝ)
            = ((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ) := by
          push_cast; ring
        rw [Nat.cast_natAbs, Int.cast_abs, hcast]
        exact hdev j hjne
    _ = |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.wsb_isOfFinOrder_prod_of_deviation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-!
# The "deviation" step of Waldschmidt's Lemma 4.1

`Work.BW.wsb_isOfFinOrder_prod_of_deviation`: given a non-trivial integer relation
`∑ᵢ tᵢ ℓᵢ = 0` between determinations `ℓᵢ` of the logarithms of `φ (αᵢ)`, together with a vector
`s` whose "deviation" from a multiple of `t` is bounded by `|t_k| · cⱼ` and an archimedean
bound `∑_{j ≠ k} cⱼ h(αⱼ) ≤ 1/(9 d²)`, the product `∏ᵢ αᵢ^{sᵢ}` is a root of unity.

The proof has three steps.

* **The relation `∏ᵢ αᵢ^{tᵢ} = 1`.**  Since `exp (∑ᵢ tᵢ ℓᵢ) = ∏ᵢ φ(αᵢ)^{tᵢ} = φ (∏ᵢ αᵢ^{tᵢ})`
  and `∑ᵢ tᵢ ℓᵢ = 0`, the ring hom `φ` (injective, `K` being a field) forces the relation.

* **The perturbed product.**  Writing `uⱼ := t_k sⱼ - s_k tⱼ`, the relation gives
  `β^{t_k} = ∏ⱼ αⱼ^{uⱼ}` for `β := ∏ᵢ αᵢ^{sᵢ}`, and `u_k = 0`, so `β^{t_k}` is a product over
  the `αⱼ`, `j ≠ k`, with exponents `|uⱼ| ≤ |t_k| cⱼ`.
  By subadditivity of the height and the (finite, resp. archimedean) bounds
  `|log |x|_w| ≤ h(x)` this gives, at *every* place `w` of `K`,
  `|t_k| · |log |β|_w| ≤ h(β^{t_k}) ≤ |t_k| · ∑_{j ≠ k} cⱼ h(αⱼ) ≤ |t_k| · 1/(9 d²)`,
  hence `|log |β|_w| ≤ 1/(9 d²)`.

* **Root of unity.**  In particular every finite place value of `β` is `1` (as `1/9 < log 2`),
  so `β ∈ 𝓞_K` is an algebraic integer, and every embedding of `K` gives a conjugate of `β` of
  modulus within `e^{1/(9d²)}` of `1`.  The Frobenius/power-sum criterion for the house of a
  monic integer polynomial (`Work.BW.isOfFinOrder_of_forall_abs_log_le`) then shows that `β` is
  a root of unity.
-/

section Aux

/-- If `ℓ i` is a determination of `log (φ (α i))` and the integer relation `∑ i, t i * ℓ i = 0`
holds, then `∏ i, α i ^ (t i) = 1`.  (Injectivity of `φ`, applied to
`exp (∑ i, t i * ℓ i) = φ (∏ i, α i ^ (t i))`.) -/
lemma wsb_prod_zpow_eq_one_of_exp_sum_eq_zero {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ) (t : Fin m → ℤ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (ht : ∑ i, (t i : ℂ) * ℓ i = 0) :
    ∏ i, α i ^ (t i : ℤ) = 1 := by
  apply φ.injective
  rw [map_one, ← Complex.exp_zero, ← ht, Complex.exp_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]

/-- The perturbed product identity: if `∏ i, α i ^ (t i) = 1`, then for every `k`
`(∏ i, α i ^ (s i)) ^ (t k) = ∏ i, α i ^ (t k * s i - s k * t i)`. -/
lemma wsb_pow_prod_zpow_eq {K : Type*} [Field K] {m : ℕ} (α : Fin m → K)
    (hα : ∀ i, α i ≠ 0) (t s : Fin m → ℤ) (k : Fin m)
    (h1 : ∏ i, α i ^ (t i : ℤ) = 1) :
    (∏ i, α i ^ (s i : ℤ)) ^ (t k : ℤ) = ∏ i, α i ^ (t k * s i - s k * t i : ℤ) := by
  have hL : (∏ i, α i ^ (s i : ℤ)) ^ (t k : ℤ) = ∏ i, α i ^ (s i * t k : ℤ) := by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => (zpow_mul (α i) (s i) (t k)).symm
  have hR : ∏ i, α i ^ (t k * s i - s k * t i : ℤ) = ∏ i, α i ^ (s i * t k : ℤ) := by
    have hpoint : ∀ i : Fin m, α i ^ (t k * s i - s k * t i : ℤ)
        = α i ^ (s i * t k : ℤ) * (α i ^ (t i * s k : ℤ))⁻¹ := by
      intro i
      rw [show (t k * s i - s k * t i : ℤ) = s i * t k + -(t i * s k) by ring,
        zpow_add₀ (hα i), zpow_neg]
    rw [Finset.prod_congr rfl (fun i _ => hpoint i), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    have h2 : ∏ i, α i ^ (t i * s k : ℤ) = 1 := by
      rw [Finset.prod_congr rfl (fun i _ => zpow_mul (α i) (t i) (s k)),
        Finset.prod_zpow, h1]
      simp
    rw [h2, inv_one, mul_one]
  rw [hL, hR]

/-- `1/9 < log 2` (the threshold of Kronecker's theorem used below). -/
lemma one_div_nine_lt_log_two : (1 : ℝ) / 9 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

end Aux


theorem wsb_isOfFinOrder_prod_of_deviation {K : Type*} [Field K] [NumberField K] {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (t : Fin m → ℤ) (k : Fin m) (htk : t k ≠ 0) (ht : ∑ i, (t i : ℂ) * ℓ i = 0) (s : Fin m → ℤ) (c : Fin m → ℝ) (hdev : ∀ j : Fin m, j ≠ k → |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)| ≤ |((t k : ℤ) : ℝ)| * c j) (harch : (∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j)) ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2)) : IsOfFinOrder (∏ i, α i ^ (s i : ℤ)) := by
  classical
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have h := Module.finrank_pos (R := ℚ) (M := K)
    exact_mod_cast h
  have htkabs : 0 < |((t k : ℤ) : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]; exact htk
  set β : K := ∏ i, α i ^ (s i : ℤ) with hβdef
  have hβne : β ≠ 0 := by
    rw [hβdef]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hα i)
  have ht_one : ∏ i, α i ^ (t i : ℤ) = 1 :=
    wsb_prod_zpow_eq_one_of_exp_sum_eq_zero φ α ℓ t hℓ ht
  set γ : K := ∏ i, α i ^ (t k * s i - s k * t i : ℤ) with hγdef
  have hγeq : β ^ (t k : ℤ) = γ := by
    rw [hβdef, hγdef]
    exact wsb_pow_prod_zpow_eq α hα t s k ht_one
  set R : ℝ := ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j) with hRdef
  have hRle : R ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    rw [hRdef]; exact harch
  have hheight : Height.logHeight₁ γ ≤ |((t k : ℤ) : ℝ)| * R := by
    rw [hγdef, hRdef]
    exact logHeight_prod_zpow_deviation_le α t s k c hdev
  have hinf : ∀ σ : K →+* ℂ,
      |Real.log ‖σ β‖| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    intro σ
    have hγlog : Real.log ‖σ γ‖ = (t k : ℝ) * Real.log ‖σ β‖ := by
      rw [← hγeq, map_zpow₀, norm_zpow, Real.log_zpow]
    have hb : |Real.log ‖σ γ‖| ≤ Height.logHeight₁ γ := by
      have h := abs_log_le_of_infinite γ (NumberField.InfinitePlace.mk σ)
      simpa using h
    rw [hγlog, abs_mul] at hb
    have h2 : |((t k : ℤ) : ℝ)| * |Real.log ‖σ β‖|
        ≤ |((t k : ℤ) : ℝ)| * R := le_trans hb hheight
    have h3 : |Real.log ‖σ β‖| ≤ R := (mul_le_mul_iff_of_pos_left htkabs).mp h2
    linarith [h3, hRle]
  have hfin : ∀ v : NumberField.FinitePlace K,
      |Real.log (v β)| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    intro v
    have hγlog : Real.log (v γ) = (t k : ℝ) * Real.log (v β) := by
      rw [← hγeq, map_zpow₀, Real.log_zpow]
    have hb : |Real.log (v γ)| ≤ Height.logHeight₁ γ := abs_log_le_of_finite γ v
    rw [hγlog, abs_mul] at hb
    have h2 : |((t k : ℤ) : ℝ)| * |Real.log (v β)| ≤ |((t k : ℤ) : ℝ)| * R :=
      le_trans hb hheight
    have h3 : |Real.log (v β)| ≤ R := (mul_le_mul_iff_of_pos_left htkabs).mp h2
    linarith [h3, hRle]
  have hv_one : ∀ v : NumberField.FinitePlace K, v β = 1 := by
    intro v
    refine finitePlace_eq_one_of_abs_log_lt_log_two v hβne ?_
    have h1 : 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) ≤ (1 : ℝ) / 9 := by
      have h9 : (9 : ℝ) ≤ 9 * (Module.finrank ℚ K : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) h9
    linarith [hfin v, h1, one_div_nine_lt_log_two]
  have hint : IsIntegral ℤ β :=
    isIntegral_of_forall_finitePlace_le_one β fun v => by simp [hv_one v]
  have hmain := isOfFinOrder_of_forall_abs_log_le β hβne hint hinf
  rwa [hβdef] at hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.totient_sq_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a prime `p`, the single-prime factor `p * (1 - 1/p)^2 = (p-1)^2/p` is at least `1/2`,
with equality exactly when `p = 2`. -/
private lemma bwLocal973_prime_factor_ge_half (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) / 2 ≤ (p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2 := by
  rcases eq_or_ne p 2 with h | h
  · subst h; norm_num
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    have hpR : (0 : ℝ) < (p : ℝ) := by linarith
    have hid : (p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) := by
      field_simp
    rw [hid, le_div_iff₀ hpR]
    nlinarith [hp3, sq_nonneg ((p : ℝ) - 3)]

/-- For a finset `s` of primes, `∏_{p ∈ s} p (1 - 1/p)^2 ≥ 1/2`: every factor is `≥ 1` except the
factor at `p = 2`, which is exactly `1/2`, and at most one element of `s` equals `2`. -/
private lemma bwLocal973_prod_factor_ge_half (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ s, ((p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2) := by
  have key : ∀ p ∈ s, p ≠ 2 → (1 : ℝ) ≤ (p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2 := by
    intro p hp hpne
    have hpp : p.Prime := hs p hp
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    have hpR : (0 : ℝ) < (p : ℝ) := by linarith
    have hid : (p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) := by
      field_simp
    rw [hid, le_div_iff₀ hpR]
    nlinarith [hp3, sq_nonneg ((p : ℝ) - 3)]
  by_cases h2 : 2 ∈ s
  · rw [← Finset.mul_prod_erase s (fun p => (p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2) h2]
    have hf2 : (((2 : ℕ) : ℝ) * (1 - (((2 : ℕ) : ℝ))⁻¹) ^ 2) = (1 : ℝ) / 2 := by norm_num
    rw [hf2]
    have hone : (1 : ℝ) ≤ ∏ p ∈ s.erase 2, ((p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2) := by
      apply Finset.one_le_prod
      intro p hp
      exact key p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    nlinarith [hone]
  · have hone : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) * (1 - (p : ℝ)⁻¹) ^ 2) := by
      apply Finset.one_le_prod
      intro p hp
      exact key p hp (by rintro rfl; exact h2 hp)
    linarith

/-- The sharp elementary lower bound for Euler's totient: `φ(n) ≥ √(n/2)`, in squared form
`n ≤ 2 φ(n)²`. Equality holds at `n = 2`. -/
theorem totient_sq_ge (n : ℕ) (hn : 0 < n) : (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
  -- Euler's product formula, pushed from ℚ to ℝ.
  have hφ : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors n
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] at h'
    exact h'
  set F : ℝ := ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) with hF
  have hrad_pos : 0 < (∏ p ∈ n.primeFactors, (p : ℝ)) :=
    Finset.prod_pos (fun p hp => by
      have := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast this.pos)
  have hrad_le : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    calc (∏ p ∈ n.primeFactors, (p : ℝ)) = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
      _ ≤ (n : ℝ) := by exact_mod_cast hle
  have hprod : (1 : ℝ) / 2 ≤ (∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2 := by
    rw [hF, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact bwLocal973_prod_factor_ge_half n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkey : (1 : ℝ) / 2 ≤ (n : ℝ) * F ^ 2 := by
    have hdiv : 1 ≤ (n : ℝ) / (∏ p ∈ n.primeFactors, (p : ℝ)) :=
      (one_le_div hrad_pos).mpr hrad_le
    have hC : 0 ≤ (∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2 :=
      mul_nonneg (le_of_lt hrad_pos) (sq_nonneg F)
    have hstep : (∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2
        ≤ ((n : ℝ) / (∏ p ∈ n.primeFactors, (p : ℝ)))
            * ((∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right hdiv hC
    have hstep2 : ((n : ℝ) / (∏ p ∈ n.primeFactors, (p : ℝ)))
          * ((∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2) = (n : ℝ) * F ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ (n : ℝ) hrad_pos.ne']
    calc (1 : ℝ) / 2 ≤ (∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2 := hprod
      _ ≤ ((n : ℝ) / (∏ p ∈ n.primeFactors, (p : ℝ)))
            * ((∏ p ∈ n.primeFactors, (p : ℝ)) * F ^ 2) := hstep
      _ = (n : ℝ) * F ^ 2 := hstep2
  rw [hφ]
  have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) * F ^ 2) := by linarith
  have h2 : (n : ℝ) ≤ (n : ℝ) * (2 * ((n : ℝ) * F ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hnR)
    simpa using this
  calc (n : ℝ) ≤ (n : ℝ) * (2 * ((n : ℝ) * F ^ 2)) := h2
    _ = 2 * ((n : ℝ) * F) ^ 2 := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.orderOf_le_four_mul_finrank_sq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A root of unity in a number field `K` has order at most `4 [K : ℚ]²`.

Indeed, if `β` has finite order `k` then `β` is a primitive `k`-th root of unity, so
`minpoly ℚ β = cyclotomic k ℚ` has degree `Nat.totient k = [ℚ(β) : ℚ] ≤ [K : ℚ]`.
Combined with the elementary bound `k ≤ 2 · totient k²` (`Work.BW.totient_sq_ge`) this gives
`k ≤ 2 [K : ℚ]² ≤ 4 [K : ℚ]²`. -/
theorem orderOf_le_four_mul_finrank_sq {K : Type*} [Field K] [NumberField K] (β : K) (h : IsOfFinOrder β) : orderOf β ≤ 4 * (Module.finrank ℚ K) ^ 2 := by
  classical
  have hq : 0 < orderOf β := h.orderOf_pos
  -- `β` is a primitive `orderOf β`-th root of unity.
  have hprim : IsPrimitiveRoot β (orderOf β) :=
    ⟨pow_orderOf_eq_one β, fun l hl => orderOf_dvd_iff_pow_eq_one.mpr hl⟩
  -- Its minimal polynomial over `ℚ` is the cyclotomic polynomial, of degree `totient (orderOf β)`.
  have hmin : minpoly ℚ β = Polynomial.cyclotomic (orderOf β) ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hprim hq).symm
  -- `totient (orderOf β) = [ℚ(β) : ℚ] ≤ [K : ℚ]`.
  have htot : Nat.totient (orderOf β) ≤ Module.finrank ℚ K := by
    rw [← Polynomial.natDegree_cyclotomic (orderOf β) ℚ, ← hmin]
    exact minpoly.natDegree_le β
  have htotR : (Nat.totient (orderOf β) : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast htot
  -- The elementary lower bound for the totient.
  have hsq : (orderOf β : ℝ) ≤ 2 * (Nat.totient (orderOf β) : ℝ) ^ 2 :=
    Work.BW.totient_sq_ge (orderOf β) hq
  have hmain : (orderOf β : ℝ) ≤ 4 * (Module.finrank ℚ K : ℝ) ^ 2 := by
    calc (orderOf β : ℝ) ≤ 2 * (Nat.totient (orderOf β) : ℝ) ^ 2 := hsq
      _ ≤ 2 * (Module.finrank ℚ K : ℝ) ^ 2 := by
          have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htotR 2
          linarith
      _ ≤ 4 * (Module.finrank ℚ K : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (Module.finrank ℚ K : ℝ)]
  have hm : ((orderOf β : ℕ) : ℝ) ≤ ((4 * (Module.finrank ℚ K) ^ 2 : ℕ) : ℝ) := by
    calc ((orderOf β : ℕ) : ℝ) ≤ 4 * ((Module.finrank ℚ K : ℕ) : ℝ) ^ 2 := hmain
      _ = ((4 * (Module.finrank ℚ K) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact Nat.cast_le.mp hm

end Work.BW

end

/- SOURCE: Submission.Work.BW.waldschmidt_relation_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- Product monotonicity for nonnegative real functions on a finset. -/
theorem wsb_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h1 : f a ≤ g a := h a (Finset.mem_insert_self a s)
      have h2 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h1 h2 hfs (le_trans hfa h1)

/-! ## The perturbation identity for the log-form -/

/-- If `∑ i, (t i : ℂ) * ℓ i = 0` then for every `s`
`t k * (∑ i, (s i : ℂ) * ℓ i) = ∑_{j ≠ k} ((t k * s j − s k * t j : ℤ) : ℂ) * ℓ j`. -/
theorem theta_perturbation {m : ℕ} (ℓ : Fin m → ℂ) (t s : Fin m → ℤ) (k : Fin m)
    (ht : ∑ i, (t i : ℂ) * ℓ i = 0) :
    (t k : ℂ) * (∑ i, (s i : ℂ) * ℓ i)
      = ∑ j ∈ Finset.univ.erase k, ((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j := by
  have hA : (t k : ℂ) * (∑ i, (s i : ℂ) * ℓ i)
      = ∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hB : (s k : ℂ) * (∑ i, (t i : ℂ) * ℓ i)
      = ∑ i, ((s k * t i : ℤ) : ℂ) * ℓ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hC : (∑ i, ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i)
      = (∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i)
        - (∑ i, ((s k * t i : ℤ) : ℂ) * ℓ i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hD : (∑ i, ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i)
      = ∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i := by
    rw [hC, ← hB, ht, mul_zero, sub_zero]
  rw [hA, ← hD]
  rw [← Finset.sum_erase_add Finset.univ
        (fun i => ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i) (Finset.mem_univ k)]
  have hk : ((t k * s k - s k * t k : ℤ) : ℂ) * ℓ k = 0 := by
    have : t k * s k - s k * t k = (0:ℤ) := by ring
    rw [this]; simp
  rw [hk, add_zero]

/-- Norm form of `theta_perturbation`: the deviation bounds on `t k * s j - s k * t j` bound
`‖∑ i, (s i : ℂ) * ℓ i‖` by `∑_{j ≠ k} c j * ‖ℓ j‖`. -/
theorem norm_thetaC_le {m : ℕ} (ℓ : Fin m → ℂ) (t s : Fin m → ℤ) (k : Fin m) (c : Fin m → ℝ)
    (ht : ∑ i, (t i : ℂ) * ℓ i = 0) (htk : t k ≠ 0)
    (hdev : ∀ j : Fin m, j ≠ k →
      |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)|
        ≤ |((t k : ℤ) : ℝ)| * c j) :
    ‖∑ i, (s i : ℂ) * ℓ i‖ ≤ ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
  have h1 := theta_perturbation ℓ t s k ht
  have htkn : (0:ℝ) < |((t k : ℤ) : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]; exact htk
  have hstep : |((t k : ℤ) : ℝ)| * ‖∑ i, (s i : ℂ) * ℓ i‖
      = ‖((t k : ℤ) : ℂ) * (∑ i, (s i : ℂ) * ℓ i)‖ := by
    rw [norm_mul, Complex.norm_intCast]
  have hbound : |((t k : ℤ) : ℝ)| * ‖∑ i, (s i : ℂ) * ℓ i‖
      ≤ |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
    rw [hstep, h1]
    calc ‖∑ j ∈ Finset.univ.erase k, ((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j‖
        ≤ ∑ j ∈ Finset.univ.erase k, ‖((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase k, |(((t k * s j - s k * t j : ℤ)) : ℝ)| * ‖ℓ j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_intCast]
      _ ≤ ∑ j ∈ Finset.univ.erase k, |((t k : ℤ) : ℝ)| * (c j * ‖ℓ j‖) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hc_nn : 0 ≤ c j :=
            (mul_nonneg_iff_of_pos_left htkn).mp (le_trans (abs_nonneg _) (hdev j hjne))
          have h3 : |(((t k * s j - s k * t j : ℤ)) : ℝ)| ≤ |((t k : ℤ) : ℝ)| * c j := by
            have h := hdev j hjne
            push_cast
            exact h
          calc |(((t k * s j - s k * t j : ℤ)) : ℝ)| * ‖ℓ j‖
              ≤ (|((t k : ℤ) : ℝ)| * c j) * ‖ℓ j‖ :=
                mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
            _ = |((t k : ℤ) : ℝ)| * (c j * ‖ℓ j‖) := by ring
      _ = |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
          rw [Finset.mul_sum]
  exact le_of_mul_le_mul_left hbound htkn

/-! ## Waldschmidt, Acta Arith. 37 (1980), Lemma 4.1

**Setup.**  `d = [K : ℚ]`, `V j = hmod (α j) (ℓ j)`, `θ y = ∑ i, (y i : ℂ) * ℓ i`.
`hmin` makes `R := {y : Fin M → ℤ | θ y = 0}` free of rank one
(`Work.BW.exists_generator_ker_theta`); `hdep` makes it nonzero.

**Step 1 (Minkowski).**  Fix `k`.  With `c i := V`-dependent positive reals satisfying
`∏ i, c i ≥ 1`, `Work.BW.minkowski_relation_vector_le` produces `s ≠ 0` with
`|s k| ≤ c k` and `|t k * s j − s k * t j| ≤ |t k| * c j` (`j ≠ k`).

**Step 2 (p-adic) and Step 3 (archimedean).**  `∏ i, α i ^ (t i) = 1` (from `θ t = 0` and
injectivity of `φ`), so for every finite place `v`
`t k * log (v β) = ∑_{j ≠ k} (t k s j − s k t j) log (v α j)`, and similarly for every embedding;
with `∑_{j ≠ k} c j * logHeight₁ (α j) ≤ 1/(9 d²)` this makes `β := ∏ i, α i ^ (s i)` a unit of
`𝓞 K` (hence integral) whose conjugates all have `|log ‖·‖| ≤ 1/(9 d²)`, so `β` is a root of
unity (`Work.BW.isOfFinOrder_prod_of_deviation`).

**Step 4 (imaginary part).**  `β` has order `q ≤ 4 d²`; the same deviation bounds give
`‖θ s‖ ≤ π/(4 d²)`, so `‖θ s‖ * q ≤ π < 2π` while `q * θ s ∈ 2π i ℤ`; hence `θ s = 0`.

**Step 5.**  `s ∈ R = ℤ * t`, say `s = a * t` with `a ≠ 0`, so `|t k| ≤ |s k| ≤ c k`.
The arithmetical choice `c i := (9 (M-1) d³ V i)⁻¹` (`i ≠ k`) and
`c k := ∏_{j ≠ k} (c j)⁻¹` has `∏ i, c i = 1` and `c k ≤ (9 (M-1) d³)^(M-1) ∏_{j ≠ k} V j`.
-/

/-- **Waldschmidt, Acta Arith. 37 (1980), Lemma 4.1** (per-coordinate form, as printed: the
paper bounds each `|t_k|` separately — "the idea of bounding each `|t_k|` rather than `max |t_k|`
is due to Maurice Mignotte" — with the product `V_1…V_m/V_k` over the *other* logarithms), quoted
by Baker–Wüstholz (Crelle 442 (1993)) §6.  Here `V_j` is the modified height `hmod (α j) (ℓ j)`,
which keeps the `‖ℓ j‖/d` term: without it the statement fails for non-principal branches
(e.g. `K = ℚ`, `m = 2`, `α i = 1`, `ℓ = (2000πi, 1998πi)` has primitive relation `(999,-1000)`),
so the `‖ℓ‖/d` term is part of the statement.  Route: Minkowski's linear forms theorem
(`Work.BW.minkowski_linear_forms`), the ideal factorization `α 𝓞_K = ∏ 𝔭^{e_𝔭}` with
`|e_𝔭| ≤ log |N(α den α)| / log 2`, and the Lehmer/Blanksby–Montgomery bound
(`Work.BW.logHeight_one_gt_of_not_torsion`); see Waldschmidt's proof of Lemma 4.1. -/
theorem waldschmidt_relation_bound {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (φ : K →+* ℂ) (α : Fin M → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin M → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin M // j ≠ i} => ℓ j)) :
    ∃ t : Fin M → ℤ, t ≠ 0 ∧ (∑ i, (t i : ℂ) * ℓ i) = 0 ∧
      ∀ k : Fin M, |((t k : ℤ) : ℝ)| ≤
        (9 * ((M : ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (M - 1) *
          ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
  classical
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · -- `M = 0`: `hdep` is false
      exact absurd (by
        rw [linearIndependent_iff']
        intro s g hs i hi
        exact Fin.elim0 i) hdep
    · -- `M = 1`: a single dependent logarithm vanishes
      have hℓ0 : ℓ 0 = 0 := by
        by_contra hne
        apply hdep
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fintype.sum_unique] at hg
        have hg0 : g 0 = 0 := by
          rcases smul_eq_zero.mp hg with h | h
          · exact h
          · exact absurd h hne
        intro i
        rw [Subsingleton.elim i 0]
        exact hg0
      refine ⟨fun _ => 1, ?_, ?_, ?_⟩
      · intro h
        exact one_ne_zero (congr_fun h 0)
      · rw [Fintype.sum_unique]
        simp [hℓ0]
      · intro k
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        have hprod : ∏ j ∈ Finset.univ.erase (0 : Fin 1), hmod (α j) (ℓ j) = 1 :=
          Finset.prod_eq_one fun j hj => absurd (Subsingleton.elim j 0) (Finset.mem_erase.mp hj).1
        rw [hprod, mul_one]
        simp
  · -- main case `M ≥ 2`
    obtain ⟨tgen, htne, htθ, hgen⟩ := wsb_exists_generator_ker ℓ hmin hdep
    have htk : ∀ k : Fin M, tgen k ≠ 0 := fun k => wsb_coords_ne_zero hmin htne htθ k
    have htθ_sum : ∑ i, (tgen i : ℂ) * ℓ i = 0 := htθ
    have hexp_t : Complex.exp (∑ i, (tgen i : ℂ) * ℓ i) = φ (∏ i, α i ^ (tgen i : ℤ)) := by
      rw [Complex.exp_sum, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
    have ht_one : ∏ i, α i ^ (tgen i : ℤ) = 1 := by
      apply φ.injective
      rw [map_one, ← hexp_t, htθ_sum, Complex.exp_zero]
    refine ⟨tgen, htne, htθ_sum, fun k => ?_⟩
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hdpos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hd1 : (1:ℝ) ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hdne : d ≠ 0 := ne_of_gt hdpos
    have hm1R : (0:ℝ) < (M:ℝ) - 1 := by
      have h2 : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
      linarith
    set qmax : ℝ := 4 * d ^ 2 with hqmax
    have hqmaxpos : 0 < qmax := by rw [hqmax]; positivity
    set cinv : Fin M → ℝ := fun j => ((M:ℝ) - 1) *
      max (max (9 * d ^ 2 * Height.logHeight₁ (α j)) (qmax * ‖ℓ j‖ / Real.pi)) 1 with hcinvdef
    set c : Fin M → ℝ := fun j => (cinv j)⁻¹ with hcdef
    set ck : ℝ := ∏ j ∈ Finset.univ.erase k, cinv j with hckdef
    set c' : Fin M → ℝ := Function.update c k ck with hc'def
    have hcinv_pos : ∀ j, 0 < cinv j := by
      intro j
      have h2 : (0:ℝ) < max (max (9 * d ^ 2 * Height.logHeight₁ (α j))
          (qmax * ‖ℓ j‖ / Real.pi)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      simp only [hcinvdef]
      exact mul_pos hm1R h2
    have hc_pos : ∀ j, 0 < c j := fun j => by
      simp only [hcdef]; exact inv_pos.mpr (hcinv_pos j)
    have hc'_pos : ∀ i, 0 < c' i := by
      intro i
      rw [hc'def]
      by_cases hik : i = k
      · rw [hik, Function.update_self]
        exact Finset.prod_pos fun j _ => hcinv_pos j
      · rw [Function.update_of_ne hik]
        exact hc_pos i
    have hc'_prod : ∏ i, c' i = 1 := by
      rw [hc'def]
      rw [← Finset.prod_erase_mul Finset.univ (Function.update c k ck) (Finset.mem_univ k)]
      have h1 : ∀ i ∈ Finset.univ.erase k, Function.update c k ck i = (cinv i)⁻¹ := by
        intro i hi
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have h2 : Function.update c k ck k = ck := Function.update_self ..
      rw [Finset.prod_congr rfl h1, h2, hckdef, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      exact inv_mul_cancel₀ (ne_of_gt (hcinv_pos j))
    obtain ⟨s, hsne, hsk, hdevraw⟩ :=
      minkowski_relation_vector_le tgen k (htk k) c' hc'_pos (le_of_eq hc'_prod.symm)
    have hdev : ∀ j : Fin M, j ≠ k →
        |((tgen k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((tgen j : ℤ) : ℝ)|
          ≤ |((tgen k : ℤ) : ℝ)| * c j := by
      intro j hj
      have h := hdevraw j hj
      rwa [hc'def, Function.update_of_ne hj] at h
    -- the archimedean bound
    have hterm_arch : ∀ j ∈ Finset.univ.erase k,
        c j * Height.logHeight₁ (α j) ≤ 1 / (((M:ℝ) - 1) * 9 * d ^ 2) := by
      intro j _
      have hge : ((M:ℝ) - 1) * (9 * d ^ 2 * Height.logHeight₁ (α j)) ≤ cinv j := by
        have h := mul_le_mul_of_nonneg_left
          (le_trans (le_max_left (9 * d ^ 2 * Height.logHeight₁ (α j))
            (qmax * ‖ℓ j‖ / Real.pi)) (le_max_left _ 1)) (le_of_lt hm1R)
        simp only [hcinvdef]
        exact h
      have hge' : Height.logHeight₁ (α j) * (((M:ℝ) - 1) * 9 * d ^ 2)
          ≤ cinv j := by
        have heq : ((M:ℝ) - 1) * (9 * d ^ 2 * Height.logHeight₁ (α j))
            = Height.logHeight₁ (α j) * (((M:ℝ) - 1) * 9 * d ^ 2) := by ring
        rw [heq] at hge
        exact hge
      rcases eq_or_lt_of_le (Height.zero_le_logHeight₁ (α j)) with hzero | hpos
      · have : Height.logHeight₁ (α j) = 0 := hzero.symm
        rw [this, mul_zero]
        positivity
      · have hcq : c j * Height.logHeight₁ (α j)
            = Height.logHeight₁ (α j) / cinv j := by
          simp only [hcdef, div_eq_inv_mul]
        rw [hcq]
        rw [div_le_div_iff₀ (hcinv_pos j) (by positivity)]
        linarith [hge']
    have hcard : (Finset.univ.erase k).card = M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hcast : (((M - 1 : ℕ)) : ℝ) = (M:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      norm_num
    have harch : (∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j))
        ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
      calc ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j)
          ≤ ∑ j ∈ Finset.univ.erase k, 1 / (((M:ℝ) - 1) * 9 * d ^ 2) :=
            Finset.sum_le_sum hterm_arch
        _ = ((Finset.univ.erase k).card : ℝ) * (1 / (((M:ℝ) - 1) * 9 * d ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 / (9 * d ^ 2) := by
            rw [hcard, hcast]
            field_simp
        _ = 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by rw [hd]
    have hiso : IsOfFinOrder (∏ i, α i ^ (s i : ℤ)) :=
      wsb_isOfFinOrder_prod_of_deviation φ α hα ℓ hℓ tgen k (htk k) htθ_sum s c hdev harch
    set β : K := ∏ i, α i ^ (s i : ℤ) with hβdef
    have hβexp : Complex.exp (∑ i, (s i : ℂ) * ℓ i) = φ β := by
      rw [hβdef, Complex.exp_sum, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
    have hqpos : 0 < orderOf β := hiso.orderOf_pos
    have hqle : (orderOf β : ℝ) ≤ qmax := by
      have h := orderOf_le_four_mul_finrank_sq β hiso
      have h' : (orderOf β : ℝ) ≤ 4 * (Module.finrank ℚ K : ℝ) ^ 2 := by
        exact_mod_cast h
      rw [hqmax, hd]
      exact h'
    -- the imaginary-part bound
    have hterm_imag : ∀ j ∈ Finset.univ.erase k,
        c j * ‖ℓ j‖ ≤ Real.pi / (((M:ℝ) - 1) * qmax) := by
      intro j _
      have hge : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) / Real.pi ≤ cinv j := by
        have h := mul_le_mul_of_nonneg_left
          (le_trans (le_max_right (9 * d ^ 2 * Height.logHeight₁ (α j))
            (qmax * ‖ℓ j‖ / Real.pi)) (le_max_left _ 1)) (le_of_lt hm1R)
        simp only [hcinvdef]
        have heq : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) / Real.pi
            = ((M:ℝ) - 1) * (qmax * ‖ℓ j‖ / Real.pi) := by ring
        rw [heq]
        exact h
      have hge' : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) ≤ Real.pi * cinv j := by
        rw [div_le_iff₀ Real.pi_pos] at hge
        linarith [hge]
      rcases eq_or_lt_of_le (norm_nonneg (ℓ j)) with hzero | hpos
      · have : c j * ‖ℓ j‖ = 0 := by
          have hcq : c j * ‖ℓ j‖ = ‖ℓ j‖ / cinv j := by
            simp only [hcdef, div_eq_inv_mul]
          rw [hcq, ← hzero]; simp
        rw [this]; positivity
      · have hcq : c j * ‖ℓ j‖ = ‖ℓ j‖ / cinv j := by
          simp only [hcdef, div_eq_inv_mul]
        rw [hcq]
        rw [div_le_div_iff₀ (hcinv_pos j) (by positivity)]
        linarith [hge']
    have hsum_imag : ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ ≤ Real.pi / qmax := by
      calc ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖
          ≤ ∑ j ∈ Finset.univ.erase k, Real.pi / (((M:ℝ) - 1) * qmax) :=
            Finset.sum_le_sum hterm_imag
        _ = ((Finset.univ.erase k).card : ℝ) * (Real.pi / (((M:ℝ) - 1) * qmax)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.pi / qmax := by
            rw [hcard, hcast]
            field_simp
    have himag : ‖∑ i, (s i : ℂ) * ℓ i‖ * (orderOf β : ℝ) < 2 * Real.pi := by
      have hnorm := norm_thetaC_le ℓ tgen s k c htθ_sum (htk k) hdev
      have h1 : ‖∑ i, (s i : ℂ) * ℓ i‖ ≤ Real.pi / qmax := le_trans hnorm hsum_imag
      have h3 : ‖∑ i, (s i : ℂ) * ℓ i‖ * (orderOf β : ℝ) ≤ (Real.pi / qmax) * qmax :=
        mul_le_mul h1 hqle (by positivity) (by positivity)
      rw [div_mul_cancel₀ Real.pi (ne_of_gt hqmaxpos)] at h3
      linarith [Real.pi_pos]
    have hexpq : Complex.exp ((orderOf β : ℂ) * (∑ i, (s i : ℂ) * ℓ i)) = 1 := by
      rw [Complex.exp_nat_mul, hβexp, ← map_pow, pow_orderOf_eq_one, map_one]
    have hnormq : (orderOf β : ℝ) * ‖∑ i, (s i : ℂ) * ℓ i‖ < 2 * Real.pi := by
      rw [mul_comm]
      exact himag
    have hθs : ∑ i, (s i : ℂ) * ℓ i = 0 :=
      smul_theta_eq_zero_of_exp_eq_one (orderOf β) (∑ i, (s i : ℂ) * ℓ i) hqpos hexpq hnormq
    obtain ⟨a, ha⟩ := hgen s hθs
    have ha_ne : a ≠ 0 := by
      rintro rfl
      exact hsne (by rw [ha]; simp)
    have hsk_le : |((tgen k : ℤ) : ℝ)| ≤ |(s k : ℝ)| := by
      have habs : (1:ℝ) ≤ |(a:ℝ)| := by
        have h2 : (1:ℤ) ≤ |a| := by
          have h3 : (0:ℤ) < |a| := abs_pos.mpr ha_ne
          omega
        calc (1:ℝ) = ((1:ℤ):ℝ) := by norm_num
          _ ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast h2
          _ = |((a:ℤ):ℝ)| := by simp
      have hsk_eq : (s k : ℤ) = a * tgen k := by
        rw [ha, Pi.smul_apply, smul_eq_mul]
      rw [hsk_eq, Int.cast_mul, abs_mul]
      calc |((tgen k : ℤ) : ℝ)| = 1 * |((tgen k : ℤ) : ℝ)| := (one_mul _).symm
        _ ≤ |((a:ℤ):ℝ)| * |((tgen k : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    -- the final arithmetic
    have hV1 : ∀ j, Height.logHeight₁ (α j) ≤ d * hmod (α j) (ℓ j) := by
      intro j
      have h := wsb_div_d_le_hmod (α j) (ℓ j)
      rw [div_le_iff₀ hdpos] at h
      linarith
    have hV3 : ∀ j, (1:ℝ) ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
      intro j
      have h1 : (1:ℝ) / d ≤ hmod (α j) (ℓ j) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : 9 * d ^ 3 * ((1:ℝ) / d) = 9 * d ^ 2 := by field_simp
      have h3 : (1:ℝ) ≤ 9 * d ^ 2 := by nlinarith [hd1]
      calc (1:ℝ) ≤ 9 * d ^ 2 := h3
        _ = 9 * d ^ 3 * ((1:ℝ) / d) := h2.symm
        _ ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hper : ∀ j ∈ Finset.univ.erase k,
        cinv j ≤ 9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j) := by
      intro j _
      have hA : 9 * d ^ 2 * Height.logHeight₁ (α j) ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
        have h := hV1 j
        nlinarith [h, hdpos]
      have hB : qmax * ‖ℓ j‖ / Real.pi ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
        rw [hqmax]
        have hV2 : ‖ℓ j‖ ≤ d * hmod (α j) (ℓ j) := wsb_norm_le_d_mul_hmod (α j) (ℓ j)
        have hstep : 4 * d ^ 2 * ‖ℓ j‖ / Real.pi ≤ 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV2 (by positivity))
            (le_of_lt Real.pi_pos)
        have hfour : 4 / Real.pi ≤ 9 := by
          rw [div_le_iff₀ Real.pi_pos]
          nlinarith [Real.pi_gt_three]
        have hstep2 : 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi
            ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
          have hVnn : 0 < hmod (α j) (ℓ j) := wsb_hmod_pos (α j) (ℓ j)
          calc 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi
              = (4 / Real.pi) * (d ^ 3 * hmod (α j) (ℓ j)) := by field_simp
            _ ≤ 9 * (d ^ 3 * hmod (α j) (ℓ j)) :=
                mul_le_mul_of_nonneg_right hfour (by positivity)
            _ = 9 * d ^ 3 * hmod (α j) (ℓ j) := by ring
        linarith
      simp only [hcinvdef]
      have heq : ((M:ℝ) - 1) * (9 * d ^ 3 * hmod (α j) (ℓ j))
          = 9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j) := by ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (max_le (max_le hA hB) (hV3 j)) (le_of_lt hm1R)
    have hsk_bound : |(s k : ℝ)|
        ≤ (9 * ((M:ℝ) - 1) * d ^ 3) ^ (M - 1) * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
      have h1 : |(s k : ℝ)| ≤ ck := by
        have := hsk
        rw [hc'def, Function.update_self] at this
        exact this
      have h4 : ck ≤ ∏ j ∈ Finset.univ.erase k,
          (9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j)) := by
        rw [hckdef]
        exact wsb_prod_le_prod_of_nonneg _ (fun j _ => le_of_lt (hcinv_pos j)) hper
      have h5 : ∏ j ∈ Finset.univ.erase k,
            (9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j))
          = (9 * ((M:ℝ) - 1) * d ^ 3) ^ (M - 1)
            * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      linarith [h1, h4, le_of_eq h5]
    have hgoal : |((tgen k : ℤ) : ℝ)|
        ≤ (9 * ((M:ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (M - 1)
          * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
      have h' := hsk_bound
      rw [hd] at h'
      exact le_trans hsk_le h'
    exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.es2.exists_prime_house_condition -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.es2

/-- For every real `t`, `(1 - t) * exp t ≤ 1`.  This is the standard bound
`exp t ≤ 1/(1-t)` for `t < 1`, obtained from `exp (-t) ≥ 1 - t`. -/
lemma one_sub_mul_exp_le_one (t : ℝ) : (1 - t) * Real.exp t ≤ 1 := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h
  have h' : 1 - t ≤ (Real.exp t)⁻¹ := by linarith
  rw [inv_eq_one_div] at h'
  exact (le_div_iff₀ (Real.exp_pos t)).mp h'

/-- A concrete numeric bound: `exp (1/9) ≤ 9/8`. -/
lemma exp_one_ninth_le : Real.exp (1/9 : ℝ) ≤ 9/8 := by
  have h := one_sub_mul_exp_le_one (1/9)
  have h2 : (1 - (1:ℝ)/9) = 8/9 := by norm_num
  rw [h2] at h
  nlinarith [Real.exp_pos (1/9:ℝ)]

/-- For `0 < D` and `0 < n ≤ D`, there is a prime `p` such that for every
`1 ≤ k ≤ n`, `n · e^{k p/(9 D²)} + n · e^{k/(9 D²)} < p`.  This is the "house"
condition used in estimates for linear forms in logarithms. -/
theorem exists_prime_house_condition (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (hnD : n ≤ D) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (n : ℝ) * (Real.exp (1 / (9 * (D : ℝ) ^ 2))) ^ (k * p)
        + (n : ℝ) * (Real.exp (1 / (9 * (D : ℝ) ^ 2))) ^ k < (p : ℝ) := by
  -- Bertrand's postulate gives a prime in `(4n, 8n]`.
  obtain ⟨p, hpprime, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * n) (by omega)
  have hple' : p ≤ 8 * n := by omega
  refine ⟨p, hpprime, ?_⟩
  have hD1 : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hden : (0:ℝ) < 9 * (D:ℝ)^2 := by positivity
  have hR := exp_one_ninth_le
  -- `exp (8/9) = (exp (1/9))^8 ≤ (9/8)^8`
  have hR8 : Real.exp (8/9 : ℝ) ≤ (9/8:ℝ)^8 := by
    have h : Real.exp (8/9:ℝ) = (Real.exp (1/9:ℝ))^8 := by
      rw [show (8/9:ℝ) = (8:ℕ) * (1/9) by norm_num, Real.exp_nat_mul]
    rw [h]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hR 8
  have hnum : (9/8:ℝ)^8 + 9/8 < 4 := by norm_num
  intro k hk1 hkn
  -- `k * p ≤ 8 * D^2`
  have hkp_nat : k*p ≤ 8 * D^2 := by
    have h1 : k*p ≤ n*p := Nat.mul_le_mul_right p hkn
    have h2 : n*p ≤ n*(8*n) := Nat.mul_le_mul_left n hple'
    have h3 : n*(8*n) = 8*(n^2) := by ring
    have h4 : n^2 ≤ D^2 := Nat.pow_le_pow_left hnD 2
    calc k*p ≤ n*p := h1
      _ ≤ n*(8*n) := h2
      _ = 8*(n^2) := h3
      _ ≤ 8*(D^2) := Nat.mul_le_mul_left 8 h4
  have hkp : ((k*p : ℕ) : ℝ) ≤ 8 * (D:ℝ)^2 := by
    have hcast := Nat.cast_le (α := ℝ).2 hkp_nat
    push_cast at hcast ⊢
    exact hcast
  -- first factor: `(e^{1/(9D²)})^{k p} = e^{(kp)/(9D²)} ≤ e^{8/9}`
  have hfirst : (Real.exp (1/(9*(D:ℝ)^2)))^(k*p) ≤ Real.exp (8/9) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    rw [mul_one_div, div_le_iff₀ hden]
    rw [show (8:ℝ)/9 * (9 * (D:ℝ)^2) = 8 * (D:ℝ)^2 by ring]
    exact hkp
  have hkD : (k:ℝ) ≤ (D:ℝ) := by
    have : k ≤ D := le_trans hkn hnD
    exact_mod_cast this
  -- second factor: `(e^{1/(9D²)})^k = e^{k/(9D²)} ≤ e^{1/9}`
  have hsecond : (Real.exp (1/(9*(D:ℝ)^2)))^k ≤ Real.exp (1/9) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    rw [mul_one_div, div_le_iff₀ hden]
    rw [show (1:ℝ)/9 * (9 * (D:ℝ)^2) = (D:ℝ)^2 by ring]
    nlinarith [hkD, hD1]
  have hA := mul_le_mul_of_nonneg_left hfirst (le_of_lt hnR)
  have hB := mul_le_mul_of_nonneg_left hsecond (le_of_lt hnR)
  have hA8 := mul_le_mul_of_nonneg_left hR8 (le_of_lt hnR)
  have hB9 := mul_le_mul_of_nonneg_left hR (le_of_lt hnR)
  calc (n:ℝ) * (Real.exp (1/(9*(D:ℝ)^2)))^(k*p) + (n:ℝ)*(Real.exp (1/(9*(D:ℝ)^2)))^k
      ≤ (n:ℝ) * Real.exp (8/9) + (n:ℝ) * Real.exp (1/9) := add_le_add hA hB
    _ ≤ (n:ℝ) * (9/8)^8 + (n:ℝ) * (9/8) := add_le_add hA8 hB9
    _ = (n:ℝ) * ((9/8)^8 + 9/8) := by ring
    _ < (n:ℝ) * 4 := mul_lt_mul_of_pos_left hnum hnR
    _ = (4*n : ℝ) := by ring
    _ < (p:ℝ) := by exact_mod_cast hpgt

end Work.BW.es2

end

/- SOURCE: Submission.Work.BW.es2.exists_pow_eq_one_of_multiset_map_pow_eq_self -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.es2

/-- If a finite multiset `t` of complex numbers is stable under the map `z ↦ z ^ p`
(`p > 1`), then every nonzero element of `t` is a root of unity. -/
theorem exists_pow_eq_one_of_multiset_map_pow_eq_self {t : Multiset ℂ} {p : ℕ} (hp : 1 < p)
    (h : t.map (fun z => z ^ p) = t) {z : ℂ} (hz : z ∈ t) (hz0 : z ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  -- `t` is closed under `w ↦ w ^ p`
  have hstep : ∀ w ∈ t, w ^ p ∈ t := by
    intro w hw
    have h' : w ^ p ∈ t.map (fun z => z ^ p) := by
      rw [Multiset.mem_map]; exact ⟨w, hw, rfl⟩
    rwa [h] at h'
  -- the orbit `k ↦ z ^ (p ^ k)` stays inside `t`
  let f : ℕ → ℂ := fun k => z ^ (p ^ k)
  have hf_mem : ∀ k, f k ∈ t := by
    intro k
    induction k with
    | zero => simpa [f] using hz
    | succ k ih =>
      have hfk : f (k + 1) = (f k) ^ p := by
        simp only [f]
        rw [pow_succ, pow_mul]
      rw [hfk]; exact hstep (f k) ih
  -- pigeonhole: `t.toFinset.card + 1` values inside a set of card `t.toFinset.card`
  let g : Fin (t.toFinset.card + 1) → ↥t.toFinset :=
    fun i => ⟨f (i : ℕ), by rw [Multiset.mem_toFinset]; exact hf_mem (i : ℕ)⟩
  have hcard : Fintype.card ↥t.toFinset < Fintype.card (Fin (t.toFinset.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hneq : (a : ℕ) ≠ (b : ℕ) := by
    intro hh; exact hab_ne (Fin.ext hh)
  have hval_eq : f (a : ℕ) = f (b : ℕ) := by
    simpa [g] using congrArg Subtype.val hab_eq
  -- from `z ^ (p^s) = z ^ (p^u)` with `s < u` and `z ≠ 0`, get `z ^ (p^u - p^s) = 1`
  have key : ∀ {s u : ℕ}, s < u → z ^ (p ^ s) = z ^ (p ^ u) → z ^ (p ^ u - p ^ s) = 1 := by
    intro s u hsu heq
    have hle : p ^ s ≤ p ^ u := le_of_lt (Nat.pow_lt_pow_right hp hsu)
    have h1 : z ^ (p ^ s) * z ^ (p ^ u - p ^ s) = z ^ (p ^ s) * 1 := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hle, heq]
    exact mul_left_cancel₀ (pow_ne_zero _ hz0) h1
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · refine ⟨p ^ (b : ℕ) - p ^ (a : ℕ),
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp hlt), key hlt hval_eq⟩
  · refine ⟨p ^ (a : ℕ) - p ^ (b : ℕ),
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp hgt), key hgt hval_eq.symm⟩

end Work.BW.es2

end

/- SOURCE: Submission.Work.BW.es2.isOfFinOrder_of_forall_abs_log_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-!
# The quantitative Kronecker lemma for a small house

If `β ≠ 0` is an algebraic integer in a number field `K` all of whose archimedean conjugates
satisfy `|log ‖σ β‖| ≤ 1/(9 [K : ℚ]²)`, then `β` is a root of unity.

The proof is the elementary "Frobenius" argument.  Let `P = minpoly ℤ β` have degree `n ≤ d`,
let `z ↦ z ^ p` act on the multiset of complex roots of `P` (`p` a prime chosen so that
`n H^{kp} + n H^k < p` for every `k ≤ n`, `H = exp (1/(9d²))` the house bound).  Then the
`kp`-th power sum of the roots equals the `k`-th one, so Newton's identities (Mathlib:
`Work.BW.powSum_eq_of_small_house` + `Work.BW.multiset_eq_of_powSum_eq`) show that the multiset
of roots is invariant under `z ↦ z ^ p`; hence every root is a root of unity.  Applying this to
`σ β` for an embedding `σ` and pulling back along the injective `σ` gives the claim.
-/

namespace Work.BW.es2

open Polynomial

section Helpers

variable {K : Type*} [Field K] [NumberField K]

/-- The `ℤ`-minimal polynomial and the `ℚ`-minimal polynomial of `β` have the same image in
`ℂ[X]`. -/
private lemma bwLocal978_map_minpoly_int_eq_map_minpoly_rat (β : K) (hint : IsIntegral ℤ β) :
    (minpoly ℤ β).map (Int.castRingHom ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
  have hQ : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [hQ, Polynomial.map_map]
  congr 1

/-- Membership of a complex number in the root multiset of the `ℤ`-minimal polynomial of `β` is
the same as being a root of the `ℚ`-minimal polynomial. -/
private lemma bwLocal978_isRoot_map_minpoly_int_iff (β : K) (hint : IsIntegral ℤ β) (z : ℂ) :
    ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z ↔
      (Polynomial.aeval z) (minpoly ℚ β) = 0 := by
  rw [bwLocal978_map_minpoly_int_eq_map_minpoly_rat β hint, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def]

/-- `σ β` is a root of the image of the `ℤ`-minimal polynomial for every embedding
`σ : K →+* ℂ`. -/
private lemma bwLocal978_isRoot_map_minpoly_int_of_embedding (β : K) (hint : IsIntegral ℤ β)
    (σ : K →+* ℂ) :
    ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot (σ β) := by
  rw [bwLocal978_isRoot_map_minpoly_int_iff β hint]
  have hmem : σ β ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β]
    exact ⟨σ, rfl⟩
  exact (Polynomial.mem_rootSet.mp hmem).2

/-- Every complex root of the image of the `ℤ`-minimal polynomial of `β` is `σ β` for some
embedding `σ`. -/
private lemma bwLocal978_exists_embedding_of_isRoot_map_minpoly_int (β : K) (hint : IsIntegral ℤ β) {z : ℂ}
    (hz : ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z) : ∃ σ : K →+* ℂ, σ β = z := by
  have haz : (Polynomial.aeval z) (minpoly ℚ β) = 0 :=
    (bwLocal978_isRoot_map_minpoly_int_iff β hint z).mp hz
  have hintQ : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hmem : z ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨(minpoly.monic hintQ).ne_zero, haz⟩
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β] at hmem
  exact hmem

/-- The degree of the `ℤ`-minimal polynomial is at most the degree of the number field. -/
private lemma bwLocal978_natDegree_minpoly_int_le_finrank (β : K) (hint : IsIntegral ℤ β) :
    (minpoly ℤ β).natDegree ≤ Module.finrank ℚ K := by
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (S := K) ℚ hint
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int (minpoly ℤ β),
    ← h]
  exact minpoly.natDegree_le β

end Helpers

/-- Finiteness of order is detected by an injective ring homomorphism. -/
private lemma bwLocal978_isOfFinOrder_of_isOfFinOrder_map {K : Type*} [Field K] (σ : K →+* ℂ) {x : K}
    (h : IsOfFinOrder (σ x)) : IsOfFinOrder x := by
  obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm0, σ.injective (by rw [map_pow, hm, map_one])⟩

theorem isOfFinOrder_of_forall_abs_log_le {K : Type*} [Field K] [NumberField K] (β : K)
    (hβ : β ≠ 0) (hint : IsIntegral ℤ β)
    (hlog : ∀ σ : K →+* ℂ,
      |Real.log ‖σ β‖| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2)) :
    IsOfFinOrder β := by
  classical
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (K →+* ℂ))
  -- Notation for the degree `n` of `minpoly ℤ β` and the field degree `D`.
  set n : ℕ := (minpoly ℤ β).natDegree with hn_def
  have hn : (minpoly ℤ β).natDegree = n := hn_def.symm
  have hnpos : 0 < n := minpoly.natDegree_pos hint
  set D : ℕ := Module.finrank ℚ K with hD_def
  have hDcast : (D : ℝ) = (Module.finrank ℚ K : ℝ) := by rw [hD_def]
  have hDpos : 0 < D := by rw [hD_def]; exact Module.finrank_pos
  have hnD : n ≤ D := bwLocal978_natDegree_minpoly_int_le_finrank β hint
  -- The house bound `H = exp (1/(9D²))`.
  set ε : ℝ := 1 / (9 * (D : ℝ) ^ 2) with hε_def
  have hε : ε = 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by rw [hε_def, hDcast]
  set H : ℝ := Real.exp ε with hH_def
  -- Every complex root of `P = minpoly ℤ β` has norm at most `H`.
  have hroot : ∀ z : ℂ, ((minpoly ℤ β).map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ H := by
    intro z hz
    obtain ⟨σ, rfl⟩ := bwLocal978_exists_embedding_of_isRoot_map_minpoly_int β hint hz
    have hne : σ β ≠ 0 := fun h => hβ (σ.injective (by rw [h, map_zero]))
    have hle : Real.log ‖σ β‖ ≤ ε := by
      have h := (abs_le.mp (hlog σ)).2
      rwa [hε] at h
    rw [hH_def]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp hle
  -- The auxiliary prime.
  obtain ⟨p, hpprime, hpc⟩ := exists_prime_house_condition D n hDpos hnpos hnD
  have hp1 : 1 < p := hpprime.one_lt
  -- Power sums of the roots agree at `k` and `k * p` for all `k ≤ n`.
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ (k * p))).sum =
        (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k)).sum := by
    intro k hk1 hkn
    have hbig : ((minpoly ℤ β).natDegree : ℝ) * H ^ (k * p)
        + ((minpoly ℤ β).natDegree : ℝ) * H ^ k < (p : ℝ) := by
      rw [hn, hH_def, hε_def]
      exact hpc k hk1 hkn
    obtain ⟨c, hc1, hc2⟩ :=
      powSum_eq_of_small_house (minpoly ℤ β) (minpoly.monic hint) p hpprime k (H := H) hroot hbig
    rw [hc1, hc2]
  -- Hence the multiset of roots is invariant under `z ↦ z ^ p`.
  have hinv : (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun z => z ^ p)) =
      ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots := by
    have hcard : (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.card) = n := by
      rw [IsAlgClosed.card_roots_map_eq_natDegree_of_injective (minpoly ℤ β)
        (RingHom.injective_int (Int.castRingHom ℂ)), hn]
    apply multiset_eq_of_powSum_eq (t := ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots)
    · simp
    · intro m hm1 hmcard
      have hmn : m ≤ n := by
        rw [Multiset.card_map] at hmcard
        rwa [hcard] at hmcard
      rw [Multiset.map_map]
      have h := hpow m hm1 hmn
      simpa only [Function.comp_apply, pow_mul, Nat.mul_comm] using h
  -- `σ₀ β` is a root of `minpoly ℤ β`, hence a root of unity; pull back along `σ₀`.
  have hmem : σ₀ β ∈ ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots ((minpoly.monic hint).map (Int.castRingHom ℂ)).ne_zero).mpr
      (bwLocal978_isRoot_map_minpoly_int_of_embedding β hint σ₀)
  have hne : σ₀ β ≠ 0 := fun h => hβ (σ₀.injective (by rw [h, map_zero]))
  obtain ⟨m, hm0, hm⟩ := exists_pow_eq_one_of_multiset_map_pow_eq_self hp1 hinv hmem hne
  exact bwLocal978_isOfFinOrder_of_isOfFinOrder_map σ₀
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, hm⟩)

end Work.BW.es2

end

/- SOURCE: Submission.Work.BW.es2.wsb_isOfFinOrder_prod_of_deviation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Work.BW.es2

open NumberField

/-!
# The "deviation" step of Waldschmidt's Lemma 4.1

`Work.BW.wsb_isOfFinOrder_prod_of_deviation`: given a non-trivial integer relation
`∑ᵢ tᵢ ℓᵢ = 0` between determinations `ℓᵢ` of the logarithms of `φ (αᵢ)`, together with a vector
`s` whose "deviation" from a multiple of `t` is bounded by `|t_k| · cⱼ` and an archimedean
bound `∑_{j ≠ k} cⱼ h(αⱼ) ≤ 1/(9 d²)`, the product `∏ᵢ αᵢ^{sᵢ}` is a root of unity.

The proof has three steps.

* **The relation `∏ᵢ αᵢ^{tᵢ} = 1`.**  Since `exp (∑ᵢ tᵢ ℓᵢ) = ∏ᵢ φ(αᵢ)^{tᵢ} = φ (∏ᵢ αᵢ^{tᵢ})`
  and `∑ᵢ tᵢ ℓᵢ = 0`, the ring hom `φ` (injective, `K` being a field) forces the relation.

* **The perturbed product.**  Writing `uⱼ := t_k sⱼ - s_k tⱼ`, the relation gives
  `β^{t_k} = ∏ⱼ αⱼ^{uⱼ}` for `β := ∏ᵢ αᵢ^{sᵢ}`, and `u_k = 0`, so `β^{t_k}` is a product over
  the `αⱼ`, `j ≠ k`, with exponents `|uⱼ| ≤ |t_k| cⱼ`.
  By subadditivity of the height and the (finite, resp. archimedean) bounds
  `|log |x|_w| ≤ h(x)` this gives, at *every* place `w` of `K`,
  `|t_k| · |log |β|_w| ≤ h(β^{t_k}) ≤ |t_k| · ∑_{j ≠ k} cⱼ h(αⱼ) ≤ |t_k| · 1/(9 d²)`,
  hence `|log |β|_w| ≤ 1/(9 d²)`.

* **Root of unity.**  In particular every finite place value of `β` is `1` (as `1/9 < log 2`),
  so `β ∈ 𝓞_K` is an algebraic integer, and every embedding of `K` gives a conjugate of `β` of
  modulus within `e^{1/(9d²)}` of `1`.  The Frobenius/power-sum criterion for the house of a
  monic integer polynomial (`Work.BW.isOfFinOrder_of_forall_abs_log_le`) then shows that `β` is
  a root of unity.
-/

section Aux

/-- If `ℓ i` is a determination of `log (φ (α i))` and the integer relation `∑ i, t i * ℓ i = 0`
holds, then `∏ i, α i ^ (t i) = 1`.  (Injectivity of `φ`, applied to
`exp (∑ i, t i * ℓ i) = φ (∏ i, α i ^ (t i))`.) -/
lemma wsb_prod_zpow_eq_one_of_exp_sum_eq_zero {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ) (t : Fin m → ℤ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (ht : ∑ i, (t i : ℂ) * ℓ i = 0) :
    ∏ i, α i ^ (t i : ℤ) = 1 := by
  apply φ.injective
  rw [map_one, ← Complex.exp_zero, ← ht, Complex.exp_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]

/-- The perturbed product identity: if `∏ i, α i ^ (t i) = 1`, then for every `k`
`(∏ i, α i ^ (s i)) ^ (t k) = ∏ i, α i ^ (t k * s i - s k * t i)`. -/
lemma wsb_pow_prod_zpow_eq {K : Type*} [Field K] {m : ℕ} (α : Fin m → K)
    (hα : ∀ i, α i ≠ 0) (t s : Fin m → ℤ) (k : Fin m)
    (h1 : ∏ i, α i ^ (t i : ℤ) = 1) :
    (∏ i, α i ^ (s i : ℤ)) ^ (t k : ℤ) = ∏ i, α i ^ (t k * s i - s k * t i : ℤ) := by
  have hL : (∏ i, α i ^ (s i : ℤ)) ^ (t k : ℤ) = ∏ i, α i ^ (s i * t k : ℤ) := by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => (zpow_mul (α i) (s i) (t k)).symm
  have hR : ∏ i, α i ^ (t k * s i - s k * t i : ℤ) = ∏ i, α i ^ (s i * t k : ℤ) := by
    have hpoint : ∀ i : Fin m, α i ^ (t k * s i - s k * t i : ℤ)
        = α i ^ (s i * t k : ℤ) * (α i ^ (t i * s k : ℤ))⁻¹ := by
      intro i
      rw [show (t k * s i - s k * t i : ℤ) = s i * t k + -(t i * s k) by ring,
        zpow_add₀ (hα i), zpow_neg]
    rw [Finset.prod_congr rfl (fun i _ => hpoint i), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    have h2 : ∏ i, α i ^ (t i * s k : ℤ) = 1 := by
      rw [Finset.prod_congr rfl (fun i _ => zpow_mul (α i) (t i) (s k)),
        Finset.prod_zpow, h1]
      simp
    rw [h2, inv_one, mul_one]
  rw [hL, hR]

/-- `1/9 < log 2` (the threshold of Kronecker's theorem used below). -/
lemma one_div_nine_lt_log_two : (1 : ℝ) / 9 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

end Aux


theorem wsb_isOfFinOrder_prod_of_deviation {K : Type*} [Field K] [NumberField K] {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (t : Fin m → ℤ) (k : Fin m) (htk : t k ≠ 0) (ht : ∑ i, (t i : ℂ) * ℓ i = 0) (s : Fin m → ℤ) (c : Fin m → ℝ) (hdev : ∀ j : Fin m, j ≠ k → |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)| ≤ |((t k : ℤ) : ℝ)| * c j) (harch : (∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j)) ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2)) : IsOfFinOrder (∏ i, α i ^ (s i : ℤ)) := by
  classical
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have h := Module.finrank_pos (R := ℚ) (M := K)
    exact_mod_cast h
  have htkabs : 0 < |((t k : ℤ) : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]; exact htk
  set β : K := ∏ i, α i ^ (s i : ℤ) with hβdef
  have hβne : β ≠ 0 := by
    rw [hβdef]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hα i)
  have ht_one : ∏ i, α i ^ (t i : ℤ) = 1 :=
    wsb_prod_zpow_eq_one_of_exp_sum_eq_zero φ α ℓ t hℓ ht
  set γ : K := ∏ i, α i ^ (t k * s i - s k * t i : ℤ) with hγdef
  have hγeq : β ^ (t k : ℤ) = γ := by
    rw [hβdef, hγdef]
    exact wsb_pow_prod_zpow_eq α hα t s k ht_one
  set R : ℝ := ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j) with hRdef
  have hRle : R ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    rw [hRdef]; exact harch
  have hheight : Height.logHeight₁ γ ≤ |((t k : ℤ) : ℝ)| * R := by
    rw [hγdef, hRdef]
    exact logHeight_prod_zpow_deviation_le α t s k c hdev
  have hinf : ∀ σ : K →+* ℂ,
      |Real.log ‖σ β‖| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    intro σ
    have hγlog : Real.log ‖σ γ‖ = (t k : ℝ) * Real.log ‖σ β‖ := by
      rw [← hγeq, map_zpow₀, norm_zpow, Real.log_zpow]
    have hb : |Real.log ‖σ γ‖| ≤ Height.logHeight₁ γ := by
      have h := abs_log_le_of_infinite γ (NumberField.InfinitePlace.mk σ)
      simpa using h
    rw [hγlog, abs_mul] at hb
    have h2 : |((t k : ℤ) : ℝ)| * |Real.log ‖σ β‖|
        ≤ |((t k : ℤ) : ℝ)| * R := le_trans hb hheight
    have h3 : |Real.log ‖σ β‖| ≤ R := (mul_le_mul_iff_of_pos_left htkabs).mp h2
    linarith [h3, hRle]
  have hfin : ∀ v : NumberField.FinitePlace K,
      |Real.log (v β)| ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
    intro v
    have hγlog : Real.log (v γ) = (t k : ℝ) * Real.log (v β) := by
      rw [← hγeq, map_zpow₀, Real.log_zpow]
    have hb : |Real.log (v γ)| ≤ Height.logHeight₁ γ := abs_log_le_of_finite γ v
    rw [hγlog, abs_mul] at hb
    have h2 : |((t k : ℤ) : ℝ)| * |Real.log (v β)| ≤ |((t k : ℤ) : ℝ)| * R :=
      le_trans hb hheight
    have h3 : |Real.log (v β)| ≤ R := (mul_le_mul_iff_of_pos_left htkabs).mp h2
    linarith [h3, hRle]
  have hv_one : ∀ v : NumberField.FinitePlace K, v β = 1 := by
    intro v
    refine finitePlace_eq_one_of_abs_log_lt_log_two v hβne ?_
    have h1 : 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) ≤ (1 : ℝ) / 9 := by
      have h9 : (9 : ℝ) ≤ 9 * (Module.finrank ℚ K : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) h9
    linarith [hfin v, h1, one_div_nine_lt_log_two]
  have hint : IsIntegral ℤ β :=
    isIntegral_of_forall_finitePlace_le_one β fun v => by simp [hv_one v]
  have hmain := isOfFinOrder_of_forall_abs_log_le β hβne hint hinf
  rwa [hβdef] at hmain

end Work.BW.es2

end

/- SOURCE: Submission.Work.BW.es2.waldschmidt_relation_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Work.BW.es2

open NumberField

/-- Product monotonicity for nonnegative real functions on a finset. -/
theorem wsb_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h1 : f a ≤ g a := h a (Finset.mem_insert_self a s)
      have h2 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h1 h2 hfs (le_trans hfa h1)

/-! ## The perturbation identity for the log-form -/

/-- If `∑ i, (t i : ℂ) * ℓ i = 0` then for every `s`
`t k * (∑ i, (s i : ℂ) * ℓ i) = ∑_{j ≠ k} ((t k * s j − s k * t j : ℤ) : ℂ) * ℓ j`. -/
theorem theta_perturbation {m : ℕ} (ℓ : Fin m → ℂ) (t s : Fin m → ℤ) (k : Fin m)
    (ht : ∑ i, (t i : ℂ) * ℓ i = 0) :
    (t k : ℂ) * (∑ i, (s i : ℂ) * ℓ i)
      = ∑ j ∈ Finset.univ.erase k, ((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j := by
  have hA : (t k : ℂ) * (∑ i, (s i : ℂ) * ℓ i)
      = ∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hB : (s k : ℂ) * (∑ i, (t i : ℂ) * ℓ i)
      = ∑ i, ((s k * t i : ℤ) : ℂ) * ℓ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hC : (∑ i, ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i)
      = (∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i)
        - (∑ i, ((s k * t i : ℤ) : ℂ) * ℓ i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hD : (∑ i, ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i)
      = ∑ i, ((t k * s i : ℤ) : ℂ) * ℓ i := by
    rw [hC, ← hB, ht, mul_zero, sub_zero]
  rw [hA, ← hD]
  rw [← Finset.sum_erase_add Finset.univ
        (fun i => ((t k * s i - s k * t i : ℤ) : ℂ) * ℓ i) (Finset.mem_univ k)]
  have hk : ((t k * s k - s k * t k : ℤ) : ℂ) * ℓ k = 0 := by
    have : t k * s k - s k * t k = (0:ℤ) := by ring
    rw [this]; simp
  rw [hk, add_zero]

/-- Norm form of `theta_perturbation`: the deviation bounds on `t k * s j - s k * t j` bound
`‖∑ i, (s i : ℂ) * ℓ i‖` by `∑_{j ≠ k} c j * ‖ℓ j‖`. -/
theorem norm_thetaC_le {m : ℕ} (ℓ : Fin m → ℂ) (t s : Fin m → ℤ) (k : Fin m) (c : Fin m → ℝ)
    (ht : ∑ i, (t i : ℂ) * ℓ i = 0) (htk : t k ≠ 0)
    (hdev : ∀ j : Fin m, j ≠ k →
      |((t k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((t j : ℤ) : ℝ)|
        ≤ |((t k : ℤ) : ℝ)| * c j) :
    ‖∑ i, (s i : ℂ) * ℓ i‖ ≤ ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
  have h1 := theta_perturbation ℓ t s k ht
  have htkn : (0:ℝ) < |((t k : ℤ) : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]; exact htk
  have hstep : |((t k : ℤ) : ℝ)| * ‖∑ i, (s i : ℂ) * ℓ i‖
      = ‖((t k : ℤ) : ℂ) * (∑ i, (s i : ℂ) * ℓ i)‖ := by
    rw [norm_mul, Complex.norm_intCast]
  have hbound : |((t k : ℤ) : ℝ)| * ‖∑ i, (s i : ℂ) * ℓ i‖
      ≤ |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
    rw [hstep, h1]
    calc ‖∑ j ∈ Finset.univ.erase k, ((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j‖
        ≤ ∑ j ∈ Finset.univ.erase k, ‖((t k * s j - s k * t j : ℤ) : ℂ) * ℓ j‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase k, |(((t k * s j - s k * t j : ℤ)) : ℝ)| * ‖ℓ j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_intCast]
      _ ≤ ∑ j ∈ Finset.univ.erase k, |((t k : ℤ) : ℝ)| * (c j * ‖ℓ j‖) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hc_nn : 0 ≤ c j :=
            (mul_nonneg_iff_of_pos_left htkn).mp (le_trans (abs_nonneg _) (hdev j hjne))
          have h3 : |(((t k * s j - s k * t j : ℤ)) : ℝ)| ≤ |((t k : ℤ) : ℝ)| * c j := by
            have h := hdev j hjne
            push_cast
            exact h
          calc |(((t k * s j - s k * t j : ℤ)) : ℝ)| * ‖ℓ j‖
              ≤ (|((t k : ℤ) : ℝ)| * c j) * ‖ℓ j‖ :=
                mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
            _ = |((t k : ℤ) : ℝ)| * (c j * ‖ℓ j‖) := by ring
      _ = |((t k : ℤ) : ℝ)| * ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ := by
          rw [Finset.mul_sum]
  exact le_of_mul_le_mul_left hbound htkn

/-! ## Waldschmidt, Acta Arith. 37 (1980), Lemma 4.1

**Setup.**  `d = [K : ℚ]`, `V j = hmod (α j) (ℓ j)`, `θ y = ∑ i, (y i : ℂ) * ℓ i`.
`hmin` makes `R := {y : Fin M → ℤ | θ y = 0}` free of rank one
(`Work.BW.exists_generator_ker_theta`); `hdep` makes it nonzero.

**Step 1 (Minkowski).**  Fix `k`.  With `c i := V`-dependent positive reals satisfying
`∏ i, c i ≥ 1`, `Work.BW.minkowski_relation_vector_le` produces `s ≠ 0` with
`|s k| ≤ c k` and `|t k * s j − s k * t j| ≤ |t k| * c j` (`j ≠ k`).

**Step 2 (p-adic) and Step 3 (archimedean).**  `∏ i, α i ^ (t i) = 1` (from `θ t = 0` and
injectivity of `φ`), so for every finite place `v`
`t k * log (v β) = ∑_{j ≠ k} (t k s j − s k t j) log (v α j)`, and similarly for every embedding;
with `∑_{j ≠ k} c j * logHeight₁ (α j) ≤ 1/(9 d²)` this makes `β := ∏ i, α i ^ (s i)` a unit of
`𝓞 K` (hence integral) whose conjugates all have `|log ‖·‖| ≤ 1/(9 d²)`, so `β` is a root of
unity (`Work.BW.isOfFinOrder_prod_of_deviation`).

**Step 4 (imaginary part).**  `β` has order `q ≤ 4 d²`; the same deviation bounds give
`‖θ s‖ ≤ π/(4 d²)`, so `‖θ s‖ * q ≤ π < 2π` while `q * θ s ∈ 2π i ℤ`; hence `θ s = 0`.

**Step 5.**  `s ∈ R = ℤ * t`, say `s = a * t` with `a ≠ 0`, so `|t k| ≤ |s k| ≤ c k`.
The arithmetical choice `c i := (9 (M-1) d³ V i)⁻¹` (`i ≠ k`) and
`c k := ∏_{j ≠ k} (c j)⁻¹` has `∏ i, c i = 1` and `c k ≤ (9 (M-1) d³)^(M-1) ∏_{j ≠ k} V j`.
-/

/-- **Waldschmidt, Acta Arith. 37 (1980), Lemma 4.1** (per-coordinate form, as printed: the
paper bounds each `|t_k|` separately — "the idea of bounding each `|t_k|` rather than `max |t_k|`
is due to Maurice Mignotte" — with the product `V_1…V_m/V_k` over the *other* logarithms), quoted
by Baker–Wüstholz (Crelle 442 (1993)) §6.  Here `V_j` is the modified height `hmod (α j) (ℓ j)`,
which keeps the `‖ℓ j‖/d` term: without it the statement fails for non-principal branches
(e.g. `K = ℚ`, `m = 2`, `α i = 1`, `ℓ = (2000πi, 1998πi)` has primitive relation `(999,-1000)`),
so the `‖ℓ‖/d` term is part of the statement.  Route: Minkowski's linear forms theorem
(`Work.BW.minkowski_linear_forms`), the ideal factorization `α 𝓞_K = ∏ 𝔭^{e_𝔭}` with
`|e_𝔭| ≤ log |N(α den α)| / log 2`, and the Lehmer/Blanksby–Montgomery bound
(`Work.BW.logHeight_one_gt_of_not_torsion`); see Waldschmidt's proof of Lemma 4.1. -/
theorem waldschmidt_relation_bound {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (φ : K →+* ℂ) (α : Fin M → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin M → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin M // j ≠ i} => ℓ j)) :
    ∃ t : Fin M → ℤ, t ≠ 0 ∧ (∑ i, (t i : ℂ) * ℓ i) = 0 ∧
      ∀ k : Fin M, |((t k : ℤ) : ℝ)| ≤
        (9 * ((M : ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (M - 1) *
          ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
  classical
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · -- `M = 0`: `hdep` is false
      exact absurd (by
        rw [linearIndependent_iff']
        intro s g hs i hi
        exact Fin.elim0 i) hdep
    · -- `M = 1`: a single dependent logarithm vanishes
      have hℓ0 : ℓ 0 = 0 := by
        by_contra hne
        apply hdep
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fintype.sum_unique] at hg
        have hg0 : g 0 = 0 := by
          rcases smul_eq_zero.mp hg with h | h
          · exact h
          · exact absurd h hne
        intro i
        rw [Subsingleton.elim i 0]
        exact hg0
      refine ⟨fun _ => 1, ?_, ?_, ?_⟩
      · intro h
        exact one_ne_zero (congr_fun h 0)
      · rw [Fintype.sum_unique]
        simp [hℓ0]
      · intro k
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        have hprod : ∏ j ∈ Finset.univ.erase (0 : Fin 1), hmod (α j) (ℓ j) = 1 :=
          Finset.prod_eq_one fun j hj => absurd (Subsingleton.elim j 0) (Finset.mem_erase.mp hj).1
        rw [hprod, mul_one]
        simp
  · -- main case `M ≥ 2`
    obtain ⟨tgen, htne, htθ, hgen⟩ := wsb_exists_generator_ker ℓ hmin hdep
    have htk : ∀ k : Fin M, tgen k ≠ 0 := fun k => wsb_coords_ne_zero hmin htne htθ k
    have htθ_sum : ∑ i, (tgen i : ℂ) * ℓ i = 0 := htθ
    have hexp_t : Complex.exp (∑ i, (tgen i : ℂ) * ℓ i) = φ (∏ i, α i ^ (tgen i : ℤ)) := by
      rw [Complex.exp_sum, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
    have ht_one : ∏ i, α i ^ (tgen i : ℤ) = 1 := by
      apply φ.injective
      rw [map_one, ← hexp_t, htθ_sum, Complex.exp_zero]
    refine ⟨tgen, htne, htθ_sum, fun k => ?_⟩
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hdpos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hd1 : (1:ℝ) ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hdne : d ≠ 0 := ne_of_gt hdpos
    have hm1R : (0:ℝ) < (M:ℝ) - 1 := by
      have h2 : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
      linarith
    set qmax : ℝ := 4 * d ^ 2 with hqmax
    have hqmaxpos : 0 < qmax := by rw [hqmax]; positivity
    set cinv : Fin M → ℝ := fun j => ((M:ℝ) - 1) *
      max (max (9 * d ^ 2 * Height.logHeight₁ (α j)) (qmax * ‖ℓ j‖ / Real.pi)) 1 with hcinvdef
    set c : Fin M → ℝ := fun j => (cinv j)⁻¹ with hcdef
    set ck : ℝ := ∏ j ∈ Finset.univ.erase k, cinv j with hckdef
    set c' : Fin M → ℝ := Function.update c k ck with hc'def
    have hcinv_pos : ∀ j, 0 < cinv j := by
      intro j
      have h2 : (0:ℝ) < max (max (9 * d ^ 2 * Height.logHeight₁ (α j))
          (qmax * ‖ℓ j‖ / Real.pi)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      simp only [hcinvdef]
      exact mul_pos hm1R h2
    have hc_pos : ∀ j, 0 < c j := fun j => by
      simp only [hcdef]; exact inv_pos.mpr (hcinv_pos j)
    have hc'_pos : ∀ i, 0 < c' i := by
      intro i
      rw [hc'def]
      by_cases hik : i = k
      · rw [hik, Function.update_self]
        exact Finset.prod_pos fun j _ => hcinv_pos j
      · rw [Function.update_of_ne hik]
        exact hc_pos i
    have hc'_prod : ∏ i, c' i = 1 := by
      rw [hc'def]
      rw [← Finset.prod_erase_mul Finset.univ (Function.update c k ck) (Finset.mem_univ k)]
      have h1 : ∀ i ∈ Finset.univ.erase k, Function.update c k ck i = (cinv i)⁻¹ := by
        intro i hi
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have h2 : Function.update c k ck k = ck := Function.update_self ..
      rw [Finset.prod_congr rfl h1, h2, hckdef, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      exact inv_mul_cancel₀ (ne_of_gt (hcinv_pos j))
    obtain ⟨s, hsne, hsk, hdevraw⟩ :=
      minkowski_relation_vector_le tgen k (htk k) c' hc'_pos (le_of_eq hc'_prod.symm)
    have hdev : ∀ j : Fin M, j ≠ k →
        |((tgen k : ℤ) : ℝ) * (s j : ℝ) - (s k : ℝ) * ((tgen j : ℤ) : ℝ)|
          ≤ |((tgen k : ℤ) : ℝ)| * c j := by
      intro j hj
      have h := hdevraw j hj
      rwa [hc'def, Function.update_of_ne hj] at h
    -- the archimedean bound
    have hterm_arch : ∀ j ∈ Finset.univ.erase k,
        c j * Height.logHeight₁ (α j) ≤ 1 / (((M:ℝ) - 1) * 9 * d ^ 2) := by
      intro j _
      have hge : ((M:ℝ) - 1) * (9 * d ^ 2 * Height.logHeight₁ (α j)) ≤ cinv j := by
        have h := mul_le_mul_of_nonneg_left
          (le_trans (le_max_left (9 * d ^ 2 * Height.logHeight₁ (α j))
            (qmax * ‖ℓ j‖ / Real.pi)) (le_max_left _ 1)) (le_of_lt hm1R)
        simp only [hcinvdef]
        exact h
      have hge' : Height.logHeight₁ (α j) * (((M:ℝ) - 1) * 9 * d ^ 2)
          ≤ cinv j := by
        have heq : ((M:ℝ) - 1) * (9 * d ^ 2 * Height.logHeight₁ (α j))
            = Height.logHeight₁ (α j) * (((M:ℝ) - 1) * 9 * d ^ 2) := by ring
        rw [heq] at hge
        exact hge
      rcases eq_or_lt_of_le (Height.zero_le_logHeight₁ (α j)) with hzero | hpos
      · have : Height.logHeight₁ (α j) = 0 := hzero.symm
        rw [this, mul_zero]
        positivity
      · have hcq : c j * Height.logHeight₁ (α j)
            = Height.logHeight₁ (α j) / cinv j := by
          simp only [hcdef, div_eq_inv_mul]
        rw [hcq]
        rw [div_le_div_iff₀ (hcinv_pos j) (by positivity)]
        linarith [hge']
    have hcard : (Finset.univ.erase k).card = M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hcast : (((M - 1 : ℕ)) : ℝ) = (M:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      norm_num
    have harch : (∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j))
        ≤ 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by
      calc ∑ j ∈ Finset.univ.erase k, c j * Height.logHeight₁ (α j)
          ≤ ∑ j ∈ Finset.univ.erase k, 1 / (((M:ℝ) - 1) * 9 * d ^ 2) :=
            Finset.sum_le_sum hterm_arch
        _ = ((Finset.univ.erase k).card : ℝ) * (1 / (((M:ℝ) - 1) * 9 * d ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 / (9 * d ^ 2) := by
            rw [hcard, hcast]
            field_simp
        _ = 1 / (9 * (Module.finrank ℚ K : ℝ) ^ 2) := by rw [hd]
    have hiso : IsOfFinOrder (∏ i, α i ^ (s i : ℤ)) :=
      wsb_isOfFinOrder_prod_of_deviation φ α hα ℓ hℓ tgen k (htk k) htθ_sum s c hdev harch
    set β : K := ∏ i, α i ^ (s i : ℤ) with hβdef
    have hβexp : Complex.exp (∑ i, (s i : ℂ) * ℓ i) = φ β := by
      rw [hβdef, Complex.exp_sum, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
    have hqpos : 0 < orderOf β := hiso.orderOf_pos
    have hqle : (orderOf β : ℝ) ≤ qmax := by
      have h := orderOf_le_four_mul_finrank_sq β hiso
      have h' : (orderOf β : ℝ) ≤ 4 * (Module.finrank ℚ K : ℝ) ^ 2 := by
        exact_mod_cast h
      rw [hqmax, hd]
      exact h'
    -- the imaginary-part bound
    have hterm_imag : ∀ j ∈ Finset.univ.erase k,
        c j * ‖ℓ j‖ ≤ Real.pi / (((M:ℝ) - 1) * qmax) := by
      intro j _
      have hge : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) / Real.pi ≤ cinv j := by
        have h := mul_le_mul_of_nonneg_left
          (le_trans (le_max_right (9 * d ^ 2 * Height.logHeight₁ (α j))
            (qmax * ‖ℓ j‖ / Real.pi)) (le_max_left _ 1)) (le_of_lt hm1R)
        simp only [hcinvdef]
        have heq : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) / Real.pi
            = ((M:ℝ) - 1) * (qmax * ‖ℓ j‖ / Real.pi) := by ring
        rw [heq]
        exact h
      have hge' : ((M:ℝ) - 1) * (qmax * ‖ℓ j‖) ≤ Real.pi * cinv j := by
        rw [div_le_iff₀ Real.pi_pos] at hge
        linarith [hge]
      rcases eq_or_lt_of_le (norm_nonneg (ℓ j)) with hzero | hpos
      · have : c j * ‖ℓ j‖ = 0 := by
          have hcq : c j * ‖ℓ j‖ = ‖ℓ j‖ / cinv j := by
            simp only [hcdef, div_eq_inv_mul]
          rw [hcq, ← hzero]; simp
        rw [this]; positivity
      · have hcq : c j * ‖ℓ j‖ = ‖ℓ j‖ / cinv j := by
          simp only [hcdef, div_eq_inv_mul]
        rw [hcq]
        rw [div_le_div_iff₀ (hcinv_pos j) (by positivity)]
        linarith [hge']
    have hsum_imag : ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖ ≤ Real.pi / qmax := by
      calc ∑ j ∈ Finset.univ.erase k, c j * ‖ℓ j‖
          ≤ ∑ j ∈ Finset.univ.erase k, Real.pi / (((M:ℝ) - 1) * qmax) :=
            Finset.sum_le_sum hterm_imag
        _ = ((Finset.univ.erase k).card : ℝ) * (Real.pi / (((M:ℝ) - 1) * qmax)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.pi / qmax := by
            rw [hcard, hcast]
            field_simp
    have himag : ‖∑ i, (s i : ℂ) * ℓ i‖ * (orderOf β : ℝ) < 2 * Real.pi := by
      have hnorm := norm_thetaC_le ℓ tgen s k c htθ_sum (htk k) hdev
      have h1 : ‖∑ i, (s i : ℂ) * ℓ i‖ ≤ Real.pi / qmax := le_trans hnorm hsum_imag
      have h3 : ‖∑ i, (s i : ℂ) * ℓ i‖ * (orderOf β : ℝ) ≤ (Real.pi / qmax) * qmax :=
        mul_le_mul h1 hqle (by positivity) (by positivity)
      rw [div_mul_cancel₀ Real.pi (ne_of_gt hqmaxpos)] at h3
      linarith [Real.pi_pos]
    have hexpq : Complex.exp ((orderOf β : ℂ) * (∑ i, (s i : ℂ) * ℓ i)) = 1 := by
      rw [Complex.exp_nat_mul, hβexp, ← map_pow, pow_orderOf_eq_one, map_one]
    have hnormq : (orderOf β : ℝ) * ‖∑ i, (s i : ℂ) * ℓ i‖ < 2 * Real.pi := by
      rw [mul_comm]
      exact himag
    have hθs : ∑ i, (s i : ℂ) * ℓ i = 0 :=
      smul_theta_eq_zero_of_exp_eq_one (orderOf β) (∑ i, (s i : ℂ) * ℓ i) hqpos hexpq hnormq
    obtain ⟨a, ha⟩ := hgen s hθs
    have ha_ne : a ≠ 0 := by
      rintro rfl
      exact hsne (by rw [ha]; simp)
    have hsk_le : |((tgen k : ℤ) : ℝ)| ≤ |(s k : ℝ)| := by
      have habs : (1:ℝ) ≤ |(a:ℝ)| := by
        have h2 : (1:ℤ) ≤ |a| := by
          have h3 : (0:ℤ) < |a| := abs_pos.mpr ha_ne
          omega
        calc (1:ℝ) = ((1:ℤ):ℝ) := by norm_num
          _ ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast h2
          _ = |((a:ℤ):ℝ)| := by simp
      have hsk_eq : (s k : ℤ) = a * tgen k := by
        rw [ha, Pi.smul_apply, smul_eq_mul]
      rw [hsk_eq, Int.cast_mul, abs_mul]
      calc |((tgen k : ℤ) : ℝ)| = 1 * |((tgen k : ℤ) : ℝ)| := (one_mul _).symm
        _ ≤ |((a:ℤ):ℝ)| * |((tgen k : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    -- the final arithmetic
    have hV1 : ∀ j, Height.logHeight₁ (α j) ≤ d * hmod (α j) (ℓ j) := by
      intro j
      have h := wsb_div_d_le_hmod (α j) (ℓ j)
      rw [div_le_iff₀ hdpos] at h
      linarith
    have hV3 : ∀ j, (1:ℝ) ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
      intro j
      have h1 : (1:ℝ) / d ≤ hmod (α j) (ℓ j) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : 9 * d ^ 3 * ((1:ℝ) / d) = 9 * d ^ 2 := by field_simp
      have h3 : (1:ℝ) ≤ 9 * d ^ 2 := by nlinarith [hd1]
      calc (1:ℝ) ≤ 9 * d ^ 2 := h3
        _ = 9 * d ^ 3 * ((1:ℝ) / d) := h2.symm
        _ ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hper : ∀ j ∈ Finset.univ.erase k,
        cinv j ≤ 9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j) := by
      intro j _
      have hA : 9 * d ^ 2 * Height.logHeight₁ (α j) ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
        have h := hV1 j
        nlinarith [h, hdpos]
      have hB : qmax * ‖ℓ j‖ / Real.pi ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
        rw [hqmax]
        have hV2 : ‖ℓ j‖ ≤ d * hmod (α j) (ℓ j) := wsb_norm_le_d_mul_hmod (α j) (ℓ j)
        have hstep : 4 * d ^ 2 * ‖ℓ j‖ / Real.pi ≤ 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV2 (by positivity))
            (le_of_lt Real.pi_pos)
        have hfour : 4 / Real.pi ≤ 9 := by
          rw [div_le_iff₀ Real.pi_pos]
          nlinarith [Real.pi_gt_three]
        have hstep2 : 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi
            ≤ 9 * d ^ 3 * hmod (α j) (ℓ j) := by
          have hVnn : 0 < hmod (α j) (ℓ j) := wsb_hmod_pos (α j) (ℓ j)
          calc 4 * d ^ 2 * (d * hmod (α j) (ℓ j)) / Real.pi
              = (4 / Real.pi) * (d ^ 3 * hmod (α j) (ℓ j)) := by field_simp
            _ ≤ 9 * (d ^ 3 * hmod (α j) (ℓ j)) :=
                mul_le_mul_of_nonneg_right hfour (by positivity)
            _ = 9 * d ^ 3 * hmod (α j) (ℓ j) := by ring
        linarith
      simp only [hcinvdef]
      have heq : ((M:ℝ) - 1) * (9 * d ^ 3 * hmod (α j) (ℓ j))
          = 9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j) := by ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (max_le (max_le hA hB) (hV3 j)) (le_of_lt hm1R)
    have hsk_bound : |(s k : ℝ)|
        ≤ (9 * ((M:ℝ) - 1) * d ^ 3) ^ (M - 1) * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
      have h1 : |(s k : ℝ)| ≤ ck := by
        have := hsk
        rw [hc'def, Function.update_self] at this
        exact this
      have h4 : ck ≤ ∏ j ∈ Finset.univ.erase k,
          (9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j)) := by
        rw [hckdef]
        exact wsb_prod_le_prod_of_nonneg _ (fun j _ => le_of_lt (hcinv_pos j)) hper
      have h5 : ∏ j ∈ Finset.univ.erase k,
            (9 * ((M:ℝ) - 1) * d ^ 3 * hmod (α j) (ℓ j))
          = (9 * ((M:ℝ) - 1) * d ^ 3) ^ (M - 1)
            * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      linarith [h1, h4, le_of_eq h5]
    have hgoal : |((tgen k : ℤ) : ℝ)|
        ≤ (9 * ((M:ℝ) - 1) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (M - 1)
          * ∏ j ∈ Finset.univ.erase k, hmod (α j) (ℓ j) := by
      have h' := hsk_bound
      rw [hd] at h'
      exact le_trans hsk_le h'
    exact hgoal

end Work.BW.es2

end
