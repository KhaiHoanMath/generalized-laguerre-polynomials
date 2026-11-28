/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic001
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.ph_ge_nineteen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! ### `h = ph h'(L) v ≥ 19`

BW §13 needs the height parameter `h = [h'(L) + v log 2]` to be at least `19` (see e.g.
`num_13`, `num_17`, `num_T`, `num_kum`, `Mu_ge_Me`, `aux_poly_arith`, which all take `19 ≤ h`).

The standing assumptions of §11 supply `X(n,d) ≤ h'(L)`, where
`X(n,d) = log C(n,d) − n log d − log(n+d)` and `C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)`.
The true value of `X` is at least `19.85` (minimum at `(n,d) = (2,1)`); we prove the rounded
bound `19 ≤ X(n,d)` for `2 ≤ n`, `1 ≤ d` and deduce `19 ≤ ph (h'(L)) v` from
`ph H v = ⌊H + v log 2⌋₊` (the `v log 2` term is nonnegative).

The argument for `19 ≤ X(n,d)` expands

`X(n,d) = log 18 + log((n+1)!) + (n+1) log n + (n+2) log 32 + 2 log d + log log(2nd) − log(n+d)`

(all factors positive), and uses

* `(n+1)! ≥ 2 · 3^{n−1}` (each of `4, …, n+1` is at least `3`), so `log((n+1)!) ≥ log 2 + (n−1) log 3`;
* `log(n+d) ≤ log(2nd) = log 2 + log n + log d` (as `n + d ≤ 2nd`);
* `log d ≥ 0`, `log log(2nd) ≥ 0` (`2nd ≥ 4 > e`), `log 32 = 5 log 2`, `log 18 = log 2 + 2 log 3`,
  `n log n ≥ 2 log 2`, `(n+2) log 32 ≥ 20 log 2`.

This leaves `X(n,d) ≥ 23 log 2 + 3 log 3 ≥ 23·0.6931471803 + 3·1.0986122885 > 19`. -/

/-- `2 · 3^m ≤ (m+2)!`; equivalently `(n+1)! ≥ 2·3^{n-1}` for `n ≥ 2`. -/
private theorem bwLocal115_factorial_ge (m : ℕ) : 2 * 3 ^ m ≤ (m + 2).factorial := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have h2 : (3:ℕ) ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    rw [h1, h2]
    calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ 3 * (k + 2).factorial := Nat.mul_le_mul_left 3 ih
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul_right _ (by omega)

/-- `2 · 3^{n-1} ≤ (n+1)!` for `n ≥ 2`. -/
private theorem bwLocal115_factorial_ge' (n : ℕ) (hn : 2 ≤ n) : 2 * 3 ^ (n - 1) ≤ (n + 1).factorial := by
  have h := bwLocal115_factorial_ge (n - 1)
  have hh : n - 1 + 2 = n + 1 := by omega
  rwa [hh] at h

/-- Expansion of `X(n,d) = log C(n,d) − n log d − log(n+d)` into a sum of logarithms
(all factors positive for `n, d ≥ 1`; the `n log d` term is absorbed into `(n+2) log d`). -/
private lemma bwLocal115_Xbw_eq (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Xbw n d = Real.log 18 + Real.log ((n + 1).factorial : ℝ) + ((n : ℝ) + 1) * Real.log (n : ℝ)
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

/-- `X(n,d) = log C(n,d) − n log d − log(n+d) ≥ 19` for `n ≥ 2`, `d ≥ 1` (BW §13;
the true minimum is `≈ 19.85` at `(n,d) = (2,1)`, so this is sharp to within rounding). -/
theorem Xbw_ge_nineteen (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) : 19 ≤ Xbw n d := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h3 : (1.0986122885:ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog2 : (0:ℝ) < Real.log 2 := by linarith
  have hlog3 : (0:ℝ) < Real.log 3 := by linarith
  have hlogn : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogd : (0:ℝ) ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    have hh : (18:ℝ) = 2 * 3^2 := by norm_num
    rw [hh, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    have hh : (32:ℝ) = 2^5 := by norm_num
    rw [hh, Real.log_pow]; norm_num
  have hfac : Real.log 2 + ((n:ℝ) - 1) * Real.log 3 ≤ Real.log ((n+1).factorial : ℝ) := by
    have hpos : (0:ℝ) < 2 * 3 ^ (n - 1) := by positivity
    have hle : (2:ℝ) * 3 ^ (n - 1) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast bwLocal115_factorial_ge' n hn
    have h := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have hcast : (((n - 1 : ℕ)) : ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub hn1]; norm_num
    rw [hcast] at h
    linarith
  have hsum : Real.log ((n:ℝ) + (d:ℝ)) ≤ Real.log 2 + Real.log (n:ℝ) + Real.log (d:ℝ) := by
    have h1 : (0:ℝ) < (n:ℝ) + (d:ℝ) := by linarith
    have h2' : (n:ℝ) + (d:ℝ) ≤ 2 * (n:ℝ) * (d:ℝ) := by nlinarith
    calc Real.log ((n:ℝ) + (d:ℝ)) ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) := Real.log_le_log h1 h2'
      _ = Real.log 2 + Real.log (n:ℝ) + Real.log (d:ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
  have hLL : (0:ℝ) ≤ Real.log (Real.log (2 * (n:ℝ) * (d:ℝ))) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_one_lt_three]
  have hnlogn : 2 * Real.log 2 ≤ (n:ℝ) * Real.log (n:ℝ) :=
    mul_le_mul hn2 hlogn (le_of_lt hlog2) (by linarith)
  have hA : 20 * Real.log 2 ≤ ((n:ℝ) + 2) * (5 * Real.log 2) := by nlinarith
  rw [bwLocal115_Xbw_eq n d hn1 hd, h18, h32]
  nlinarith [h2, h3, hfac, hnlogn, hsum, hLL, hlogd, hlogn, hA]

/-- The height parameter `h = ph h'(L) v` of BW §13 is at least `19`. -/
theorem ph_ge_nineteen {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (v : ℕ)
    (hst : Standing φ α b k c) :
    19 ≤ ph (hL b (Module.finrank ℚ K)) v := by
  have hn : 2 ≤ n := hst.1
  have hd : 1 ≤ Module.finrank ℚ K := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hX : (19:ℝ) ≤ Xbw n (Module.finrank ℚ K) := by
    exact_mod_cast Xbw_ge_nineteen n (Module.finrank ℚ K) hn hd
  have hle : Xbw n (Module.finrank ℚ K) ≤ hL b (Module.finrank ℚ K) := hst.2.2.2.2.2.2.1
  have h19 : (19:ℝ) ≤ hL b (Module.finrank ℚ K) := le_trans hX hle
  have hv : (0:ℝ) ≤ (v:ℝ) * Real.log 2 := by
    have : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hmain : ((19:ℕ):ℝ) ≤ hL b (Module.finrank ℚ K) + v * Real.log 2 := by
    push_cast
    linarith
  exact Nat.le_floor hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.PLDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open scoped ENNReal

namespace Work.BW

/-- Prékopa–Leindler inequality for a measure `μ` on a `ℝ`-module, a.e.-measurable version. -/
def PL {X : Type*} [MeasurableSpace X] [Add X] [SMul ℝ X] (μ : Measure X) : Prop :=
  ∀ (f g m : X → ℝ≥0∞), AEMeasurable f μ → AEMeasurable g μ → AEMeasurable m μ →
    ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      (∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ m (lam • x + (1 - lam) • y)) →
      (∫⁻ x, f x ∂μ) ^ lam * (∫⁻ x, g x ∂μ) ^ (1 - lam) ≤ ∫⁻ x, m x ∂μ

/-- Prékopa–Leindler inequality for a measure `μ` on a `ℝ`-module, measurable version. -/
def PLm {X : Type*} [MeasurableSpace X] [Add X] [SMul ℝ X] (μ : Measure X) : Prop :=
  ∀ (f g m : X → ℝ≥0∞), Measurable f → Measurable g → Measurable m →
    ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      (∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ m (lam • x + (1 - lam) • y)) →
      (∫⁻ x, f x ∂μ) ^ lam * (∫⁻ x, g x ∂μ) ^ (1 - lam) ≤ ∫⁻ x, m x ∂μ

/-- The a.e.-measurable version of Prékopa–Leindler follows from the measurable version:
patch the a.e.-measurable functions on a measurable null set, putting `∞` on that null set
for the majorant. -/
theorem PLm.to_PL {X : Type*} [MeasurableSpace X] [Add X] [SMul ℝ X] {μ : Measure X}
    (h : PLm μ) : PL μ := by
  intro f g m hf hg hm lam h0 h1 hhyp
  obtain ⟨Nf, hNf, hNf_meas, hNf_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  obtain ⟨Ng, hNg, hNg_meas, hNg_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg.ae_eq_mk)
  obtain ⟨Nm, hNm, hNm_meas, hNm_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  set N : Set X := Nf ∪ Ng ∪ Nm with hNdef
  have hN_meas : MeasurableSet N := (hNf_meas.union hNg_meas).union hNm_meas
  have hN_zero : μ N = 0 := by
    rw [hNdef]
    exact measure_union_null (measure_union_null hNf_zero hNg_zero) hNm_zero
  have hNfN : Nf ⊆ N := fun x hx => Or.inl (Or.inl hx)
  have hNgN : Ng ⊆ N := fun x hx => Or.inl (Or.inr hx)
  have hNmN : Nm ⊆ N := fun x hx => Or.inr hx
  have hcompl_ae : ∀ᵐ x ∂μ, x ∉ N := by
    rw [ae_iff]
    simpa using hN_zero
  set F : X → ℝ≥0∞ := Nᶜ.indicator (AEMeasurable.mk f hf) with hFdef
  set G : X → ℝ≥0∞ := Nᶜ.indicator (AEMeasurable.mk g hg) with hGdef
  set M : X → ℝ≥0∞ := Nᶜ.indicator (AEMeasurable.mk m hm) + N.indicator (fun _ => ∞) with hMdef
  have hNc : MeasurableSet Nᶜ := MeasurableSet.compl hN_meas
  have hFm : Measurable F := (hf.measurable_mk).indicator hNc
  have hGm : Measurable G := (hg.measurable_mk).indicator hNc
  have hMm : Measurable M :=
    ((hm.measurable_mk).indicator hNc).add
      ((measurable_const : Measurable fun _ : X => (∞ : ℝ≥0∞)).indicator hN_meas)
  have hFeq : F =ᵐ[μ] f := by
    filter_upwards [hf.ae_eq_mk, hcompl_ae] with x hx hxN
    rw [hFdef, Set.indicator_of_mem (by simpa using hxN)]
    exact hx.symm
  have hGeq : G =ᵐ[μ] g := by
    filter_upwards [hg.ae_eq_mk, hcompl_ae] with x hx hxN
    rw [hGdef, Set.indicator_of_mem (by simpa using hxN)]
    exact hx.symm
  have hMeq : M =ᵐ[μ] m := by
    filter_upwards [hm.ae_eq_mk, hcompl_ae] with x hx hxN
    rw [hMdef, Pi.add_apply, Set.indicator_of_mem (by simpa using hxN),
      Set.indicator_of_notMem hxN, add_zero]
    exact hx.symm
  have hhyp' : ∀ x y, F x ^ lam * G y ^ (1 - lam) ≤ M (lam • x + (1 - lam) • y) := by
    intro x y
    by_cases hx : x ∈ N
    · have hFx : F x = 0 := by simp [hFdef, hx]
      rw [hFx, ENNReal.rpow_eq_zero_iff.mpr (Or.inl ⟨rfl, h0⟩), zero_mul]
      exact bot_le
    · have hmkx : AEMeasurable.mk f hf x = f x := by
        by_contra hc
        exact hx (hNfN (hNf (fun hh => hc hh.symm)))
      have hFx : F x = f x := by simp [hFdef, hx, hmkx]
      rw [hFx]
      by_cases hy : y ∈ N
      · have hGy : G y = 0 := by simp [hGdef, hy]
        rw [hGy, ENNReal.rpow_eq_zero_iff.mpr (Or.inl ⟨rfl, sub_pos.mpr h1⟩), mul_zero]
        exact bot_le
      · have hmky : AEMeasurable.mk g hg y = g y := by
          by_contra hc
          exact hy (hNgN (hNg (fun hh => hc hh.symm)))
        have hGy : G y = g y := by simp [hGdef, hy, hmky]
        rw [hGy]
        by_cases hz : lam • x + (1 - lam) • y ∈ N
        · have hMz : M (lam • x + (1 - lam) • y) = ∞ := by simp [hMdef, hz]
          rw [hMz]
          exact le_top
        · have hmkz : AEMeasurable.mk m hm (lam • x + (1 - lam) • y)
              = m (lam • x + (1 - lam) • y) := by
            by_contra hc
            exact hz (hNmN (hNm (fun hh => hc hh.symm)))
          have hMz : M (lam • x + (1 - lam) • y) = m (lam • x + (1 - lam) • y) := by
            simp [hMdef, hz, hmkz]
          rw [hMz]
          exact hhyp x y
  have hres := h F G M hFm hGm hMm h0 h1 hhyp'
  rwa [lintegral_congr_ae hFeq, lintegral_congr_ae hGeq, lintegral_congr_ae hMeq] at hres

end Work.BW

end

/- SOURCE: Submission.Work.BW.PLTensor -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open scoped ENNReal

namespace Work.BW

/-- Prékopa–Leindler tensorizes: from the inequality for both factors one gets it for the
product measure.  The factor `μ` is the one that is integrated out (no Prékopa–Leindler
needed for it), the factor `ν` has to satisfy the inequality itself. -/
theorem PLm.tensor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Add X] [SMul ℝ X] [Add Y] [SMul ℝ Y] {μ : Measure X} [SFinite μ] {ν : Measure Y}
    (hin : PLm μ) (hout : PLm ν) : PLm (ν.prod μ) := by
  intro f g m hf hg hm lam h0 h1 hhyp
  have hunc_f : Function.uncurry (fun s x => f (s, x)) = f := by
    funext p; obtain ⟨s, x⟩ := p; rfl
  have hunc_g : Function.uncurry (fun s x => g (s, x)) = g := by
    funext p; obtain ⟨s, x⟩ := p; rfl
  have hunc_m : Function.uncurry (fun s x => m (s, x)) = m := by
    funext p; obtain ⟨s, x⟩ := p; rfl
  set φ : Y → ℝ≥0∞ := fun s => ∫⁻ x, f (s, x) ∂μ with hφdef
  set ψ : Y → ℝ≥0∞ := fun s => ∫⁻ x, g (s, x) ∂μ with hψdef
  set θ : Y → ℝ≥0∞ := fun s => ∫⁻ x, m (s, x) ∂μ with hθdef
  have hφm : Measurable φ :=
    Measurable.lintegral_prod_right (ν := μ) (f := fun s x => f (s, x))
      (by rw [hunc_f]; exact hf)
  have hψm : Measurable ψ :=
    Measurable.lintegral_prod_right (ν := μ) (f := fun s x => g (s, x))
      (by rw [hunc_g]; exact hg)
  have hθm : Measurable θ :=
    Measurable.lintegral_prod_right (ν := μ) (f := fun s x => m (s, x))
      (by rw [hunc_m]; exact hm)
  have hhyp' : ∀ s t : Y, φ s ^ lam * ψ t ^ (1 - lam) ≤ θ (lam • s + (1 - lam) • t) := by
    intro s t
    have h1' : Measurable fun x : X => f (s, x) :=
      hf.comp (Measurable.prodMk measurable_const measurable_id)
    have h2' : Measurable fun x : X => g (t, x) :=
      hg.comp (Measurable.prodMk measurable_const measurable_id)
    have h3' : Measurable fun x : X => m (lam • s + (1 - lam) • t, x) :=
      hm.comp (Measurable.prodMk measurable_const measurable_id)
    have key := hin (fun x => f (s, x)) (fun x => g (t, x))
      (fun x => m (lam • s + (1 - lam) • t, x)) h1' h2' h3' h0 h1 ?_
    · simpa [hφdef, hψdef, hθdef] using key
    · intro x y
      have hxy := hhyp (s, x) (t, y)
      simpa [Prod.smul_mk, Prod.mk_add_mk] using hxy
  have key := hout φ ψ θ hφm hψm hθm h0 h1 hhyp'
  have e1 : ∫⁻ s, φ s ∂ν = ∫⁻ z, f z ∂(ν.prod μ) := by
    rw [hφdef]
    exact (lintegral_prod f hf.aemeasurable).symm
  have e2 : ∫⁻ s, ψ s ∂ν = ∫⁻ z, g z ∂(ν.prod μ) := by
    rw [hψdef]
    exact (lintegral_prod g hg.aemeasurable).symm
  have e3 : ∫⁻ s, θ s ∂ν = ∫⁻ z, m z ∂(ν.prod μ) := by
    rw [hθdef]
    exact (lintegral_prod m hm.aemeasurable).symm
  rwa [e1, e2, e3] at key

/-- Transporting Prékopa–Leindler along a measure-preserving "affine" measurable equivalence. -/
theorem PLm.transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Add X] [SMul ℝ X] [Add Y] [SMul ℝ Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (hlin : ∀ (c : ℝ) (x y : X), e (c • x + (1 - c) • y) = c • e x + (1 - c) • e y)
    (h : PLm ν) : PLm μ := by
  intro f g m hf hg hm lam h0 h1 hhyp
  set F : Y → ℝ≥0∞ := fun p => f (e.symm p) with hFdef
  set G : Y → ℝ≥0∞ := fun p => g (e.symm p) with hGdef
  set M : Y → ℝ≥0∞ := fun p => m (e.symm p) with hMdef
  have hFm : Measurable F := hf.comp e.symm.measurable
  have hGm : Measurable G := hg.comp e.symm.measurable
  have hMm : Measurable M := hm.comp e.symm.measurable
  have harg : ∀ p q : Y, e.symm (lam • p + (1 - lam) • q)
      = lam • e.symm p + (1 - lam) • e.symm q := by
    intro p q
    apply e.injective
    calc e (e.symm (lam • p + (1 - lam) • q)) = lam • p + (1 - lam) • q := e.apply_symm_apply _
      _ = e (lam • e.symm p + (1 - lam) • e.symm q) := by
            rw [hlin, e.apply_symm_apply, e.apply_symm_apply]
  have hhyp' : ∀ p q : Y, F p ^ lam * G q ^ (1 - lam) ≤ M (lam • p + (1 - lam) • q) := by
    intro p q
    have hxy := hhyp (e.symm p) (e.symm q)
    simpa [hFdef, hGdef, hMdef, harg p q] using hxy
  have key := h F G M hFm hGm hMm h0 h1 hhyp'
  have e1 : ∫⁻ p, F p ∂ν = ∫⁻ x, f x ∂μ := by
    rw [← he.lintegral_comp hFm]
    exact lintegral_congr fun x => by simp [hFdef]
  have e2 : ∫⁻ p, G p ∂ν = ∫⁻ x, g x ∂μ := by
    rw [← he.lintegral_comp hGm]
    exact lintegral_congr fun x => by simp [hGdef]
  have e3 : ∫⁻ p, M p ∂ν = ∫⁻ x, m x ∂μ := by
    rw [← he.lintegral_comp hMm]
    exact lintegral_congr fun x => by simp [hMdef]
  rwa [e1, e2, e3] at key

/-- `Fin.cons` is linear. -/
theorem cons_smul_add {n : ℕ} (c : ℝ) (a a' : ℝ) (b b' : Fin n → ℝ) :
    Fin.cons (c * a + (1 - c) * a') (c • b + (1 - c) • b')
      = c • Fin.cons a b + (1 - c) • Fin.cons a' b' := by
  funext j
  exact Fin.cases (by simp [Fin.cons_zero]) (fun i => by simp [Fin.cons_succ]) j

/-- The measurable equivalence `piFinSuccAbove` (at `0`) is linear. -/
theorem piFinSuccAbove_linear (n : ℕ) (c : ℝ) (x y : Fin (n+1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 (c • x + (1 - c) • y)
      = c • MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 x
        + (1 - c) • MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 y := by
  have h1 : ∀ z : Fin (n+1) → ℝ,
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 z = (z 0, Fin.tail z) := by
    intro z
    rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero]
    rfl
  rw [h1, h1, h1]
  apply Prod.ext
  · simp [Pi.add_apply, Pi.smul_apply, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  · funext j
    show (c • x + (1 - c) • y) (Fin.succ j)
      = c * x (Fin.succ j) + (1 - c) * y (Fin.succ j)
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.addBM_oneDim -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set Pointwise
open scoped ENNReal

/-- Lebesgue measure scales by a nonnegative factor. -/
lemma volume_smul_set {c : ℝ} (hc : 0 ≤ c) (A : Set ℝ) :
    volume (c • A) = ENNReal.ofReal c * volume A := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [ENNReal.ofReal_zero, zero_mul]
    have hsub : (0 : ℝ) • A ⊆ ({(0 : ℝ)} : Set ℝ) := by
      intro x hx
      rw [Set.mem_smul_set] at hx
      obtain ⟨a, _ha, hax⟩ := hx
      rw [← hax, Set.mem_singleton_iff, smul_eq_mul, zero_mul]
    refine le_antisymm ?_ bot_le
    calc volume ((0 : ℝ) • A) ≤ volume ({(0 : ℝ)} : Set ℝ) := measure_mono hsub
      _ = 0 := by simp
  · have hset : c • A = (fun x : ℝ => x * c⁻¹) ⁻¹' A := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [smul_eq_mul]
        convert ha using 1
        field_simp
      · intro hx
        exact ⟨x * c⁻¹, hx, by rw [smul_eq_mul]; field_simp⟩
    rw [hset, Real.volume_preimage_mul_right (inv_ne_zero hcpos.ne') A, inv_inv,
      abs_of_pos hcpos]

/-- Translation invariance, right. -/
lemma volume_add_singleton (K : Set ℝ) (v : ℝ) : volume (K + {v}) = volume K := by
  rw [Set.add_singleton]
  have h := MeasureTheory.measure_preimage_add_right volume v ((fun x : ℝ => x + v) '' K)
  rw [Set.preimage_image_eq K (fun a b hab => by simpa using hab)] at h
  exact h.symm

/-- Translation invariance, left. -/
lemma volume_singleton_add (u : ℝ) (L : Set ℝ) : volume ({u} + L) = volume L := by
  rw [Set.singleton_add]
  have h := MeasureTheory.measure_preimage_add volume u ((fun x : ℝ => u + x) '' L)
  rw [Set.preimage_image_eq L (fun a b hab => by simpa using hab)] at h
  exact h.symm

/-- 1-dimensional Brunn--Minkowski for compact sets. -/
lemma volume_add_ge_of_isCompact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) := by
  obtain ⟨u, hu, humax⟩ := IsCompact.exists_isMaxOn hK hKne continuousOn_id
  obtain ⟨v, hv, hvmin⟩ := IsCompact.exists_isMinOn hL hLne continuousOn_id
  have hBmeas : MeasurableSet ({u} + L) := by
    rw [Set.singleton_add]
    exact (hL.image (by fun_prop : Continuous (fun x : ℝ => u + x))).measurableSet
  have hinter : (K + {v}) ∩ ({u} + L) ⊆ {u + v} := by
    rintro x ⟨hx1, hx2⟩
    rw [Set.mem_add] at hx1 hx2
    obtain ⟨k, hk, w, hw, hkw⟩ := hx1
    obtain ⟨p, hp, l, hl, hpl⟩ := hx2
    simp only [Set.mem_singleton_iff] at hw hp
    rw [hw] at hkw
    rw [hp] at hpl
    rw [Set.mem_singleton_iff]
    have h1 : x ≤ u + v := by rw [← hkw]; exact add_le_add (humax hk) le_rfl
    have h2 : u + v ≤ x := by rw [← hpl]; exact add_le_add le_rfl (hvmin hl)
    exact le_antisymm h1 h2
  have h0 : volume ((K + {v}) ∩ ({u} + L)) = 0 :=
    measure_mono_null hinter (by simp)
  have hunion : volume ((K + {v}) ∪ ({u} + L)) = volume (K + {v}) + volume ({u} + L) := by
    have h := measure_union_add_inter (μ := volume) (K + {v}) hBmeas
    rw [h0, add_zero] at h
    exact h
  calc volume K + volume L
      = volume (K + {v}) + volume ({u} + L) := by rw [volume_add_singleton, volume_singleton_add]
    _ = volume ((K + {v}) ∪ ({u} + L)) := hunion.symm
    _ ≤ volume (K + L) := by
        refine measure_mono ?_
        exact union_subset
          (Set.add_subset_add (Subset.refl K) (Set.singleton_subset_iff.mpr hv))
          (Set.add_subset_add (Set.singleton_subset_iff.mpr hu) (Subset.refl L))

/-- 1-dimensional Brunn--Minkowski for measurable sets. -/
lemma volume_add_ge {A B : Set ℝ} (hAm : MeasurableSet A) (hAne : A.Nonempty)
    (hBm : MeasurableSet B) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  rcases eq_or_ne (volume A) 0 with hA0 | hAz
  · obtain ⟨a0, ha0⟩ := hAne
    have hsub : ({a0} : Set ℝ) + B ⊆ A + B :=
      Set.add_subset_add (Set.singleton_subset_iff.mpr ha0) (Subset.refl B)
    calc volume A + volume B = volume B := by rw [hA0, zero_add]
      _ = volume (({a0} : Set ℝ) + B) := (volume_singleton_add a0 B).symm
      _ ≤ volume (A + B) := measure_mono hsub
  rcases eq_or_ne (volume B) 0 with hB0 | hBz
  · obtain ⟨b0, hb0⟩ := hBne
    have hsub : A + {b0} ⊆ A + B :=
      Set.add_subset_add (Subset.refl A) (Set.singleton_subset_iff.mpr hb0)
    calc volume A + volume B = volume A := by rw [hB0, add_zero]
      _ = volume (A + {b0}) := (volume_add_singleton A b0).symm
      _ ≤ volume (A + B) := measure_mono hsub
  refine le_of_forall_lt fun d hd => ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := ENNReal.exists_lt_add_of_lt_add hd hAz hBz
  obtain ⟨K, hKA, hKc, hKp⟩ := hAm.exists_lt_isCompact hp
  obtain ⟨L, hLB, hLc, hLq⟩ := hBm.exists_lt_isCompact hq
  have hKne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with h0 | h
    · rw [h0, measure_empty] at hKp
      exact absurd hKp (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ p by positivity))
    · exact h
  have hLne : L.Nonempty := by
    rcases L.eq_empty_or_nonempty with h0 | h
    · rw [h0, measure_empty] at hLq
      exact absurd hLq (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ q by positivity))
    · exact h
  have h1 : d < volume K + volume L := lt_trans hpq (ENNReal.add_lt_add hKp hLq)
  have h2 : volume K + volume L ≤ volume (A + B) :=
    le_trans (volume_add_ge_of_isCompact hKc hLc hKne hLne)
      (measure_mono (Set.add_subset_add hKA hLB))
  exact lt_of_lt_of_le h1 h2

/-- Scalar multiples of measurable nonempty sets are measurable. -/
lemma measurableSet_smul_set {c : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hAne : A.Nonempty) :
    MeasurableSet (c • A) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hz : (0 : ℝ) • A = {0} := by
      ext x
      rw [Set.mem_smul_set, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, _ha, rfl⟩
        rw [smul_eq_mul, zero_mul]
      · intro hx
        obtain ⟨a, ha⟩ := hAne
        exact ⟨a, ha, by rw [smul_eq_mul, zero_mul, hx]⟩
    rw [hz]
    exact measurableSet_singleton 0
  · have hset : c • A = (fun x : ℝ => x * c⁻¹) ⁻¹' A := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [smul_eq_mul]
        convert ha using 1
        field_simp
      · intro hx
        exact ⟨x * c⁻¹, hx, by rw [smul_eq_mul]; field_simp⟩
    rw [hset]
    exact hA.preimage (by fun_prop : Measurable (fun x : ℝ => x * c⁻¹))

theorem addBM_oneDim {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    volume (lam • A + (1 - lam) • B) ≥ ENNReal.ofReal lam * volume A + ENNReal.ofReal (1 - lam) * volume B := by
  have h1' : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have hneA : (lam • A).Nonempty := by
    rw [← Set.image_smul]
    exact hA.image (fun x => lam • x)
  have hneB : ((1 - lam) • B).Nonempty := by
    rw [← Set.image_smul]
    exact hB.image (fun x => (1 - lam) • x)
  have hcore := volume_add_ge (measurableSet_smul_set hAm hA) hneA
    (measurableSet_smul_set hBm hB) hneB
  rw [volume_smul_set h0, volume_smul_set h1'] at hcore
  exact hcore

end Work.BW

end

/- SOURCE: Submission.Work.BW.layerCakeENNRealLe -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory
open scoped ENNReal

/-- The layer cake formula for a *measurable* `ℝ≥0∞`-valued function: the integral of `F`
equals the integral over the positive halfline of the measures of the superlevel sets
`{x | ENNReal.ofReal t ≤ F x}`.

This is the core of `layerCakeENNRealLe`, stated for a genuinely measurable function. -/
private theorem bwLocal119_layerCake_of_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x} := by
  set R : α → ℝ := fun x => (F x).toReal with hRdef
  set A : Set α := {x | F x = ⊤} with hAdef
  have hA_meas : MeasurableSet A := by
    rw [hAdef]; exact hF (measurableSet_singleton ⊤)
  have hR_meas : Measurable R := by
    rw [hRdef]; exact hF.ennreal_toReal
  -- pointwise decomposition of `F` into its real part and its `⊤`-part
  have hpoint : ∀ x, F x = ENNReal.ofReal (R x) + ⊤ * (A.indicator (1 : α → ℝ≥0∞) x) := by
    intro x
    by_cases hx : F x = ⊤
    · have hxA : x ∈ A := by rw [hAdef]; exact hx
      rw [Set.indicator_of_mem hxA]
      simp [hRdef, hx]
    · have hxA : x ∉ A := by rw [hAdef]; exact hx
      rw [Set.indicator_of_notMem hxA]
      simp only [mul_zero, add_zero]
      rw [hRdef]
      exact (ENNReal.ofReal_toReal hx).symm
  have hL : ∫⁻ x, F x ∂μ = ∫⁻ x, ENNReal.ofReal (R x) ∂μ + ⊤ * μ A := by
    rw [show (fun x => F x)
        = (fun x => ENNReal.ofReal (R x) + ⊤ * (A.indicator (1 : α → ℝ≥0∞) x)) from
      funext hpoint]
    rw [lintegral_add_left hR_meas.ennreal_ofReal]
    rw [lintegral_const_mul (f := A.indicator (1 : α → ℝ≥0∞)) ⊤
        ((measurable_const : Measurable (1 : α → ℝ≥0∞)).indicator hA_meas)]
    rw [lintegral_indicator_one hA_meas]
  -- the level sets decompose as the good part together with the `⊤`-part
  have hmeasure : ∀ t, 0 < t → μ {x | ENNReal.ofReal t ≤ F x} = μ {a | t ≤ R a} + μ A := by
    intro t ht
    have hset : {x | ENNReal.ofReal t ≤ F x} = A ∪ {a | t ≤ R a} := by
      ext x
      by_cases hx : F x = ⊤
      · have hxA : x ∈ A := by rw [hAdef]; exact hx
        simp only [Set.mem_ofPred_eq, Set.mem_union, hxA, true_or, iff_true]
        rw [hx]; exact le_top
      · have hxA : x ∉ A := by rw [hAdef]; exact hx
        simp only [Set.mem_ofPred_eq, Set.mem_union, hxA, false_or]
        rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          hRdef]
    have hdisj : Disjoint A {a | t ≤ R a} := by
      rw [Set.disjoint_left]
      intro x hxA hxr
      have hFtop : F x = ⊤ := hxA
      have hR0 : R x = 0 := by rw [hRdef]; simp [hFtop]
      simp only [Set.mem_ofPred_eq] at hxr
      rw [hR0] at hxr
      linarith
    rw [hset, measure_union hdisj (hR_meas measurableSet_Ici), add_comm]
  have hRnn : 0 ≤ᵐ[μ] R := ae_of_all μ (fun x => by rw [hRdef]; exact ENNReal.toReal_nonneg)
  have hRlin : ∫⁻ x, ENNReal.ofReal (R x) ∂μ = ∫⁻ t in Set.Ioi 0, μ {a | t ≤ R a} :=
    lintegral_eq_lintegral_meas_le μ hRnn hR_meas.aemeasurable
  have hRHS : ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x}
      = (∫⁻ t in Set.Ioi 0, μ {a | t ≤ R a}) + ⊤ * μ A := by
    have hcongr : ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x}
        = ∫⁻ t in Set.Ioi 0, (μ {a | t ≤ R a} + μ A) :=
      setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hmeasure t ht)
    rw [hcongr, lintegral_add_right (fun t => μ {a | t ≤ R a}) measurable_const,
      setLIntegral_const, Real.volume_Ioi, mul_comm]
  calc ∫⁻ x, F x ∂μ
      = ∫⁻ x, ENNReal.ofReal (R x) ∂μ + ⊤ * μ A := hL
    _ = (∫⁻ t in Set.Ioi 0, μ {a | t ≤ R a}) + ⊤ * μ A := by rw [hRlin]
    _ = ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x} := hRHS.symm

theorem layerCakeENNRealLe {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] (F : α → ℝ≥0∞) (hF : AEMeasurable F μ) :
    ∫⁻ x, F x ∂μ = ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x} := by
  obtain ⟨F', hF'_meas, hF'_eq⟩ : ∃ F' : α → ℝ≥0∞, Measurable F' ∧ F =ᵐ[μ] F' :=
    ⟨hF.mk F, hF.measurable_mk, hF.ae_eq_mk⟩
  have h1 : ∫⁻ x, F x ∂μ = ∫⁻ x, F' x ∂μ := lintegral_congr_ae hF'_eq
  have h2 : ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F x}
      = ∫⁻ t in Set.Ioi 0, μ {x | ENNReal.ofReal t ≤ F' x} := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply measure_congr
    filter_upwards [hF'_eq] with x hx
    change (ENNReal.ofReal t ≤ F x) = (ENNReal.ofReal t ≤ F' x)
    rw [hx]
  rw [h1, h2, bwLocal119_layerCake_of_measurable μ F' hF'_meas]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ennrealGeomMeanLeArithMean -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped ENNReal

/-- Weighted AM–GM (geometric mean ≤ arithmetic mean) for two `ℝ≥0∞`-values that are `ofReal`s
of nonnegative reals: `x ^ lam * y ^ (1 - lam) ≤ lam * x + (1 - lam) * y`. -/
lemma ennreal_ofReal_geomMeanLeArithMean (x y lam : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ENNReal.ofReal x ^ lam * ENNReal.ofReal y ^ (1 - lam) ≤
      ENNReal.ofReal lam * ENNReal.ofReal x
        + ENNReal.ofReal (1 - lam) * ENNReal.ofReal y := by
  have h1ml : 0 ≤ 1 - lam := by linarith
  have hreal : x ^ lam * y ^ (1 - lam) ≤ lam * x + (1 - lam) * y :=
    Real.geom_mean_le_arith_mean2_weighted h0 h1ml hx hy (by ring)
  rw [ENNReal.ofReal_rpow_of_nonneg hx h0, ENNReal.ofReal_rpow_of_nonneg hy h1ml]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx lam), ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_mul h1ml]
  rw [← ENNReal.ofReal_add (mul_nonneg h0 hx) (mul_nonneg h1ml hy)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Weighted AM–GM (geometric mean ≤ arithmetic mean) for `ℝ≥0∞`, two-variable form. -/
theorem ennrealGeomMeanLeArithMean {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (a b : ℝ≥0∞) :
    a ^ lam * b ^ (1 - lam) ≤ ENNReal.ofReal lam * a + ENNReal.ofReal (1 - lam) * b := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  have h1ml : 0 < 1 - lam := by linarith
  have hlam : ENNReal.ofReal lam ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr h0'
  have h1ml_ne : ENNReal.ofReal (1 - lam) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr h1ml
  rcases eq_or_ne a ⊤ with ha | ha
  · rw [ha, ENNReal.top_rpow_of_pos h0', ENNReal.mul_top hlam]
    simp
  rcases eq_or_ne b ⊤ with hb | hb
  · rw [hb, ENNReal.mul_top h1ml_ne]
    simp
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
    exact ennreal_ofReal_geomMeanLeArithMean a.toReal b.toReal lam
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg h0 h1

end Work.BW

end

/- SOURCE: Submission.Work.BW.addBMnullMeasurable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory
open Pointwise
open scoped ENNReal

/-- Every nonempty null measurable subset of `ℝ` contains a nonempty *measurable* subset of the
same Lebesgue measure.  (Take a measurable subset of full measure from
`NullMeasurableSet.exists_measurable_subset_ae_eq` when the measure is nonzero; otherwise take a
singleton.)

This is the reduction that lets the `NullMeasurableSet` Brunn--Minkowski inequality be deduced
from the measurable version `Work.BW.addBM_oneDim`. -/
lemma exists_measurable_subset_nonempty_eq_measure {A : Set ℝ}
    (hA : NullMeasurableSet A volume) (hne : A.Nonempty) :
    ∃ A' ⊆ A, MeasurableSet A' ∧ A'.Nonempty ∧ volume A' = volume A := by
  by_cases h0 : volume A = 0
  · obtain ⟨a, ha⟩ := hne
    exact ⟨{a}, Set.singleton_subset_iff.mpr ha, measurableSet_singleton a, ⟨a, rfl⟩,
      by rw [h0]; exact measure_singleton a⟩
  · obtain ⟨A', hsub, hmeas, hae⟩ := hA.exists_measurable_subset_ae_eq
    refine ⟨A', hsub, hmeas, Set.nonempty_iff_ne_empty.mpr ?_, measure_congr hae⟩
    intro hemp
    exact h0 (by rw [← measure_congr hae, hemp, measure_empty])

theorem addBMnullMeasurable {A B : Set ℝ} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hAne : A.Nonempty) (hBne : B.Nonempty)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    volume (lam • A + (1 - lam) • B) ≥
      ENNReal.ofReal lam * volume A + ENNReal.ofReal (1 - lam) * volume B := by
  obtain ⟨A', hAsub, hAmeas, hAne', hAvol⟩ := exists_measurable_subset_nonempty_eq_measure hA hAne
  obtain ⟨B', hBsub, hBmeas, hBne', hBvol⟩ := exists_measurable_subset_nonempty_eq_measure hB hBne
  have hcore := addBM_oneDim hAne' hBne' hAmeas hBmeas h0 h1
  rw [hAvol, hBvol] at hcore
  refine le_trans hcore (measure_mono ?_)
  exact Set.add_subset_add (Set.smul_set_mono hAsub) (Set.smul_set_mono hBsub)

end Work.BW

end

/- SOURCE: Submission.Work.BW.prekopaLeindlerOneDim -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set Pointwise
open scoped ENNReal

/-! ## Prékopa–Leindler in one dimension -/

/-! ### Order-theoretic helpers for `essSup` -/

lemma essSup_le_of_ae_le {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᵐ x ∂volume, f x ≤ c) :
    essSup f volume ≤ c := by
  rw [essSup_eq_sInf]
  apply sInf_le
  change volume {x | c < f x} = 0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h] with x hx
  exact not_lt.mpr hx

lemma ne_empty_of_lt_essSup {f : ℝ → ℝ≥0∞} {u : ℝ≥0∞} (h : u < essSup f volume) :
    {x | u ≤ f x}.Nonempty := by
  by_contra hc
  have hlt : ∀ x, f x < u := by
    intro x
    by_contra hx
    exact hc ⟨x, not_lt.mp hx⟩
  exact absurd
    (lt_of_lt_of_le h (essSup_le_of_ae_le (Filter.Eventually.of_forall (fun x => (hlt x).le))))
    (lt_irrefl _)

lemma ae_le_one_of_essSup_eq_one {f : ℝ → ℝ≥0∞} (hf : essSup f volume = 1) :
    ∀ᵐ x ∂volume, f x ≤ 1 := by
  have h := ENNReal.ae_le_essSup (f := f) (μ := volume)
  rwa [hf] at h

lemma antitone_volume_level (f : ℝ → ℝ≥0∞) :
    Antitone (fun w : ℝ => volume {x | ENNReal.ofReal w ≤ f x}) := by
  intro w1 w2 h12
  apply measure_mono
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  exact le_trans (ENNReal.ofReal_le_ofReal h12) hx

lemma lintegral_Ioi_eq_Ioo_zero {G : ℝ → ℝ≥0∞} (hG : ∀ w, 1 < w → G w = 0) :
    ∫⁻ w in Set.Ioi 0, G w = ∫⁻ w in Set.Ioo 0 1, G w := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (by simp : volume ({1} : Set ℝ) = 0)] with w hw
  rw [Set.mem_singleton_iff] at hw
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h0 : 0 < w
  · by_cases h1 : w < 1
    · rw [if_pos (show w ∈ Set.Ioi 0 from h0), if_pos (show w ∈ Set.Ioo 0 1 from ⟨h0, h1⟩)]
    · have h1' : 1 < w := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hw)
      rw [if_pos (show w ∈ Set.Ioi 0 from h0),
        if_neg (show w ∉ Set.Ioo 0 1 from by simp [h1]), hG w h1']
  · rw [if_neg (show w ∉ Set.Ioi 0 from by simpa using h0),
      if_neg (show w ∉ Set.Ioo 0 1 from by simp [h0])]

/-! ### A real-arithmetic helper -/

lemma exists_rpow_mul_ge (K : ℝ) {l d : ℝ} (hl : 0 < l) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ K ≤ a ^ l * d := by
  by_cases hK : K ≤ 0
  · exact ⟨1, one_pos, le_trans hK (by positivity)⟩
  · push_neg at hK
    have hKd : 0 < K / d := div_pos hK hd
    refine ⟨(K / d) ^ l⁻¹ + 1, by positivity, ?_⟩
    have hpow : ((K / d) ^ l⁻¹) ^ l = K / d := by
      rw [← Real.rpow_mul hKd.le, inv_mul_cancel₀ hl.ne', Real.rpow_one]
    have hle : (K / d) ^ l⁻¹ ≤ (K / d) ^ l⁻¹ + 1 := le_add_of_nonneg_right zero_le_one
    calc K = (K / d) * d := by rw [div_mul_cancel₀ _ hd.ne']
      _ = ((K / d) ^ l⁻¹) ^ l * d := by rw [hpow]
      _ ≤ ((K / d) ^ l⁻¹ + 1) ^ l * d :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle hl.le) hd.le

/-! ### The level-set inclusion -/

lemma level_subset {f g m : ℝ → ℝ≥0∞} {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, m (lam * x + (1 - lam) * y) ≥ f x ^ lam * g y ^ (1 - lam))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    lam • {x | ENNReal.ofReal u ≤ f x} + (1 - lam) • {y | ENNReal.ofReal v ≤ g y}
      ⊆ {z | ENNReal.ofReal (u ^ lam * v ^ (1 - lam)) ≤ m z} := by
  intro z hz
  rw [Set.mem_add] at hz
  obtain ⟨a, ha, b, hb, hab⟩ := hz
  rw [Set.mem_smul_set] at ha hb
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  rw [Set.mem_setOf_eq] at hx hy ⊢
  rw [← hxa, ← hyb, smul_eq_mul, smul_eq_mul] at hab
  rw [← hab]
  have hx' : ENNReal.ofReal u ^ lam ≤ f x ^ lam := ENNReal.rpow_le_rpow hx h0.le
  have hy' : ENNReal.ofReal v ^ (1 - lam) ≤ g y ^ (1 - lam) :=
    ENNReal.rpow_le_rpow hy (by linarith)
  rw [ENNReal.ofReal_rpow_of_nonneg hu.le h0.le] at hx'
  rw [ENNReal.ofReal_rpow_of_nonneg hv.le (by linarith : (0 : ℝ) ≤ 1 - lam)] at hy'
  calc ENNReal.ofReal (u ^ lam * v ^ (1 - lam))
      = ENNReal.ofReal (u ^ lam) * ENNReal.ofReal (v ^ (1 - lam)) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)
    _ ≤ f x ^ lam * g y ^ (1 - lam) := mul_le_mul' hx' hy'
    _ ≤ m (lam * x + (1 - lam) * y) := h x y

/-! ### The normalized core -/

theorem coreNormalized {f g m : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) (hm : AEMeasurable m volume) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, m (lam * x + (1 - lam) * y) ≥ f x ^ lam * g y ^ (1 - lam))
    (hf1 : essSup f volume = 1) (hg1 : essSup g volume = 1) :
    ∫⁻ x, m x ≥ (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) := by
  have hlayf : ∫⁻ w in Set.Ioi 0, volume {x | ENNReal.ofReal w ≤ f x} = ∫⁻ x, f x :=
    (layerCakeENNRealLe volume f hf).symm
  have hlayg : ∫⁻ w in Set.Ioi 0, volume {x | ENNReal.ofReal w ≤ g x} = ∫⁻ x, g x :=
    (layerCakeENNRealLe volume g hg).symm
  have hlaym : ∫⁻ w in Set.Ioi 0, volume {z | ENNReal.ofReal w ≤ m z} = ∫⁻ z, m z :=
    (layerCakeENNRealLe volume m hm).symm
  have hnullf : volume {x | (1 : ℝ≥0∞) < f x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_one_of_essSup_eq_one hf1] with x hx
    exact not_lt.mpr hx
  have hnullg : volume {x | (1 : ℝ≥0∞) < g x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_one_of_essSup_eq_one hg1] with x hx
    exact not_lt.mpr hx
  have hAzero : ∀ w, 1 < w → volume {x | ENNReal.ofReal w ≤ f x} = 0 := by
    intro w hw
    apply measure_mono_null _ hnullf
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact lt_of_lt_of_le (ENNReal.one_lt_ofReal.mpr hw) hx
  have hBzero : ∀ w, 1 < w → volume {x | ENNReal.ofReal w ≤ g x} = 0 := by
    intro w hw
    apply measure_mono_null _ hnullg
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact lt_of_lt_of_le (ENNReal.one_lt_ofReal.mpr hw) hx
  have hAvol : ∫⁻ w in Set.Ioo 0 1, volume {x | ENNReal.ofReal w ≤ f x} = ∫⁻ x, f x := by
    rw [← lintegral_Ioi_eq_Ioo_zero hAzero, hlayf]
  have hBvol : ∫⁻ w in Set.Ioo 0 1, volume {x | ENNReal.ofReal w ≤ g x} = ∫⁻ x, g x := by
    rw [← lintegral_Ioi_eq_Ioo_zero hBzero, hlayg]
  have hCvol : ∫⁻ w in Set.Ioo 0 1, volume {z | ENNReal.ofReal w ≤ m z} ≤ ∫⁻ z, m z :=
    le_trans (lintegral_mono_set Set.Ioo_subset_Ioi_self) hlaym.le
  have hkey : ∀ w ∈ Set.Ioo 0 1,
      volume {z | ENNReal.ofReal w ≤ m z} ≥
        ENNReal.ofReal lam * volume {x | ENNReal.ofReal w ≤ f x}
          + ENNReal.ofReal (1 - lam) * volume {y | ENNReal.ofReal w ≤ g y} := by
    intro w hw
    have hww : w ^ lam * w ^ (1 - lam) = w := by
      rw [← Real.rpow_add hw.1, show lam + (1 - lam) = 1 by ring, Real.rpow_one]
    have hset : {z | ENNReal.ofReal (w ^ lam * w ^ (1 - lam)) ≤ m z}
        = {z | ENNReal.ofReal w ≤ m z} := by rw [hww]
    have hsub := (level_subset h0 h1 h hw.1 hw.1)
    rw [hset] at hsub
    refine le_trans (addBMnullMeasurable ?_ ?_ ?_ ?_ h0.le h1.le) (measure_mono hsub)
    · exact hf.nullMeasurableSet_preimage measurableSet_Ici
    · exact hg.nullMeasurableSet_preimage measurableSet_Ici
    · exact ne_empty_of_lt_essSup (by rw [hf1]; exact ENNReal.ofReal_lt_one.mpr hw.2)
    · exact ne_empty_of_lt_essSup (by rw [hg1]; exact ENNReal.ofReal_lt_one.mpr hw.2)
  have hIntC : ∫⁻ w in Set.Ioo 0 1,
        ENNReal.ofReal lam * volume {x | ENNReal.ofReal w ≤ f x}
          + ENNReal.ofReal (1 - lam) * volume {y | ENNReal.ofReal w ≤ g y}
      ≤ ∫⁻ w in Set.Ioo 0 1, volume {z | ENNReal.ofReal w ≤ m z} := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with w hw
    exact hkey w hw
  have hsplit : ∫⁻ w in Set.Ioo 0 1,
        (ENNReal.ofReal lam * volume {x | ENNReal.ofReal w ≤ f x}
          + ENNReal.ofReal (1 - lam) * volume {y | ENNReal.ofReal w ≤ g y})
      = ENNReal.ofReal lam * (∫⁻ x, f x) + ENNReal.ofReal (1 - lam) * (∫⁻ x, g x) := by
    rw [lintegral_add_left']
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hAvol, hBvol]
    · exact (measurable_const.mul
        (Antitone.measurable (antitone_volume_level f))).aemeasurable
  calc ∫⁻ x, m x ≥ ∫⁻ w in Set.Ioo 0 1, volume {z | ENNReal.ofReal w ≤ m z} := hCvol
    _ ≥ ∫⁻ w in Set.Ioo 0 1,
          (ENNReal.ofReal lam * volume {x | ENNReal.ofReal w ≤ f x}
            + ENNReal.ofReal (1 - lam) * volume {y | ENNReal.ofReal w ≤ g y}) := hIntC
    _ = ENNReal.ofReal lam * (∫⁻ x, f x) + ENNReal.ofReal (1 - lam) * (∫⁻ x, g x) := hsplit
    _ ≥ (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) :=
        ennrealGeomMeanLeArithMean h0.le h1.le _ _

/-! ### Normalization to `essSup = 1` -/

lemma essSup_const_mul_eq_one {f : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMt : M ≠ ⊤)
    (h : essSup f volume = M) : essSup (fun x => M⁻¹ * f x) volume = 1 := by
  rw [ENNReal.essSup_const_mul, h, ENNReal.inv_mul_cancel hM0 hMt]

lemma ennorm_unwind {a b P Q : ℝ≥0∞} (hP0 : P ≠ 0) (hPt : P ≠ ⊤) (hQ0 : Q ≠ 0)
    (hQt : Q ≠ ⊤) :
    (P * Q) * ((P⁻¹ * a) * (Q⁻¹ * b)) = a * b := by
  rw [show (P * Q) * ((P⁻¹ * a) * (Q⁻¹ * b)) = (P * P⁻¹) * (Q * Q⁻¹) * (a * b)
        from by ac_rfl,
    ENNReal.mul_inv_cancel hP0 hPt, ENNReal.mul_inv_cancel hQ0 hQt]
  simp

private lemma bwLocal122_finiteCase {f g m : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hm : AEMeasurable m volume) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, m (lam * x + (1 - lam) * y) ≥ f x ^ lam * g y ^ (1 - lam))
    (hfpos : 0 < ∫⁻ x, f x) (hgpos : 0 < ∫⁻ x, g x)
    (hft : essSup f volume ≠ ⊤) (hgt : essSup g volume ≠ ⊤) :
    ∫⁻ x, m x ≥ (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) := by
  set M := essSup f volume with hMdef
  set N := essSup g volume with hNdef
  have hM0 : M ≠ 0 := by
    intro hM
    have h0' : essSup f volume = 0 := by rw [← hMdef]; exact hM
    have hf0 : f =ᵐ[volume] 0 := ENNReal.essSup_eq_zero_iff.mp h0'
    have hz : ∫⁻ x, f x = 0 := by rw [lintegral_congr_ae hf0]; simp
    exact hfpos.ne' hz
  have hN0 : N ≠ 0 := by
    intro hM
    have h0' : essSup g volume = 0 := by rw [← hNdef]; exact hM
    have hg0 : g =ᵐ[volume] 0 := ENNReal.essSup_eq_zero_iff.mp h0'
    have hz : ∫⁻ x, g x = 0 := by rw [lintegral_congr_ae hg0]; simp
    exact hgpos.ne' hz
  set c := M ^ lam * N ^ (1 - lam) with hcdef
  have hMpow0 : M ^ lam ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (bot_lt_iff_ne_bot.mpr hM0) h0.le).ne'
  have hMpowt : M ^ lam ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h0.le hft
  have hNpow0 : N ^ (1 - lam) ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (bot_lt_iff_ne_bot.mpr hN0) (by linarith)).ne'
  have hNpowt : N ^ (1 - lam) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hgt
  have hc0 : c ≠ 0 := mul_ne_zero hMpow0 hNpow0
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top hMpowt hNpowt
  have h' : ∀ x y, (fun z => c⁻¹ * m z) (lam * x + (1 - lam) * y)
      ≥ (fun x => M⁻¹ * f x) x ^ lam * (fun y => N⁻¹ * g y) y ^ (1 - lam) := by
    intro x y
    have hEq : (M⁻¹ * f x) ^ lam * (N⁻¹ * g y) ^ (1 - lam)
        = c⁻¹ * (f x ^ lam * g y ^ (1 - lam)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ENNReal.inv_rpow, ENNReal.inv_rpow, hcdef,
        ENNReal.mul_inv (Or.inl hMpow0) (Or.inl hMpowt)]
      ac_rfl
    exact le_trans (le_of_eq hEq) (mul_le_mul' le_rfl (h x y))
  have hcore := coreNormalized (hf.const_mul M⁻¹) (hg.const_mul N⁻¹) (hm.const_mul c⁻¹)
    h0 h1 h' (essSup_const_mul_eq_one hM0 hft hMdef) (essSup_const_mul_eq_one hN0 hgt hNdef)
  have hIf : ∫⁻ x, (fun x => M⁻¹ * f x) x = M⁻¹ * ∫⁻ x, f x :=
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hM0)
  have hIg : ∫⁻ x, (fun x => N⁻¹ * g x) x = N⁻¹ * ∫⁻ x, g x :=
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hN0)
  have hIc : ∫⁻ x, (fun z => c⁻¹ * m z) x = c⁻¹ * ∫⁻ x, m x :=
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc0)
  rw [hIf, hIg, hIc] at hcore
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
    ENNReal.inv_rpow, ENNReal.inv_rpow] at hcore
  have hceq : ∫⁻ x, m x = c * (c⁻¹ * ∫⁻ x, m x) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hmul : c * (((M ^ lam)⁻¹ * (∫⁻ x, f x) ^ lam) * ((N ^ (1 - lam))⁻¹ * (∫⁻ x, g x) ^ (1 - lam)))
      = (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) :=
    ennorm_unwind hMpow0 hMpowt hNpow0 hNpowt
  calc ∫⁻ x, m x = c * (c⁻¹ * ∫⁻ x, m x) := hceq
    _ ≥ c * (((M ^ lam)⁻¹ * (∫⁻ x, f x) ^ lam) * ((N ^ (1 - lam))⁻¹ * (∫⁻ x, g x) ^ (1 - lam))) :=
        mul_le_mul' le_rfl hcore
    _ = (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) := hmul

/-! ### The degenerate case `essSup = ⊤` -/

lemma exists_pos_measure_level {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume)
    (h : 0 < ∫⁻ x, g x) :
    ∃ b : ℝ, 0 < b ∧ 0 < volume {x | ENNReal.ofReal b ≤ g x} := by
  by_contra hc
  push_neg at hc
  have hc' : ∀ b, 0 < b → volume {x | ENNReal.ofReal b ≤ g x} = 0 := by
    intro b hb
    exact le_antisymm (hc b hb) (zero_le)
  have h2 : (∫⁻ t in Set.Ioi 0, volume {x | ENNReal.ofReal t ≤ g x}) = 0 := by
    change ∫⁻ t, volume {x | ENNReal.ofReal t ≤ g x} ∂(volume.restrict (Set.Ioi 0)) = 0
    rw [lintegral_eq_zero_iff' (Antitone.measurable (antitone_volume_level g)).aemeasurable]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact hc' t ht
  have hz : ∫⁻ x, g x = 0 := by rw [layerCakeENNRealLe volume g hg, h2]
  exact h.ne' hz

lemma const_mul_measure_le_lintegral {m : ℝ → ℝ≥0∞} (hm : AEMeasurable m volume) {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal t * volume {z | ENNReal.ofReal t ≤ m z} ≤ ∫⁻ z, m z := by
  rw [layerCakeENNRealLe volume m hm]
  have hbase : ENNReal.ofReal t * volume {z | ENNReal.ofReal t ≤ m z}
      = ∫⁻ s in Set.Ioc 0 t, volume {z | ENNReal.ofReal t ≤ m z} := by
    rw [MeasureTheory.setLIntegral_const (Set.Ioc 0 t) (volume {z | ENNReal.ofReal t ≤ m z})]
    rw [Real.volume_Ioc, sub_zero, mul_comm]
  rw [hbase]
  calc ∫⁻ s in Set.Ioc 0 t, volume {z | ENNReal.ofReal t ≤ m z}
      ≤ ∫⁻ s in Set.Ioc 0 t, volume {z | ENNReal.ofReal s ≤ m z} := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with s hs
        apply measure_mono
        intro z hz
        simp only [Set.mem_setOf_eq] at hz ⊢
        exact le_trans (ENNReal.ofReal_le_ofReal hs.2) hz
    _ ≤ ∫⁻ s in Set.Ioi 0, volume {z | ENNReal.ofReal s ≤ m z} :=
        lintegral_mono_set Set.Ioc_subset_Ioi_self

lemma topCaseAux {p q m : ℝ → ℝ≥0∞} (hp : AEMeasurable p volume) (hq : AEMeasurable q volume)
    (hm : AEMeasurable m volume) (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, m (lam * x + (1 - lam) * y) ≥ p x ^ lam * q y ^ (1 - lam))
    (hptop : essSup p volume = ⊤) (hqpos : 0 < ∫⁻ y, q y) :
    ∫⁻ z, m z = ⊤ := by
  obtain ⟨b, hb0, hbvol⟩ := exists_pos_measure_level hq hqpos
  set B : Set ℝ := {y | ENNReal.ofReal b ≤ q y} with hBdef
  obtain ⟨δ, hδ0, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ volume B := by
    by_cases hD : volume B = ⊤
    · exact ⟨1, one_pos, by rw [hD]; exact le_top⟩
    · exact ⟨(volume B).toReal, ENNReal.toReal_pos hbvol.ne' hD,
        le_of_eq (ENNReal.ofReal_toReal hD)⟩
  refine le_antisymm le_top ?_
  refine le_of_forall_lt ?_
  intro c hc
  obtain ⟨a, ha0, ha⟩ := exists_rpow_mul_ge ((c.toReal + 1) / ((1 - lam) * δ))
    (d := b ^ (1 - lam)) h0 (by positivity)
  have hne : ({x | ENNReal.ofReal a ≤ p x} : Set ℝ).Nonempty := by
    refine ne_empty_of_lt_essSup ?_
    rw [hptop]; exact ENNReal.ofReal_lt_top
  obtain ⟨x0, hx0⟩ := hne
  have hsub := level_subset h0 h1 h ha0 hb0
  have h2 : lam • ({x0} : Set ℝ) + (1 - lam) • B
      ⊆ {z | ENNReal.ofReal (a ^ lam * b ^ (1 - lam)) ≤ m z} := by
    intro z hz
    refine hsub ?_
    rw [Set.mem_add] at hz ⊢
    obtain ⟨s, hs, t, ht, hst⟩ := hz
    refine ⟨s, ?_, t, ht, hst⟩
    rw [Set.mem_smul_set] at hs ⊢
    obtain ⟨x, hx, hxs⟩ := hs
    rw [Set.mem_singleton_iff] at hx
    exact ⟨x0, hx0, by rw [← hx, hxs]⟩
  have hvol : volume (lam • ({x0} : Set ℝ) + (1 - lam) • B)
      = ENNReal.ofReal (1 - lam) * volume B := by
    rw [show lam • ({x0} : Set ℝ) = {lam * x0} from by
        ext x
        simp only [Set.mem_smul_set, Set.mem_singleton_iff, smul_eq_mul]
        constructor
        · rintro ⟨y, rfl, hy⟩; exact hy.symm
        · intro hx; exact ⟨x0, rfl, hx.symm⟩,
      volume_singleton_add, volume_smul_set (by linarith)]
  have hge : ENNReal.ofReal (a ^ lam * b ^ (1 - lam))
        * ENNReal.ofReal ((1 - lam) * δ) ≤ ∫⁻ z, m z := by
    calc ENNReal.ofReal (a ^ lam * b ^ (1 - lam)) * ENNReal.ofReal ((1 - lam) * δ)
        ≤ ENNReal.ofReal (a ^ lam * b ^ (1 - lam)) * (ENNReal.ofReal (1 - lam) * volume B) := by
          apply mul_le_mul' le_rfl
          rw [ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 1 - lam)]
          exact mul_le_mul' le_rfl hδD
      _ = ENNReal.ofReal (a ^ lam * b ^ (1 - lam))
            * volume (lam • ({x0} : Set ℝ) + (1 - lam) • B) := by rw [hvol]
      _ ≤ ENNReal.ofReal (a ^ lam * b ^ (1 - lam))
            * volume {z | ENNReal.ofReal (a ^ lam * b ^ (1 - lam)) ≤ m z} :=
          mul_le_mul' le_rfl (measure_mono h2)
      _ ≤ ∫⁻ z, m z := const_mul_measure_le_lintegral hm (by positivity)
  refine lt_of_lt_of_le ?_ hge
  rw [show ENNReal.ofReal (a ^ lam * b ^ (1 - lam)) * ENNReal.ofReal ((1 - lam) * δ)
      = ENNReal.ofReal ((a ^ lam * b ^ (1 - lam)) * ((1 - lam) * δ)) from
      (ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ a ^ lam * b ^ (1 - lam))).symm]
  rw [← ENNReal.ofReal_toReal hc.ne]
  rw [ENNReal.ofReal_lt_ofReal_iff']
  refine ⟨?_, by positivity⟩
  calc c.toReal < c.toReal + 1 := lt_add_one _
    _ ≤ (a ^ lam * b ^ (1 - lam)) * ((1 - lam) * δ) := by
        rw [← div_mul_cancel₀ (c.toReal + 1) (by positivity : ((1 - lam) * δ) ≠ 0)]
        exact mul_le_mul_of_nonneg_right ha (by positivity)

/-! ### The theorem -/

theorem prekopaLeindlerOneDim (f g m : ℝ → ℝ≥0∞)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hm : AEMeasurable m volume)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, m (lam * x + (1 - lam) * y) ≥ f x ^ lam * g y ^ (1 - lam)) :
    ∫⁻ x, m x ≥ (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) := by
  by_cases hf0 : ∫⁻ x, f x = 0
  · rw [hf0, ENNReal.zero_rpow_of_pos h0, zero_mul]
    exact zero_le
  by_cases hg0 : ∫⁻ x, g x = 0
  · rw [hg0, ENNReal.zero_rpow_of_pos (by linarith : (0:ℝ) < 1 - lam), mul_zero]
    exact zero_le
  have hfpos : 0 < ∫⁻ x, f x := lt_of_le_of_ne' (zero_le) hf0
  have hgpos : 0 < ∫⁻ x, g x := lt_of_le_of_ne' (zero_le) hg0
  by_cases hft : essSup f volume = ⊤
  · have htop := topCaseAux hf hg hm lam h0 h1 h hft hgpos
    rw [htop]; exact le_top
  by_cases hgt : essSup g volume = ⊤
  · have h' : ∀ x y, m ((1 - lam) * x + (1 - (1 - lam)) * y)
        ≥ g x ^ (1 - lam) * f y ^ (1 - (1 - lam)) := by
      intro x y
      have hxy := h y x
      rw [show (1 - lam) * x + (1 - (1 - lam)) * y = lam * y + (1 - lam) * x by ring,
        show (1 : ℝ) - (1 - lam) = lam by ring]
      exact le_trans (le_of_eq (mul_comm _ _)) hxy
    have htop := topCaseAux hg hf hm (1 - lam) (by linarith) (by linarith) h' hgt hfpos
    rw [htop]; exact le_top
  · exact bwLocal122_finiteCase hf hg hm h0 h1 h hfpos hgpos hft hgt

end Work.BW

end

/- SOURCE: Submission.Work.BW.lcDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace Work.BW

noncomputable section

/-- The layer-cake indicator of the interval `[0,c]`: as a function of `u` it is `1` on
`[0,c]` and `0` elsewhere. -/
def lcInd (c u : ℝ) : ℝ≥0∞ := Set.indicator (Set.Icc 0 c) (fun _ => (1 : ℝ≥0∞)) u

lemma lcInd_apply (c u : ℝ) : lcInd c u = if 0 ≤ u ∧ u ≤ c then 1 else 0 := by
  simp only [lcInd, Set.indicator_apply, Set.mem_Icc]

lemma measurable_lcInd_left (c : ℝ) : Measurable (lcInd c) := by
  change Measurable (Set.indicator (Set.Icc 0 c) (fun _ => (1 : ℝ≥0∞)))
  exact measurable_const.indicator measurableSet_Icc

lemma measurable_lcInd : Measurable (fun p : ℝ × ℝ => lcInd p.1 p.2) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have heq : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} = {p | 0 ≤ p.2} ∩ {p | p.2 ≤ p.1} := by
      ext p; simp
    rw [heq]; exact h1.inter h2
  have hfun : (fun p : ℝ × ℝ => lcInd p.1 p.2)
      = Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    rw [lcInd_apply, Set.indicator_apply]
    by_cases h : 0 ≤ p.2 ∧ p.2 ≤ p.1 <;> simp [h]
  rw [hfun]
  exact measurable_const.indicator hset

/-- The `ℝ≥0∞`-valued weight `∏ i, ofReal (h i (y i))`. -/
def lcWeight {n : ℕ} (h : Fin n → ℝ → ℝ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (h i (y i))

/-- The joint layer-cake integrand on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def lcJoint {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (s : ℝ) (y u : Fin n → ℝ) : ℝ≥0∞ :=
  (Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) y)
    * ∏ i, lcInd (h i (y i)) (u i)

/-- The convex, symmetric set `C ∩ {z | ∀ i, u i ≤ h i (z (k.succAbove i))}` when `u ≥ 0`
componentwise, and `∅` otherwise. -/
def bwSet {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (u : Fin n → ℝ) : Set (Fin (n+1) → ℝ) :=
  if ∀ i, 0 ≤ u i then
    C ∩ ⋂ i, {z : Fin (n+1) → ℝ | u i ≤ h i (z (k.succAbove i))}
  else ∅

lemma bwSet_of_forall_nonneg {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    bwSet C k h u = C ∩ ⋂ i, {z : Fin (n+1) → ℝ | u i ≤ h i (z (k.succAbove i))} := by
  rw [bwSet, if_pos hu]

lemma bwSet_of_not {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) {u : Fin n → ℝ} (hu : ¬ ∀ i, 0 ≤ u i) :
    bwSet C k h u = ∅ := by rw [bwSet, if_neg hu]

/-- The `ℝ≥0∞` layer-cake integral of the weighted slice. -/
def lcFl {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) y)
    * lcWeight h y

lemma continuous_insertNth {n : ℕ} (k : Fin (n+1)) (s : ℝ) :
    Continuous (fun y : Fin n → ℝ => (Fin.insertNth k s y : Fin (n+1) → ℝ)) :=
  continuous_const.finInsertNth k continuous_id

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.piFubini -/
section

set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory MeasureTheory.Measure

set_option backward.isDefEq.respectTransparency false

/-- Fubini's theorem for `ENNReal`-valued functions on a finite product of measure spaces:
the integral of a product of functions of one variable each is the product of the integrals. -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
      have hg : AEMeasurable (fun y : (j : Fin n) → E (Fin.succAbove 0 j) =>
          ∏ j, f (Fin.succAbove 0 j) (y j)) (Measure.pi fun j => μ (Fin.succAbove 0 j)) := by
        simpa only [Function.comp_apply] using
          (Finset.aemeasurable_fun_prod Finset.univ (fun j _ =>
            (hf (Fin.succAbove 0 j)).comp_quasiMeasurePreserving
              (quasiMeasurePreserving_eval (fun j => μ (Fin.succAbove 0 j)) j)))
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm |>.lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding (fun x => ∏ i, f i (x i))]
      have hcongr : (∫⁻ a : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
            ∏ i, f i ((MeasurableEquiv.piFinSuccAbove E 0).symm a i)
            ∂(μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) =
          ∫⁻ a : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
            f 0 a.1 * ∏ j, f (Fin.succAbove 0 j) (a.2 j)
            ∂(μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j)) :=
        lintegral_congr (fun a => by
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ,
            Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq,
            Fin.cons_zero])
      rw [hcongr]
      rw [lintegral_prod_mul (hf 0) hg]
      rw [ih (fun j => f (Fin.succAbove 0 j)) (fun j => hf (Fin.succAbove 0 j))]
      rw [Fin.prod_univ_succ]
      congr 1

theorem piFubini {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, MeasureTheory.Measure (α i)) [∀ i, MeasureTheory.SigmaFinite (μ i)]
    (f : ∀ i, α i → ENNReal) (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : (∀ i, α i), ∏ i, f i (x i) ∂(MeasureTheory.Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (α := α) μ e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft α e).measurableEmbedding
        (fun x => ∏ i, f i (x i))]
  have hcongr : (∫⁻ a : (k : Fin (Fintype.card ι)) → α (e k),
        ∏ i, f i ((MeasurableEquiv.piCongrLeft α e) a i) ∂(Measure.pi fun k => μ (e k))) =
      ∫⁻ a : (k : Fin (Fintype.card ι)) → α (e k),
        ∏ k, f (e k) (a k) ∂(Measure.pi fun k => μ (e k)) := by
    apply lintegral_congr
    intro a
    rw [← Equiv.prod_comp e (fun i => f i ((MeasurableEquiv.piCongrLeft α e) a i))]
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hcongr]
  rw [lintegral_fin_nat_prod_eq_prod (E := fun k => α (e k)) (μ := fun k => μ (e k))
        (f := fun k => f (e k)) (fun k => hf (e k))]
  exact Equiv.prod_comp e (fun i => ∫⁻ x, f i x ∂μ i)

end Work.BW

end

/- SOURCE: Submission.Work.BW.bwSet_convex -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The superlevel set `{x | c ≤ h x}` of a function `h : ℝ → ℝ` that is even and
antitone on `[0,∞)` is convex: it is symmetric about `0` and downward closed in `|·|`. -/
lemma convex_setOf_le_even_antitone {h : ℝ → ℝ}
    (heven : ∀ x, h (-x) = h x) (hanti : AntitoneOn h (Set.Ici 0)) (c : ℝ) :
    Convex ℝ {x : ℝ | c ≤ h x} := by
  have h_abs : ∀ x, h |x| = h x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx), heven]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  have hM : c ≤ h (max |x| |y|) := by
    rcases max_cases |x| |y| with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, h_abs]; exact hx
    · rw [h1, h_abs]; exact hy
  have hle : |a * x + b * y| ≤ max |x| |y| := by
    have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
      have h2 := abs_add_le (a * x) (b * y)
      rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h2
    have hax : a * |x| ≤ a * max |x| |y| := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have hby : b * |y| ≤ b * max |x| |y| := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    have hsum : a * max |x| |y| + b * max |x| |y| = max |x| |y| := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hmono : h (max |x| |y|) ≤ h |a * x + b * y| :=
    hanti (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (le_trans (abs_nonneg _) hle)) hle
  show c ≤ h (a • x + b • y)
  rw [smul_eq_mul, smul_eq_mul, ← h_abs (a * x + b * y)]
  exact le_trans hM hmono

theorem bwSet_convex {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_even : ∀ i x, h i (-x) = h i x) (hh_anti : ∀ i, AntitoneOn (h i) (Set.Ici 0))
    (hconv : Convex ℝ C) (u : Fin n → ℝ) : Convex ℝ (Work.BW.bwSet C k h u) := by
  by_cases hu : ∀ i, 0 ≤ u i
  · rw [bwSet_of_forall_nonneg _ _ _ hu]
    refine hconv.inter ?_
    refine convex_iInter (fun i => ?_)
    have := (convex_setOf_le_even_antitone (hh_even i) (hh_anti i) (u i)).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) (k.succAbove i))
    simpa [LinearMap.proj_apply] using this
  · rw [bwSet_of_not _ _ _ hu]
    exact convex_empty

end Work.BW

end

/- SOURCE: Submission.Work.BW.bwSet_neg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem bwSet_neg {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_even : ∀ i x, h i (-x) = h i x) (hsym : C = -C) (u : Fin n → ℝ) :
    Work.BW.bwSet C k h u = -Work.BW.bwSet C k h u := by
  -- Negation fixes `C` (by hypothesis) and fixes each of the level sets of `h`
  -- (because `h` is even), hence fixes the whole `bwSet`.
  have hCsym : ∀ w : Fin (n+1) → ℝ, (-w ∈ C ↔ w ∈ C) := by
    intro w
    calc -w ∈ C ↔ w ∈ -C := Set.mem_neg.symm
      _ ↔ w ∈ C := (Set.ext_iff.mp hsym w).symm
  have hAsym : ∀ (i : Fin n) (w : Fin (n+1) → ℝ),
      (-w ∈ {z : Fin (n+1) → ℝ | u i ≤ h i (z (k.succAbove i))}
        ↔ w ∈ {z : Fin (n+1) → ℝ | u i ≤ h i (z (k.succAbove i))}) := by
    intro i w
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, hh_even]
  rcases em (∀ i, 0 ≤ u i) with hu | hu
  · rw [bwSet_of_forall_nonneg C k h hu]
    ext w
    simp only [Set.mem_neg, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hc, hA⟩
      exact ⟨(hCsym w).mpr hc, fun i => (hAsym i w).mpr (hA i)⟩
    · rintro ⟨hc, hA⟩
      exact ⟨(hCsym w).mp hc, fun i => (hAsym i w).mp (hA i)⟩
  · rw [bwSet_of_not C k h hu]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.bwSet_slice -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Slicing `bwSet` at the coordinate `k`: a point `Fin.insertNth k s y` lies in
`bwSet C k h u` iff its underlying slice point `y` lies in `C` (via `insertNth`) and,
for every `i`, `u i` lies in `[0, h i (y i)]`. -/
theorem bwSet_slice {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (s : ℝ) (u : Fin n → ℝ) :
    {y : Fin n → ℝ | Fin.insertNth k s y ∈ Work.BW.bwSet C k h u}
      = {y : Fin n → ℝ | Fin.insertNth k s y ∈ C ∧ ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)} := by
  by_cases hu : ∀ i, 0 ≤ u i
  · rw [bwSet_of_forall_nonneg _ _ _ hu]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hC, hb⟩
      exact ⟨hC, fun i => ⟨hu i, by simpa [Fin.insertNth_apply_succAbove] using hb i⟩⟩
    · rintro ⟨hC, hb⟩
      exact ⟨hC, fun i => by simpa [Fin.insertNth_apply_succAbove] using (hb i).2⟩
  · rw [bwSet_of_not _ _ _ hu]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
    intro hcon
    exact hu (fun i => (hcon.2 i).1)

end Work.BW

end

/- SOURCE: Submission.Work.BW.measurableSet_bwSet -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set

/-- For a fixed coordinate index `i`, the map `z ↦ h i (z (k.succAbove i))` is measurable,
being the composition of the measurable function `h i` with the (continuous) coordinate
projection. -/
lemma measurable_h_comp_succAbove {n : ℕ} (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (i : Fin n) :
    Measurable (fun z : Fin (n+1) → ℝ => h i (z (k.succAbove i))) :=
  (hh_meas i).comp (continuous_apply (k.succAbove i)).measurable

/-- For a fixed coordinate index `i`, the set `{z | u i ≤ h i (z (k.succAbove i))}` is
measurable. -/
lemma measurableSet_bwSet_iInter {n : ℕ} (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (u : Fin n → ℝ) :
    MeasurableSet (⋂ i, {z : Fin (n+1) → ℝ | u i ≤ h i (z (k.succAbove i))}) :=
  MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_h_comp_succAbove k h hh_meas i)

theorem measurableSet_bwSet {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i)) (hcl : IsClosed C) (u : Fin n → ℝ) :
    MeasurableSet (Work.BW.bwSet C k h u) := by
  by_cases hu : ∀ i, 0 ≤ u i
  · rw [bwSet_of_forall_nonneg _ _ _ hu]
    exact hcl.measurableSet.inter (measurableSet_bwSet_iInter k h hh_meas u)
  · rw [bwSet_of_not _ _ _ hu]
    exact MeasurableSet.empty

end Work.BW

end

/- SOURCE: Submission.Work.BW.lcJoint_aemeasurable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped ENNReal
open MeasureTheory Set

theorem lcJoint_aemeasurable {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i)) (hcl : IsClosed C) (s : ℝ) :
    AEMeasurable (Function.uncurry (Work.BW.lcJoint C k h s))
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := by
  apply Measurable.aemeasurable
  have hA : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) p.1) :=
    (measurable_const.indicator ((hcl.preimage (continuous_insertNth k s)).measurableSet)).comp
      measurable_fst
  have hB : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i, lcInd (h i (p.1 i)) (p.2 i)) := by
    apply Finset.measurable_prod
    intro i _
    exact measurable_lcInd.comp
      (((hh_meas i).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  rw [show Function.uncurry (Work.BW.lcJoint C k h s) = fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) p.1)
        * ∏ i, lcInd (h i (p.1 i)) (p.2 i) from by funext p; rfl]
  exact hA.mul hB

end Work.BW

end

/- SOURCE: Submission.Work.BW.layerCakeReduction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-! ## Elementary layer-cake facts -/

lemma lintegral_indicator_one' {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) :
    (∫⁻ a, Set.indicator s (fun _ => (1 : ℝ≥0∞)) a ∂μ) = μ s := by
  rw [lintegral_indicator hs (f := fun _ => (1 : ℝ≥0∞))]
  rw [show (∫⁻ a in s, (fun _ => (1 : ℝ≥0∞)) a ∂μ) = (∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ) from by
    apply lintegral_congr
    intro a
    rfl]
  rw [setLIntegral_const, one_mul]

lemma lcInd_integral (c : ℝ) : ∫⁻ u : ℝ, lcInd c u = ENNReal.ofReal c := by
  have h1 : (∫⁻ u : ℝ, lcInd c u)
      = ∫⁻ u : ℝ, (Set.Icc 0 c).indicator (fun _ => (1 : ℝ≥0∞)) u := by
    apply lintegral_congr; intro u; simp [lcInd]
  rw [h1, lintegral_indicator_one' measurableSet_Icc, Real.volume_Icc, sub_zero]

lemma lcWeight_eq_ofReal {n : ℕ} (h : Fin n → ℝ → ℝ) (hh_nn : ∀ i x, 0 ≤ h i x)
    (y : Fin n → ℝ) : lcWeight h y = ENNReal.ofReal (∏ i, h i (y i)) := by
  rw [lcWeight, ENNReal.ofReal_prod_of_nonneg (fun i _ => hh_nn i (y i))]

lemma lcWeight_integral {n : ℕ} (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (y : Fin n → ℝ) :
    lcWeight h y = ∫⁻ u : Fin n → ℝ, ∏ i, lcInd (h i (y i)) (u i) := by
  simp only [lcWeight]
  have key : (∫⁻ u : Fin n → ℝ, ∏ i, lcInd (h i (y i)) (u i))
      = ∏ i, ∫⁻ t : ℝ, lcInd (h i (y i)) t := by
    simp only [volume_pi]
    exact lintegral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun i t => lcInd (h i (y i)) t) (fun i => (measurable_lcInd_left _).aemeasurable)
  rw [key]
  simp only [lcInd_integral]

lemma lcWeight_lintegral {n : ℕ} (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_nn : ∀ i x, 0 ≤ h i x) (hh_int : ∀ i, Integrable (h i)) :
    (∫⁻ y : Fin n → ℝ, lcWeight h y) = ENNReal.ofReal (∏ i, ∫ t : ℝ, h i t) := by
  have key : (∫⁻ y : Fin n → ℝ, lcWeight h y)
      = ∏ i, ∫⁻ t : ℝ, ENNReal.ofReal (h i t) := by
    simp only [lcWeight]
    simp only [volume_pi]
    exact lintegral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun i t => ENNReal.ofReal (h i t))
      (fun i => (ENNReal.measurable_ofReal.comp (hh_meas i)).aemeasurable)
  rw [key]
  rw [show (∏ i, ∫⁻ t : ℝ, ENNReal.ofReal (h i t))
        = ∏ i, ENNReal.ofReal (∫ t : ℝ, h i t) from by
      apply Finset.prod_congr rfl
      intro i _
      exact (ofReal_integral_eq_lintegral_ofReal (hh_int i) (ae_of_all _ (hh_nn i))).symm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun t => hh_nn i t))]

/-! ## Pointwise identities -/

lemma indicator_one_eq_ofReal {α : Type*} (s : Set α) (y : α) :
    Set.indicator s (fun _ => (1 : ℝ≥0∞)) y
      = ENNReal.ofReal (Set.indicator s (fun _ => (1 : ℝ)) y) := by
  by_cases h : y ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

lemma indicator_one_mul_eq {α : Type*} (s : Set α) (g : α → ℝ) (y : α) :
    Set.indicator s (fun _ => (1 : ℝ)) y * g y = Set.indicator s g y := by
  by_cases h : y ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

lemma indicator_one_mul_enn {α : Type*} (s : Set α) (g : α → ℝ) (y : α) :
    Set.indicator s (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (g y)
      = ENNReal.ofReal (Set.indicator s g y) := by
  have h0 : 0 ≤ Set.indicator s (fun _ => (1 : ℝ)) y := by
    by_cases h : y ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  rw [indicator_one_eq_ofReal, ← ENNReal.ofReal_mul h0, indicator_one_mul_eq]

lemma indicator_one_mul_indicator_one {α : Type*} (s t : Set α) (y : α) :
    Set.indicator s (fun _ => (1 : ℝ≥0∞)) y * Set.indicator t (fun _ => (1 : ℝ≥0∞)) y
      = Set.indicator (s ∩ t) (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases hs : y ∈ s <;> by_cases ht : y ∈ t <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht]

lemma prod_lcInd_eq_indicator {n : ℕ} (h : Fin n → ℝ → ℝ) (u y : Fin n → ℝ) :
    (∏ i, lcInd (h i (y i)) (u i))
      = Set.indicator {y : Fin n → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)}
          (fun _ => (1 : ℝ≥0∞)) y := by
  have hprod : (∏ i, lcInd (h i (y i)) (u i))
      = if ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i) then (1 : ℝ≥0∞) else 0 := by
    simp only [lcInd_apply]
    rw [Finset.prod_boole]
    simp
  rw [hprod]
  by_cases hP : ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)
  · rw [if_pos hP, Set.indicator_of_mem
      (show y ∈ {y : Fin n → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)} from hP)]
  · rw [if_neg hP, Set.indicator_of_notMem
      (show y ∉ {y : Fin n → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)} from hP)]

lemma lcJoint_eq_indicator {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) (s : ℝ) (u y : Fin n → ℝ) :
    lcJoint C k h s y u
      = Set.indicator {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u}
          (fun _ => (1 : ℝ≥0∞)) y := by
  have hT : {y : Fin n → ℝ | Fin.insertNth k s y ∈ C}
        ∩ {y : Fin n → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ h i (y i)}
      = {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u} := by
    rw [bwSet_slice C k h s u]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [lcJoint, prod_lcInd_eq_indicator, indicator_one_mul_indicator_one, hT]

lemma lcJoint_integral {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i)) (hcl : IsClosed C) (s : ℝ)
    (u : Fin n → ℝ) :
    ∫⁻ y : Fin n → ℝ, lcJoint C k h s y u
      = (volume : Measure (Fin n → ℝ)) {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u} := by
  have hT : MeasurableSet {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u} :=
    (measurableSet_bwSet C k h hh_meas hcl u).preimage (continuous_insertNth k s).measurable
  rw [show (∫⁻ y : Fin n → ℝ, lcJoint C k h s y u)
        = ∫⁻ y : Fin n → ℝ,
            Set.indicator {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u}
              (fun _ => (1 : ℝ≥0∞)) y from by
      apply lintegral_congr; intro y; exact lcJoint_eq_indicator C k h s u y]
  exact lintegral_indicator_one' hT

/-! ## The layer-cake identity for `lcFl` -/

lemma lcJoint_integral_factor {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i)) (s : ℝ) (y : Fin n → ℝ) :
    Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) y * lcWeight h y
      = ∫⁻ u : Fin n → ℝ, lcJoint C k h s y u := by
  have hne : Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} (fun _ => (1 : ℝ≥0∞)) y ≠ ∞ := by
    by_cases hh : Fin.insertNth k s y ∈ C <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hh]
  rw [lcWeight_integral h hh_meas y, ← lintegral_const_mul' _ _ hne]
  simp only [lcJoint]

lemma lcFl_eq_vol {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hcl : IsClosed C) (s : ℝ) :
    lcFl C k h s
      = ∫⁻ u : Fin n → ℝ, (volume : Measure (Fin n → ℝ))
          {y : Fin n → ℝ | Fin.insertNth k s y ∈ bwSet C k h u} := by
  rw [lcFl]
  rw [show (∫⁻ y : Fin n → ℝ, Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}
              (fun _ => (1 : ℝ≥0∞)) y * lcWeight h y)
        = ∫⁻ y : Fin n → ℝ, ∫⁻ u : Fin n → ℝ, lcJoint C k h s y u from by
      apply lintegral_congr; intro y; exact lcJoint_integral_factor C k h hh_meas s y]
  rw [lintegral_lintegral_swap (f := fun y u => lcJoint C k h s y u)
    (lcJoint_aemeasurable C k h hh_meas hcl s)]
  apply lintegral_congr
  intro u
  exact lcJoint_integral C k h hh_meas hcl s u

/-! ## Finiteness and the real-valued integral -/

lemma lcFl_ne_top {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hh_nn : ∀ i x, 0 ≤ h i x)
    (hh_int : ∀ i, Integrable (h i)) (s : ℝ) : lcFl C k h s ≠ ⊤ := by
  have hb : lcFl C k h s ≤ ∫⁻ y : Fin n → ℝ, lcWeight h y := by
    rw [lcFl]
    apply lintegral_mono
    intro y
    by_cases hy : Fin.insertNth k s y ∈ C <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  rw [lcWeight_lintegral h hh_meas hh_nn hh_int] at hb
  exact ne_of_lt (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)

lemma lcFl_toReal {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1)) (h : Fin n → ℝ → ℝ)
    (hh_nn : ∀ i x, 0 ≤ h i x) (hh_meas : ∀ i, Measurable (h i))
    (hcl : IsClosed C) (s : ℝ) :
    (lcFl C k h s).toReal
      = ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i) := by
  have hR : MeasurableSet {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} :=
    (hcl.preimage (continuous_insertNth k s)).measurableSet
  have hFl : lcFl C k h s
      = ∫⁻ y : Fin n → ℝ, ENNReal.ofReal
          (Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}
            (fun z => ∏ i, h i (z i)) y) := by
    rw [lcFl]
    apply lintegral_congr
    intro y
    rw [lcWeight_eq_ofReal h hh_nn y]
    exact indicator_one_mul_enn {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}
      (fun z => ∏ i, h i (z i)) y
  have hnn : 0 ≤ᵐ[volume] (fun y : Fin n → ℝ =>
      Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}
        (fun z => ∏ i, h i (z i)) y) :=
    ae_of_all _ (fun y => by
      by_cases hy : Fin.insertNth k s y ∈ C <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy,
          Finset.prod_nonneg (fun i _ => hh_nn i (y i))])
  have haes : AEStronglyMeasurable (fun y : Fin n → ℝ =>
      Set.indicator {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}
        (fun z => ∏ i, h i (z i)) y) :=
    (Measurable.indicator
      (Finset.measurable_prod _ (fun i _ => (hh_meas i).comp (measurable_pi_apply i)))
      hR).aestronglyMeasurable
  rw [hFl, ← integral_eq_lintegral_of_nonneg_ae hnn haes]
  exact integral_indicator hR

/-! ## The theorem -/

theorem layerCakeReduction {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hconv : Convex ℝ C) (hsym : C = -C) (hcl : IsClosed C)
    (h : Fin n → ℝ → ℝ) (hh_even : ∀ i x, h i (-x) = h i x)
    (hh_anti : ∀ i, AntitoneOn (h i) (Set.Ici 0))
    (hh_nn : ∀ i x, 0 ≤ h i x) (hh_meas : ∀ i, Measurable (h i))
    (hh_int : ∀ i, MeasureTheory.Integrable (h i))
    (unweighted : ∀ D : Set (Fin (n+1) → ℝ), Convex ℝ D → D = -D →
      AntitoneOn (fun s : ℝ => (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        {x | Fin.insertNth k s x ∈ D}) (Set.Ici 0)) :
    AntitoneOn (fun s : ℝ =>
      ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i)) (Set.Ici 0) := by
  have hmono : AntitoneOn (fun s => lcFl C k h s) (Set.Ici 0) := by
    intro a ha b hb hab
    change lcFl C k h b ≤ lcFl C k h a
    rw [lcFl_eq_vol C k h hh_meas hcl a, lcFl_eq_vol C k h hh_meas hcl b]
    apply lintegral_mono
    intro u
    exact (unweighted (bwSet C k h u) (bwSet_convex C k h hh_even hh_anti hconv u)
      (bwSet_neg C k h hh_even hsym u)) ha hb hab
  have hfin : ∀ s ∈ Set.Ici 0, lcFl C k h s ≠ ⊤ :=
    fun s _ => lcFl_ne_top C k h hh_meas hh_nn hh_int s
  have hfuneq : (fun s : ℝ => ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i))
      = fun s => (lcFl C k h s).toReal := by
    funext s
    exact (lcFl_toReal C k h hh_nn hh_meas hcl s).symm
  rw [hfuneq]
  intro a ha b hb hab
  change (lcFl C k h b).toReal ≤ (lcFl C k h a).toReal
  exact ENNReal.toReal_mono (hfin a ha) (hmono ha hb hab)

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sliceIntegralEven -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set
open scoped ENNReal

theorem sliceIntegralEven {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hsym : C = -C) (hcl : IsClosed C) (h : Fin n → ℝ → ℝ)
    (hh_even : ∀ i x, h i (-x) = h i x) (hh_meas : ∀ i, Measurable (h i)) :
    ∀ s : ℝ, ∫ y in {x : Fin n → ℝ | Fin.insertNth k (-s) x ∈ C}, ∏ i, h i (y i)
        = ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i) := by
  intro s
  have hmp : MeasurePreserving (fun x : Fin n → ℝ => -x) volume volume :=
    Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))
  have hemb : MeasurableEmbedding (fun x : Fin n → ℝ => -x) :=
    measurableEmbedding_neg (α := Fin n → ℝ)
  have hneg : ∀ y : Fin n → ℝ,
      (Fin.insertNth k (-s) (-y) : Fin (n+1) → ℝ) = -(Fin.insertNth k s y : Fin (n+1) → ℝ) := by
    intro y
    exact Fin.insertNth_binop (α := fun _ => ℝ) (fun _ (a : ℝ) _ => -a) k s s y (0 : Fin n → ℝ)
  have hmem : ∀ z : Fin (n+1) → ℝ, -z ∈ C ↔ z ∈ C := by
    intro z
    have h1 : -z ∈ -C ↔ z ∈ C := by rw [Set.mem_neg, neg_neg]
    rw [← hsym] at h1
    exact h1
  have hpre : (fun x : Fin n → ℝ => -x) ⁻¹' {x : Fin n → ℝ | Fin.insertNth k (-s) x ∈ C}
      = {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [hneg x]
    exact hmem (Fin.insertNth k s x)
  have hg_even : ∀ x : Fin n → ℝ, (∏ i, h i ((-x) i)) = ∏ i, h i (x i) := by
    intro x
    simp only [Pi.neg_apply]
    exact Finset.prod_congr rfl (fun i _ => hh_even i (x i))
  have key := hmp.setIntegral_preimage_emb hemb (fun y : Fin n → ℝ => ∏ i, h i (y i))
      {x : Fin n → ℝ | Fin.insertNth k (-s) x ∈ C}
  rw [hpre] at key
  rw [← key]
  exact integral_congr_ae (Filter.Eventually.of_forall hg_even)

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerSliceMeasurable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory

/-- Vaaler slice measurability: for a closed set `C ⊆ ℝ^{n+1}` and measurable weight
functions `h i : ℝ → ℝ`, the slice integral
`s ↦ ∫ y in {x | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i)`
is a measurable function of `s`.

The slice set is measured in the `k`-th coordinate; `Fin.insertNth k s x` inserts `s`
in position `k` and fills the remaining `n` coordinates with `x`, so the slice is
`{x | Fin.insertNth k s x ∈ C}`.  The integrand depends on `x` only, so it is the
indicator of a measurable set times a measurable function of `x`; uncurrying the
resulting expression in `(x, s)` gives a jointly measurable function, and the Bochner
integral over the first variable of a jointly measurable function is measurable in the
second variable (`MeasureTheory.StronglyMeasurable.integral_prod_left`). -/
theorem vaalerSliceMeasurable {n : ℕ} (C : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hcl : IsClosed C) (h : Fin n → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) :
    Measurable (fun s : ℝ => ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i)) := by
  classical
  -- Each slice is a closed, hence measurable, subset of `Fin n → ℝ`.
  have hS : ∀ s : ℝ, MeasurableSet {x : Fin n → ℝ | Fin.insertNth k s x ∈ C} :=
    fun s => hcl.measurableSet.preimage (by fun_prop)
  -- The weight `x ↦ ∏ i, h i (x i)` is measurable.
  have hG : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i, h i (p.1 i)) := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    exact (hh_meas i).comp (by fun_prop)
  -- Indicator of the slice condition times the weight, as a function of `(x, s)`.
  have hjoint : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      (if Fin.insertNth k p.2 p.1 ∈ C then ∏ i, h i (p.1 i) else (0:ℝ))) :=
    Measurable.ite (hcl.measurableSet.preimage (by fun_prop)) hG measurable_const
  have hkey : (fun s : ℝ => ∫ y in {x : Fin n → ℝ | Fin.insertNth k s x ∈ C}, ∏ i, h i (y i))
      = fun s : ℝ => ∫ y : Fin n → ℝ, (fun p : (Fin n → ℝ) × ℝ =>
          (if Fin.insertNth k p.2 p.1 ∈ C then ∏ i, h i (p.1 i) else (0:ℝ))) (y, s) := by
    funext s
    rw [← MeasureTheory.integral_indicator (hS s)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rw [Set.indicator_apply]
    by_cases hy : Fin.insertNth k s y ∈ C <;> simp [hy]
  rw [hkey]
  exact hjoint.stronglyMeasurable.integral_prod_left.measurable

end Work.BW

end

/- SOURCE: Submission.Work.BW.peakSetAeEqIcc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set

/-- For an even function `U`, `U` only depends on `|x|`. -/
private lemma bwLocal133_U_abs_eq {U : ℝ → ℝ} (hU_even : ∀ x, U (-x) = U x) (x : ℝ) : U |x| = U x := by
  rcases lt_or_ge 0 x with h | h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos h, hU_even x]

/-- The superlevel set `{x | t ≤ U x}` of an even function `U` which is antitone on `[0,∞)`
and tends to `-∞` at `+∞` is, up to a null set, the symmetric interval `[-r, r]`. -/
lemma peakSetAeEqIcc {U : ℝ → ℝ} (hU_even : ∀ x, U (-x) = U x)
    (hU_anti : AntitoneOn U (Set.Ici 0))
    (hU_small : ∀ t > 0, ∃ Y, ∀ y, Y ≤ y → U y < t) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 ≤ r ∧ {x : ℝ | t ≤ U x} =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] Set.Icc (-r) r := by
  classical
  obtain ⟨Y, hY⟩ := hU_small t ht
  -- `T` is the part of the superlevel set lying in `[0,∞)`.
  set T : Set ℝ := {y | 0 ≤ y ∧ t ≤ U y} with hT
  have hTbdd : BddAbove T := by
    refine ⟨Y, ?_⟩
    intro y hy
    by_contra hcon
    rw [not_le] at hcon
    exact absurd (hY y (le_of_lt hcon)) (not_lt.mpr hy.2)
  -- `r` is the (finite) supremum of `T`.
  let r : ℝ := sSup T
  have hmemT_le : ∀ y ∈ T, y ≤ r := by
    intro y hy
    exact le_csSup hTbdd hy
  have hr_nonneg : 0 ≤ r := by
    rcases T.eq_empty_or_nonempty with hempty | hne
    · rw [show r = sSup T from rfl, hempty, Real.sSup_empty]
    · obtain ⟨y, hy⟩ := hne
      have h0T : (0:ℝ) ∈ T := by
        refine ⟨le_refl 0, ?_⟩
        exact le_trans hy.2 (hU_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.1) hy.1)
      exact le_csSup hTbdd h0T
  -- `T` is an initial segment of `[0,∞)`: everything below `r` (and nonnegative) lies in `T`.
  have hmemT_of_lt : ∀ y, 0 ≤ y → y < r → y ∈ T := by
    intro y hy0 hyr
    have hyr' : y < sSup T := hyr
    have hne : T.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Real.sSup_empty] at hyr'
      linarith
    obtain ⟨z, hzT, hyz⟩ := exists_lt_of_lt_csSup hne hyr'
    refine ⟨hy0, ?_⟩
    exact le_trans hzT.2 (hU_anti (mem_Ici.mpr hy0) (mem_Ici.mpr hzT.1) (le_of_lt hyz))
  -- The superlevel set is exactly `{x | |x| ∈ T}`.
  have hA_eq : {x : ℝ | t ≤ U x} = {x : ℝ | |x| ∈ T} := by
    ext x
    constructor
    · intro hx
      refine ⟨abs_nonneg x, ?_⟩
      rwa [bwLocal133_U_abs_eq hU_even x]
    · intro hx
      have h2 : t ≤ U |x| := hx.2
      rwa [bwLocal133_U_abs_eq hU_even x] at h2
  have hIcc_eq : Set.Icc (-r) r = {x : ℝ | |x| ≤ r} := by
    ext x
    show -r ≤ x ∧ x ≤ r ↔ |x| ≤ r
    rw [abs_le]
  -- The two sides differ only where `|x| = r`, i.e. on `{-r, r}`.
  have hsub : symmDiff {x : ℝ | |x| ∈ T} {x : ℝ | |x| ≤ r} ⊆ ({-r, r} : Set ℝ) := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hmemT_le |x| h1) h2
    · have hle : |x| ≤ r := h1
      have habs : |x| = r := by
        by_contra hne
        exact h2 (hmemT_of_lt |x| (abs_nonneg x) (lt_of_le_of_ne hle hne))
      rcases (abs_eq hr_nonneg).mp habs with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hfin : ({-r, r} : Set ℝ).Finite := Set.finite_insert.mpr (Set.finite_singleton r)
  have hnull : (MeasureTheory.volume : MeasureTheory.Measure ℝ) ({-r, r} : Set ℝ) = 0 :=
    hfin.measure_zero _
  have hae : {x : ℝ | |x| ∈ T} =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] {x : ℝ | |x| ≤ r} := by
    rw [← MeasureTheory.measure_symmDiff_eq_zero_iff]
    exact measure_mono_null hsub hnull
  refine ⟨r, hr_nonneg, ?_⟩
  rw [hA_eq, hIcc_eq]
  exact hae

end Work.BW

end

/- SOURCE: Submission.Work.BW.integrableStepPeak -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set

lemma integrableStepPeak {φ U : ℝ → ℝ} (hφ : Measurable φ) (hU : Measurable U)
    (hU_nn : ∀ x, 0 ≤ U x) (hint : MeasureTheory.Integrable (fun x => φ x * U x)) :
    MeasureTheory.Integrable
      (Function.uncurry (fun x t : ℝ => if 0 < t ∧ t ≤ U x then φ x else (0:ℝ)))
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  classical
  set f : ℝ × ℝ → ℝ :=
    Function.uncurry (fun x t : ℝ => if 0 < t ∧ t ≤ U x then φ x else (0:ℝ)) with hf_def
  set A : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc (0:ℝ) (U p.1)} with hA_def
  have hA : MeasurableSet A := by
    rw [hA_def]
    simpa using (measurableSet_region_between_oc (f := fun _ : ℝ => (0:ℝ)) (g := U)
      measurable_const hU MeasurableSet.univ)
  have hmem : ∀ x t : ℝ, ((x, t) ∈ A) ↔ (0 < t ∧ t ≤ U x) := by
    intro x t
    rw [hA_def]
    simp
  have hf_eq : f = A.indicator (fun p : ℝ × ℝ => φ p.1) := by
    funext p
    obtain ⟨x, t⟩ := p
    rw [hf_def, Function.uncurry_apply_pair]
    simp only [Set.indicator_apply, hmem x t]
  have hf_meas : Measurable f := by
    rw [hf_eq]
    exact (hφ.comp measurable_fst).indicator hA
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  set c : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal ‖φ p.1‖ with hc_def
  have hc_meas : Measurable c := by
    rw [hc_def]
    exact ENNReal.measurable_ofReal.comp (hφ.norm.comp measurable_fst)
  have hF_eq : (fun p : ℝ × ℝ => ENNReal.ofReal ‖f p‖) = A.indicator c := by
    funext p
    obtain ⟨x, t⟩ := p
    rw [hf_eq, Set.indicator_apply]
    by_cases h : (x, t) ∈ A <;> simp [h, hc_def]
  have hAEM : AEMeasurable (A.indicator c)
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
    (hc_meas.indicator hA).aemeasurable
  have hinner : ∀ x : ℝ, ∫⁻ t, (A.indicator c) (x, t) ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
      = ENNReal.ofReal ‖φ x‖ * ENNReal.ofReal (U x) := by
    intro x
    have hpt : (fun t : ℝ => (A.indicator c) (x, t))
        = (Set.Ioc (0:ℝ) (U x)).indicator (fun _ => ENNReal.ofReal ‖φ x‖) := by
      funext t
      simp only [Set.indicator_apply, hmem x t, Set.mem_Ioc]
      by_cases h : 0 < t ∧ t ≤ U x <;> simp [h, hc_def]
    rw [hpt, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
    simp
  have hint' : ∫⁻ x, ENNReal.ofReal ‖φ x * U x‖ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) < ⊤ :=
    (hasFiniteIntegral_iff_norm (fun x : ℝ => φ x * U x)).mp hint.hasFiniteIntegral
  calc
    ∫⁻ p, ENNReal.ofReal ‖f p‖
        ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        = ∫⁻ p, (A.indicator c) p
            ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
          rw [hF_eq]
    _ = ∫⁻ x, ∫⁻ t, (A.indicator c) (x, t)
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
          lintegral_prod _ hAEM
    _ = ∫⁻ x, ENNReal.ofReal ‖φ x‖ * ENNReal.ofReal (U x)
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
          lintegral_congr hinner
    _ = ∫⁻ x, ENNReal.ofReal (‖φ x‖ * U x) ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
          lintegral_congr (fun x => (ENNReal.ofReal_mul (norm_nonneg (φ x))).symm)
    _ = ∫⁻ x, ENNReal.ofReal ‖φ x * U x‖ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
          lintegral_congr (fun x => by rw [norm_mul, Real.norm_of_nonneg (hU_nn x)])
    _ < ⊤ := hint'

end Work.BW

end

/- SOURCE: Submission.Work.BW.phiIntegralNonpos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Filter
open scoped Topology

namespace Work.BW

lemma phiIntegralNonpos {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hint : MeasureTheory.Integrable φ)
    (hpeak : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, φ x ≤ 0) :
    ∫ x, φ x ≤ 0 := by
  have hF : ∀ᶠ a : ℝ in atTop,
      AEStronglyMeasurable (fun x => (Set.Icc (-a) a).indicator φ x) (volume : Measure ℝ) :=
    Filter.Eventually.of_forall (fun a => (hφ.indicator measurableSet_Icc).aestronglyMeasurable)
  have hbound : ∀ᶠ a : ℝ in atTop,
      ∀ᵐ x ∂(volume : Measure ℝ), ‖(Set.Icc (-a) a).indicator φ x‖ ≤ ‖φ x‖ :=
    Filter.Eventually.of_forall
      (fun a => Filter.Eventually.of_forall (fun x => norm_indicator_le_norm_self _ _))
  have hlim : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun a : ℝ => (Set.Icc (-a) a).indicator φ x) atTop (𝓝 (φ x)) :=
    Filter.Eventually.of_forall (fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |x|] with a ha
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp ha))])
  have hmain := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (F := fun a x => (Set.Icc (-a) a).indicator φ x) (f := φ) (bound := fun x => ‖φ x‖)
    hF hbound hint.norm hlim
  simp only [integral_indicator measurableSet_Icc] at hmain
  exact le_of_tendsto hmain (Filter.eventually_atTop.mpr ⟨0, fun a ha => hpeak a ha⟩)

end Work.BW

end

/- SOURCE: Submission.Work.BW.peakedWeightOneDim -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Peaked weight, one-dimensional form

If `φ` has non-positive integral over every symmetric interval `[-a,a]` (`a ≥ 0`) and
`W` is a non-negative, even, measurable weight which is antitone on `[0,∞)`, then
`∫ φ x * W x ≤ 0`.

The proof decomposes `W = c + U` where `c = sInf (W '' [0,∞))` is the limit of `W` at
`+∞` and `U = W - c ≥ 0` is a "tail-vanishing" weight.  For the tail-vanishing weight we
use the layer-cake identity `U x = ∫ t, 1_{0 < t ≤ U x} dt`, exchange the order of
integration (Fubini/Tonelli) and observe that each slice `{x | t ≤ U x}` is, up to a null
set, a symmetric interval `[-r,r]` on which `φ` has non-positive integral.
-/

namespace Work.BW

open MeasureTheory Set

/-- The tail value `sInf (W '' [0,∞))` of a non-negative, even weight antitone on `[0,∞)`
is non-negative, is a lower bound for `W`, and is approached along `+∞`. -/
lemma sInf_tail_props {W : ℝ → ℝ} (hW_even : ∀ x, W (-x) = W x)
    (hW_anti : AntitoneOn W (Set.Ici 0)) (hW_nn : ∀ x, 0 ≤ W x) :
    0 ≤ sInf (W '' Set.Ici 0) ∧ (∀ x, sInf (W '' Set.Ici 0) ≤ W x) ∧
    (∀ t > 0, ∃ Y, ∀ y, Y ≤ y → W y - sInf (W '' Set.Ici 0) < t) := by
  have hne : (W '' Set.Ici 0).Nonempty := ⟨W 0, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddBelow (W '' Set.Ici 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, -, rfl⟩; exact hW_nn y
  have hc_nn : 0 ≤ sInf (W '' Set.Ici 0) := le_csInf hne (by rintro _ ⟨y,-,rfl⟩; exact hW_nn y)
  refine ⟨hc_nn, ?_, ?_⟩
  · intro x
    have hxabs : W |x| = W x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hW_even x]
    have hx : W |x| ∈ W '' Set.Ici 0 := ⟨|x|, Set.mem_Ici.mpr (abs_nonneg x), rfl⟩
    have h2 : sInf (W '' Set.Ici 0) ≤ W |x| := csInf_le hbdd hx
    rwa [hxabs] at h2
  · intro t ht
    have hlt : sInf (W '' Set.Ici 0) < sInf (W '' Set.Ici 0) + t := by linarith
    obtain ⟨w, hw_mem, hw_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
    obtain ⟨y0, hy0, rfl⟩ := hw_mem
    refine ⟨max y0 0, fun y hy => ?_⟩
    have hy_y0 : y0 ≤ y := le_trans (le_max_left _ _) hy
    have hy_nn : 0 ≤ y := le_trans (le_max_right _ _) hy
    have hmono : W y ≤ W y0 := hW_anti hy0 (Set.mem_Ici.mpr hy_nn) hy_y0
    have : W y < sInf (W '' Set.Ici 0) + t := lt_of_le_of_lt hmono hw_lt
    linarith

/-- For a positive level `t`, the integral of `φ` over the superlevel set `{x | t ≤ U x}`
of an even weight `U` antitone on `[0,∞)` (with `U → 0` at `+∞`) is non-positive, because
that set is a.e. a symmetric interval `[-r,r]`. -/
lemma integral_peakSet_nonpos {φ U : ℝ → ℝ} (hU_even : ∀ x, U (-x) = U x)
    (hU_anti : AntitoneOn U (Set.Ici 0))
    (hU_small : ∀ t > 0, ∃ Y, ∀ y, Y ≤ y → U y < t)
    (hpeak : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, φ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    ∫ x in {x : ℝ | t ≤ U x}, φ x ≤ 0 := by
  obtain ⟨r, hr, hae⟩ := peakSetAeEqIcc hU_even hU_anti hU_small ht
  rw [setIntegral_congr_set hae]
  exact hpeak r hr

/-- Core case: the weight `U` is non-negative, even, antitone on `[0,∞)` and vanishes at
`+∞`.  Then `∫ φ x * U x ≤ 0`. -/
lemma tail_core {φ U : ℝ → ℝ} (hφ_meas : Measurable φ) (hU_meas : Measurable U)
    (hU_even : ∀ x, U (-x) = U x) (hU_anti : AntitoneOn U (Set.Ici 0))
    (hU_nn : ∀ x, 0 ≤ U x) (hU_small : ∀ t > 0, ∃ Y, ∀ y, Y ≤ y → U y < t)
    (hint : Integrable (fun x => φ x * U x))
    (hpeak : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, φ x ≤ 0) :
    ∫ x, φ x * U x ≤ 0 := by
  have hprod := integrableStepPeak hφ_meas hU_meas hU_nn hint
  have hpoint : ∀ x, (∫ t, (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ))) = φ x * U x := by
    intro x
    have hfun : (fun t : ℝ => (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ)))
        = (Set.Ioc 0 (U x)).indicator (fun _ => φ x) := by
      funext t; by_cases h : 0 < t ∧ t ≤ U x <;> simp [Set.indicator, h]
    rw [hfun, integral_indicator_const (φ x) measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (hU_nn x), smul_eq_mul]
    ring
  have h1 : (fun x => φ x * U x) =ᵐ[volume]
      (fun x => ∫ t, (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ))) := by
    filter_upwards with x using (hpoint x).symm
  rw [integral_congr_ae h1,
      integral_integral_swap (f := fun x t : ℝ => if 0 < t ∧ t ≤ U x then φ x else (0:ℝ)) hprod]
  apply integral_nonpos
  intro t
  change (∫ x, (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ))) ≤ 0
  by_cases ht : 0 < t
  · have hset : (fun x : ℝ => (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ)))
        = ({x : ℝ | t ≤ U x}).indicator φ := by
      funext x; by_cases hx : t ≤ U x <;> simp [Set.indicator, hx, ht]
    rw [hset, integral_indicator (measurableSet_le measurable_const hU_meas)]
    exact integral_peakSet_nonpos hU_even hU_anti hU_small hpeak ht
  · have hzero : (fun x : ℝ => (if 0 < t ∧ t ≤ U x then φ x else (0:ℝ))) = fun _ => 0 := by
      funext x; simp [ht]
    rw [hzero]; simp

theorem peakedWeightOneDim {φ W : ℝ → ℝ} (hφ_meas : Measurable φ) (hW_meas : Measurable W)
    (hW_even : ∀ x, W (-x) = W x) (hW_anti : AntitoneOn W (Set.Ici 0))
    (hW_nn : ∀ x, 0 ≤ W x) (hint : MeasureTheory.Integrable (fun x => φ x * W x))
    (hpeak : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, φ x ≤ 0) :
    ∫ x, φ x * W x ≤ 0 := by
  obtain ⟨hc_nn, hW_ge, hW_small⟩ := sInf_tail_props hW_even hW_anti hW_nn
  set c : ℝ := sInf (W '' Set.Ici 0) with hc
  have hU_nn : ∀ x, 0 ≤ W x - c := fun x => sub_nonneg.mpr (hW_ge x)
  have hU_even : ∀ x, W (-x) - c = W x - c := fun x => by rw [hW_even x]
  have hU_anti : AntitoneOn (fun x => W x - c) (Set.Ici 0) :=
    fun a ha b hb hab => sub_le_sub_right (hW_anti ha hb hab) c
  have hU_meas : Measurable (fun x => W x - c) := hW_meas.sub measurable_const
  by_cases hc0 : c = 0
  · have hUI : Integrable (fun x => φ x * (W x - c)) := by
      refine hint.congr ?_
      filter_upwards with x; rw [hc0]; ring
    have hcore := tail_core hφ_meas hU_meas hU_even hU_anti hU_nn hW_small hUI hpeak
    simpa [hc0] using hcore
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    -- in this case `W ≥ c > 0`, so `φ` is integrable
    have hint_abs : Integrable (fun x => |φ x| * W x) := by
      refine hint.norm.congr ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn x)]
    have hbound_int : Integrable (fun x => |φ x| * W x / c) := by
      have hh := hint_abs.mul_const (1/c)
      simpa [div_eq_mul_inv, one_div] using hh
    have hphi_int : Integrable φ := by
      refine Integrable.mono' hbound_int hφ_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, le_div_iff₀ hcpos]
      exact mul_le_mul_of_nonneg_left (hW_ge x) (abs_nonneg (φ x))
    have hpeak_inf : ∫ x, φ x ≤ 0 := phiIntegralNonpos hφ_meas hphi_int hpeak
    have h2 : Integrable (fun x => φ x * c) := hphi_int.mul_const c
    have hUI : Integrable (fun x => φ x * (W x - c)) := by
      have h3 : Integrable ((fun x => φ x * W x) - (fun x => φ x * c)) := hint.sub h2
      refine h3.congr ?_
      filter_upwards with x
      simp only [Pi.sub_apply]; ring
    have hcore := tail_core hφ_meas hU_meas hU_even hU_anti hU_nn hW_small hUI hpeak
    calc ∫ x, φ x * W x = ∫ x, (φ x * (W x - c) + φ x * c) := by
          apply integral_congr_ae; filter_upwards with x; ring
      _ = (∫ x, φ x * (W x - c)) + (∫ x, φ x * c) := integral_add hUI h2
      _ ≤ 0 + 0 := add_le_add hcore (by
            have hh : ∫ x, φ x * c = (∫ x, φ x) * c := integral_mul_const c φ
            rw [hh]; exact mul_nonpos_of_nonpos_of_nonneg hpeak_inf hc_nn)
      _ = 0 := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerFubiniSliceG -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace Work.BW

/-- Fubini/slicing identity for a product of coordinate functions, sliced along an
arbitrary coordinate `j : Fin (n+1)`.

The change of variables is the measure-preserving equivalence
`Fin.insertNthEquiv` / `MeasurableEquiv.piFinSuccAbove`, which identifies
`Fin (n+1) → ℝ` with `ℝ × (Fin n → ℝ)` by splitting off the coordinate `j`.
The product `∏ k, g k (u k)` factors as `g j (u j) * ∏ i, g (j.succAbove i) (u (j.succAbove i))`
(`Fin.prod_univ_succAbove`), whose integrability follows from
`Integrable.fintype_prod`; then Tonelli/Fubini on the product measure gives the
iterated integral over the slice `t ↦ {x | Fin.insertNth j t x ∈ U}`. -/
theorem vaalerFubiniSliceG {n : ℕ} (U : Set (Fin (n+1) → ℝ)) (j : Fin (n+1))
    (hU : MeasurableSet U) (g : Fin (n+1) → ℝ → ℝ) (hg_meas : ∀ k, Measurable (g k))
    (hg_int : ∀ k, MeasureTheory.Integrable (g k)) :
    ∫ u in U, ∏ k, g k (u k)
      = ∫ t, g j t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, g (j.succAbove i) (y i) := by
  classical
  let e : (Fin (n+1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => g j p.1 * ∏ i, g (j.succAbove i) (p.2 i)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  -- The inverse of `e` inserts the `j`-th coordinate back.
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.insertNth j p.1 p.2 := by
    intro p
    funext k
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  -- The full product factors through the slice coordinates.
  have hFcomp : (fun u : Fin (n+1) → ℝ => F (e u)) = (fun u => ∏ k, g k (u k)) := by
    funext u
    change g j (u j) * ∏ i, g (j.succAbove i) (u (j.succAbove i)) = ∏ k, g k (u k)
    rw [Fin.prod_univ_succAbove (fun k => g k (u k)) j]
  have hprod : Integrable (fun u : Fin (n+1) → ℝ => ∏ k, g k (u k)) :=
    Integrable.fintype_prod (μ := fun _ : Fin (n+1) => (volume : Measure ℝ)) (f := g)
      (fun k => hg_int k)
  have hcomp : (F ∘ e) = (fun u : Fin (n+1) → ℝ => ∏ k, g k (u k)) := by
    funext u; exact congrFun hFcomp u
  have hFint : Integrable F :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (hcomp.symm ▸ hprod)
  -- The slice set in the product coordinates.
  set S : Set (ℝ × (Fin n → ℝ)) := {p | Fin.insertNth j p.1 p.2 ∈ U} with hSdef
  have hS : e '' U = S := by
    rw [hSdef]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : Fin.insertNth j ((e u).1) ((e u).2) = u := by
        rw [← he_symm (e u)]
        exact MeasurableEquiv.symm_apply_apply e u
      change Fin.insertNth j (e u).1 (e u).2 ∈ U
      rw [h1]; exact hu
    · intro hp
      refine ⟨Fin.insertNth j p.1 p.2, hp, ?_⟩
      rw [← he_symm p]
      exact MeasurableEquiv.apply_symm_apply e p
  have hSmeas : MeasurableSet S := by
    rw [← hS]
    exact e.measurableEmbedding.measurableSet_image.mpr hU
  have hSint : Integrable (S.indicator F) := hFint.indicator hSmeas
  -- Pointwise description of the `t`-slice of the indicator.
  have hinner : ∀ t : ℝ, ∫ x, S.indicator F (t, x)
      = g j t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, g (j.succAbove i) (y i) := by
    intro t
    have hslice_meas : MeasurableSet {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} :=
      hU.preimage (continuous_const.finInsertNth j continuous_id).measurable
    have h1 : (fun x : Fin n → ℝ => S.indicator F (t, x))
        = (fun x => g j t * ({x : Fin n → ℝ | Fin.insertNth j t x ∈ U}.indicator
            (fun y => ∏ i, g (j.succAbove i) (y i)) x)) := by
      funext x
      have hx : (t, x) ∈ S ↔ x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} := by
        rw [hSdef]; simp
      by_cases hc : x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hx.mpr hc)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (fun hh => hc (hx.mp hh))]
        simp
    rw [h1, integral_const_mul, integral_indicator hslice_meas]
  have hFub : ∫ p in S, F p
      = ∫ t, g j t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, g (j.succAbove i) (y i) := by
    rw [← integral_indicator hSmeas]
    rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl]
    rw [integral_prod (fun p : ℝ × (Fin n → ℝ) => S.indicator F p) hSint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hinner
  calc ∫ u in U, ∏ k, g k (u k)
      = ∫ u in U, F (e u) := by rw [hFcomp]
      _ = ∫ p in e '' U, F p := (he.setIntegral_image_emb e.measurableEmbedding F U).symm
      _ = ∫ p in S, F p := by rw [hS]
      _ = ∫ t, g j t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, g (j.succAbove i) (y i) := hFub

end Work.BW

end

/- SOURCE: Submission.Work.BW.logConcaveEvenAntitone -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- An even, log-concave function `ℝ → ℝ≥0∞` is non-increasing on `[0, ∞)`.

The proof uses that the super-level sets `{z | f z ≥ t}` are convex (a convex
combination of two points above `t` is again above `t`, by log-concavity and
`t ^ λ * t ^ (1 - λ) = t`), and that a convex set which is symmetric about `0`
contains the whole interval between a point and its mirror image. -/
theorem logConcaveEvenAntitone {f : ℝ → ENNReal} (heven : ∀ x, f (-x) = f x)
    (hlog : ∀ x y (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      f (lam * x + (1 - lam) * y) ≥ f x ^ lam * f y ^ (1 - lam)) :
    AntitoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · -- case `y = 0`: then also `x = 0`
    have hy' : y = 0 := hy0.symm
    subst hy'
    have hx0 : x = 0 := le_antisymm hxy hx
    subst hx0
    rfl
  · -- case `0 < y`
    set lam : ℝ := (y + x) / (2 * y) with hlamdef
    have hlam0 : 0 ≤ lam := by
      rw [hlamdef]; exact div_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := by
      rw [hlamdef, div_le_one (by linarith)]; linarith
    have hcomb : lam * y + (1 - lam) * (-y) = x := by
      rw [hlamdef]; field_simp; ring
    have h := hlog y (-y) lam hlam0 hlam1
    rw [hcomb, heven y] at h
    have hrpow : f y ^ lam * f y ^ (1 - lam) = f y := by
      rw [← ENNReal.rpow_add_of_nonneg lam (1 - lam) hlam0 (by linarith),
        show lam + (1 - lam) = 1 by ring, ENNReal.rpow_one]
    rw [hrpow] at h
    exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.sliceVolume_neg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The volume of a slice of a negation-symmetric set is even in the slice coordinate.

For `D ⊆ ℝ^{n+1}` with `D = -D` and a fixed coordinate `k`, the `L¹`-volume of the slice
`{x | insertNth k s x ∈ D}` does not depend on the sign of `s`: the coordinatewise negation
`x ↦ -x` on `ℝⁿ` is a measure-preserving bijection carrying the slice at `-s` onto the slice
at `s`. -/
theorem sliceVolume_neg {n : ℕ} {D : Set (Fin (n + 1) → ℝ)} (hsym : D = -D) (k : Fin (n + 1))
    (s : ℝ) :
    MeasureTheory.volume {x : Fin n → ℝ | Fin.insertNth k (-s) x ∈ D}
      = MeasureTheory.volume {x : Fin n → ℝ | Fin.insertNth k s x ∈ D} := by
  -- `D` is negation invariant.
  have hmem : ∀ y : Fin (n + 1) → ℝ, (y ∈ D) ↔ (-y ∈ D) := fun y =>
    ⟨fun h => Set.mem_neg.mp (hsym ▸ h), fun h => hsym.symm ▸ Set.mem_neg.mpr h⟩
  -- Inserting `s` into the negated tuple equals negating the tuple with `-s` inserted.
  have hneg : ∀ x : Fin n → ℝ,
      Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k s (-x)
        = -Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k (-s) x := by
    intro x
    have h := Fin.insertNth_sub (α := fun _ : Fin (n + 1) => ℝ) k (0 : ℝ) (-s)
      (0 : Fin n → ℝ) x
    simpa using h
  -- The slice at `-s` is the preimage of the slice at `s` under `x ↦ -x`.
  have hpre : (fun x : Fin n → ℝ => -x) ⁻¹'
        {x : Fin n → ℝ | Fin.insertNth k s x ∈ D}
      = {x : Fin n → ℝ | Fin.insertNth k (-s) x ∈ D} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hneg x]
    exact (hmem (Fin.insertNth k (-s) x)).symm
  -- `x ↦ -x` preserves `volume`.
  have hmp : ∀ S : Set (Fin n → ℝ),
      MeasureTheory.volume ((fun x : Fin n → ℝ => -x) ⁻¹' S) = MeasureTheory.volume S := by
    intro S
    have h1 := MeasureTheory.Measure.le_map_apply (μ := MeasureTheory.volume)
      (f := fun x : Fin n → ℝ => -x) measurable_neg.aemeasurable S
    rw [MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume] at h1
    have h2 := MeasureTheory.Measure.le_map_apply (μ := MeasureTheory.volume)
      (f := fun x : Fin n → ℝ => -x) measurable_neg.aemeasurable
      ((fun x : Fin n → ℝ => -x) ⁻¹' S)
    rw [MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume] at h2
    have hTT : (fun x : Fin n → ℝ => -x) ⁻¹' ((fun x : Fin n → ℝ => -x) ⁻¹' S) = S := by
      ext x; simp
    rw [hTT] at h2
    exact le_antisymm h1 h2
  rw [← hpre]
  exact hmp {x : Fin n → ℝ | Fin.insertNth k s x ∈ D}

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerFubiniSlice -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace Work.BW

theorem vaalerFubiniSlice {n : ℕ} (U : Set (Fin (n+1) → ℝ)) (j : Fin (n+1))
    (hU : MeasurableSet U) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφint : MeasureTheory.Integrable φ)
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_int : ∀ i, MeasureTheory.Integrable (h i))
    (hprod : MeasureTheory.Integrable (fun u : Fin (n+1) → ℝ => φ (u j) * ∏ i, h i (u (j.succAbove i)))) :
    ∫ u in U, φ (u j) * ∏ i, h i (u (j.succAbove i))
      = ∫ t, φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := by
  let e : (Fin (n+1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => φ p.1 * ∏ i, h i (p.2 i)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have hFcomp : (fun u : Fin (n+1) → ℝ => F (e u))
      = (fun u => φ (u j) * ∏ i, h i (u (j.succAbove i))) := by
    funext u
    simp [F, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_apply]
  have hFint : Integrable F := by
    refine (he.integrable_comp_emb e.measurableEmbedding (g := F)).mp ?_
    rw [show (F ∘ e) = (fun u : Fin (n+1) → ℝ => φ (u j) * ∏ i, h i (u (j.succAbove i)))
      from hFcomp]
    exact hprod
  set S : Set (ℝ × (Fin n → ℝ)) := {p | Fin.insertNth j p.1 p.2 ∈ U} with hSdef
  have hS : e '' U = S := by
    rw [hSdef]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : Fin.insertNth j ((e u).1) ((e u).2) = u := by
        funext k
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      change Fin.insertNth j ((e u).1) ((e u).2) ∈ U
      rw [h1]; exact hu
    · intro hp
      refine ⟨Fin.insertNth j p.1 p.2, hp, ?_⟩
      have h2 : Fin.insertNth j p.1 p.2 = e.symm p := by
        ext k
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      rw [h2]; simp
  have hSmeas : MeasurableSet S := hS ▸ (e.measurableEmbedding.measurableSet_image.mpr hU)
  have hSint : Integrable (Set.indicator S F) := hFint.indicator hSmeas
  have hinner : ∀ t : ℝ, ∫ x, Set.indicator S F (t, x)
      = φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := by
    intro t
    have hslice_meas : MeasurableSet {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} :=
      hU.preimage (continuous_const.finInsertNth j continuous_id).measurable
    have h1 : (fun x : Fin n → ℝ => Set.indicator S F (t, x))
        = (fun x => φ t * Set.indicator {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}
            (fun y => ∏ i, h i (y i)) x) := by
      funext x
      have hx : (t, x) ∈ S ↔ x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} := by
        rw [hSdef]; simp
      by_cases hc : x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hx.mpr hc)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (fun hh => hc (hx.mp hh))]
        simp
    rw [h1, integral_const_mul, integral_indicator hslice_meas]
  have hFub : ∫ p in S, F p
      = ∫ t, φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := by
    rw [← integral_indicator hSmeas]
    rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl]
    rw [integral_prod (fun p : ℝ × (Fin n → ℝ) => Set.indicator S F p) hSint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hinner
  calc ∫ u in U, φ (u j) * ∏ i, h i (u (j.succAbove i))
      = ∫ u in U, F (e u) := by rw [hFcomp]
      _ = ∫ p in e '' U, F p :=
            (MeasurePreserving.setIntegral_image_emb he e.measurableEmbedding F U).symm
      _ = ∫ p in S, F p := by rw [hS]
      _ = ∫ t, φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := hFub

end Work.BW

end

/- SOURCE: Submission.Work.BW.sliceFubiniIntegrable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace Work.BW

theorem sliceFubiniIntegrable {n : ℕ} (U : Set (Fin (n+1) → ℝ)) (j : Fin (n+1))
    (hU : MeasurableSet U) (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_int : MeasureTheory.Integrable φ)
    (h : Fin n → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_int : ∀ i, MeasureTheory.Integrable (h i)) :
    MeasureTheory.Integrable (fun t : ℝ => φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i)) ∧
    (∫ u in U, φ (u j) * ∏ i, h i (u (j.succAbove i)))
      = ∫ t, φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := by
  classical
  -- The measure-preserving equivalence splitting off the `j`-th coordinate.
  let e : (Fin (n+1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  -- The integrand transported to the product space.
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => φ p.1 * ∏ i, h i (p.2 i)
  have hGint : Integrable (fun y : Fin n → ℝ => ∏ i, h i (y i)) :=
    Integrable.fintype_prod (fun i => hh_int i)
  have hFint : Integrable F := hφ_int.mul_prod hGint
  have hFcomp : (fun u : Fin (n+1) → ℝ => F (e u))
      = (fun u => φ (u j) * ∏ i, h i (u (j.succAbove i))) := by
    funext u
    simp [F, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_apply]
  -- Integrability of the full integrand on `Fin (n+1) → ℝ`.
  have hprod : Integrable (fun u : Fin (n+1) → ℝ => φ (u j) * ∏ i, h i (u (j.succAbove i))) := by
    rw [← hFcomp]
    exact (he.integrable_comp_emb e.measurableEmbedding (g := F)).mpr hFint
  -- The slice set in the product coordinates.
  set S : Set (ℝ × (Fin n → ℝ)) := {p | Fin.insertNth j p.1 p.2 ∈ U} with hSdef
  have hSmeas : MeasurableSet S :=
    hU.preimage (continuous_fst.finInsertNth j continuous_snd).measurable
  have hSint : Integrable (S.indicator F) := hFint.indicator hSmeas
  -- Pointwise description of the `t`-slice of the indicator.
  have hinner : ∀ t : ℝ, ∫ x, S.indicator F (t, x)
      = φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i) := by
    intro t
    have hslice_meas : MeasurableSet {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} :=
      hU.preimage (continuous_const.finInsertNth j continuous_id).measurable
    have h1 : (fun x : Fin n → ℝ => S.indicator F (t, x))
        = (fun x => φ t * Set.indicator {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}
            (fun y => ∏ i, h i (y i)) x) := by
      funext x
      have hx : (t, x) ∈ S ↔ x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U} := by
        rw [hSdef]; simp
      by_cases hc : x ∈ {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hx.mpr hc)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (fun hh => hc (hx.mp hh))]
        simp
    rw [h1, integral_const_mul, integral_indicator hslice_meas]
  -- Integrability of the sliced function, from Fubini applied to the indicator.
  have hB : Integrable (fun t : ℝ =>
      φ t * ∫ y in {x : Fin n → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, h i (y i)) :=
    hSint.integral_prod_left |>.congr (Filter.Eventually.of_forall hinner)
  exact ⟨hB, vaalerFubiniSlice U j hU φ hφ_meas hφ_int h hh_meas hh_int hprod⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.peakedDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open scoped ENNReal

namespace Work.BW

/-- The 1-D Gaussian density `exp (-π x²)` (the density of `gaussianReal 0 ⟨1/(2π)⟩`). -/
noncomputable def gd : ℝ → ℝ := fun x => Real.exp (-(Real.pi * x ^ 2))

/-- The 1-D uniform density of the unit interval `[-1/2, 1/2]`. -/
noncomputable def ud : ℝ → ℝ := Set.indicator (Set.Icc (-1/2 : ℝ) (1/2)) (fun _ => (1 : ℝ))

lemma gd_meas : Measurable gd := by unfold gd; fun_prop

lemma gd_even (x : ℝ) : gd (-x) = gd x := by unfold gd; rw [neg_sq]

lemma gd_nn (x : ℝ) : 0 ≤ gd x := by unfold gd; positivity

lemma gd_anti : AntitoneOn gd (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold gd
  apply Real.exp_le_exp.mpr
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

lemma gd_int : Integrable gd := by
  have h := integrable_exp_neg_mul_sq (b := Real.pi) Real.pi_pos
  have h2 : Integrable (fun x : ℝ => Real.exp (-(Real.pi * x ^ 2))) := by
    simpa [neg_mul] using h
  exact h2

lemma integral_gd : ∫ x, gd x = 1 := by
  have h := integral_gaussian Real.pi
  rw [div_self (ne_of_gt Real.pi_pos), Real.sqrt_one] at h
  simp only [gd]
  convert h using 2
  ring_nf

lemma ud_meas : Measurable ud := by
  unfold ud; exact measurable_const.indicator measurableSet_Icc

lemma ud_even (x : ℝ) : ud (-x) = ud x := by
  unfold ud
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h : x ∈ Set.Icc (-1/2 : ℝ) (1/2)
  · have h' : -x ∈ Set.Icc (-1/2 : ℝ) (1/2) := by
      simp only [Set.mem_Icc] at h ⊢; exact ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [if_pos h', if_pos h]
  · have h' : -x ∉ Set.Icc (-1/2 : ℝ) (1/2) := by
      intro hh; apply h
      simp only [Set.mem_Icc] at hh ⊢; exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    rw [if_neg h', if_neg h]

lemma ud_nn (x : ℝ) : 0 ≤ ud x := by
  unfold ud
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma ud_anti : AntitoneOn ud (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold ud
  by_cases hb' : b ≤ (1/2 : ℝ)
  · have ha' : a ≤ (1/2 : ℝ) := le_trans hab hb'
    rw [Set.indicator_of_mem (show a ∈ Set.Icc (-1/2 : ℝ) (1/2) from ⟨by linarith [ha], ha'⟩),
        Set.indicator_of_mem (show b ∈ Set.Icc (-1/2 : ℝ) (1/2) from ⟨by linarith [hb], hb'⟩)]
  · have hb'' : b ∉ Set.Icc (-1/2 : ℝ) (1/2) := by intro h; exact hb' h.2
    rw [Set.indicator_of_notMem hb'']
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) a

lemma ud_int : Integrable ud := by
  rw [ud, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)


lemma gaussianPDFReal_gd (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (⟨1/(2*Real.pi), by positivity⟩ : NNReal) x = gd x := by
  show (Real.sqrt (2 * Real.pi * ((⟨1/(2*Real.pi), by positivity⟩ : NNReal) : ℝ)))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * ((⟨1/(2*Real.pi), by positivity⟩ : NNReal) : ℝ)))
      = Real.exp (-(Real.pi * x ^ 2))
  have hsqrt : Real.sqrt (2 * Real.pi * (1/(2*Real.pi))) = 1 := by
    have h : (2:ℝ) * Real.pi * (1/(2*Real.pi)) = 1 := by field_simp
    rw [h, Real.sqrt_one]
  have hden : (2:ℝ) * (1/(2*Real.pi)) = 1/Real.pi := by field_simp
  rw [hsqrt, inv_one, one_mul, hden, sub_zero]
  congr 1
  field_simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerOneDimPeaked -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Vaaler's one-dimensional peaked-function bound

For `a ≥ 0` we show that the Gaussian bump `x ↦ exp(-π x²)` has integral over `[-a, a]`
at most the measure of `[-a, a] ∩ [-1/2, 1/2]`, i.e. at most the integral of the
indicator of the unit interval `[-1/2, 1/2]` over `[-a, a]`.

Both sides reduce to `2 * min a (1/2)`:

* the right hand side is exactly the measure `|[-a,a] ∩ [-1/2,1/2]| = 2 * min a (1/2)`;
* the left hand side is bounded by `min (2a) 1 = 2 * min a (1/2)`, since `exp (-π x²) ≤ 1`
  gives the bound `2a`, while monotonicity together with the Gaussian integral
  `∫ x, exp (-π x²) = 1` gives the bound `1`.
-/

namespace Work.BW

open MeasureTheory

/-- The full Gaussian integral in the normalisation used by Vaaler:
`∫ x : ℝ, exp (-π x²) = 1`. -/
private lemma bwLocal143_integral_exp_neg_pi_sq :
    ∫ x : ℝ, Real.exp (-(Real.pi * x^2)) = 1 := by
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  rw [← h]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  simp only [neg_mul]

/-- The right hand side of the inequality: the integral of the indicator of `[-1/2, 1/2]`
over `[-a, a]` is the measure of the intersection, equal to `2 * min a (1/2)`. -/
private lemma bwLocal143_indicatorIcc_integral (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in Set.Icc (-a) a, (Set.Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ => (1:ℝ)) x
      = 2 * min a (1/2) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one, MeasureTheory.Measure.real]
  rw [Set.Icc_inter_Icc, max_neg_neg]
  rw [Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by have := le_min ha (show (0:ℝ) ≤ 1/2 by norm_num); linarith)]
  ring

/-- The left hand side is at most `2 * min a (1/2)`. -/
private lemma bwLocal143_exp_integral_le (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2)) ≤ 2 * min a (1/2) := by
  have he : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-(Real.pi * x^2)))
      (Set.Icc (-a) a) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hg : MeasureTheory.IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Icc (-a) a) :=
    Continuous.integrableOn_Icc continuous_const
  have h2a : ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2)) ≤ 2 * a := by
    have hmono : ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2))
        ≤ ∫ x in Set.Icc (-a) a, (1:ℝ) :=
      MeasureTheory.setIntegral_mono_on he hg measurableSet_Icc
        (fun x _ => by rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg x])
    refine hmono.trans (le_of_eq ?_)
    rw [MeasureTheory.setIntegral_const]
    simp only [smul_eq_mul, mul_one, MeasureTheory.Measure.real, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have h1 : ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2)) ≤ 1 := by
    rw [← bwLocal143_integral_exp_neg_pi_sq]
    apply MeasureTheory.setIntegral_le_integral
    · simpa only [neg_mul] using (integrable_exp_neg_mul_sq Real.pi_pos)
    · filter_upwards with x
      exact Real.exp_nonneg _
  have key : min (2*a) 1 = 2 * min a (1/2) := by
    rcases lt_or_ge a (1/2) with h | h
    · have h2' : 2*a ≤ 1 := by linarith
      rw [min_eq_left h2', min_eq_left (le_of_lt h)]
    · have h2' : 1 ≤ 2*a := by linarith
      rw [min_eq_right h2', min_eq_right h]
      norm_num
  exact le_trans (le_min h2a h1) (le_of_eq key)

theorem vaalerOneDimPeaked (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2))
      ≤ ∫ x in Set.Icc (-a) a, (Set.Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ => (1:ℝ)) x := by
  rw [bwLocal143_indicatorIcc_integral a ha]
  exact bwLocal143_exp_integral_le a ha

end Work.BW

end

/- SOURCE: Submission.Work.BW.existsOrthonormalComplement -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped InnerProductSpace

namespace Work.BW

/-- The inner product of two vectors in `EuclideanSpace ℝ (Fin n)`, expressed as a sum of
products of coordinates. -/
private lemma bwLocal144_bw_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, x.ofLp i * y.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Given a matrix `B` whose columns are orthonormal, construct a matrix `Bp` whose columns are
orthonormal and orthogonal to the columns of `B`. -/
theorem existsOrthonormalComplement {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : B.transpose * B = 1) :
    ∃ Bp : Matrix (Fin n) (Fin (n - k)) ℝ, Bp.transpose * Bp = 1 ∧ B.transpose * Bp = 0 := by
  classical
  -- The columns of `B`, seen as vectors of `EuclideanSpace ℝ (Fin n)`.
  let col : Fin k → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => B i j)
  -- `hB` says precisely that these columns are orthonormal.
  have hcol : Orthonormal ℝ col := by
    rw [orthonormal_iff_ite]
    intro j1 j2
    have h : inner ℝ (col j1) (col j2) = (B.transpose * B) j1 j2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm, Matrix.mul_apply, Matrix.transpose_apply, col]
    rw [h, hB, Matrix.one_apply]
  -- Extend this orthonormal family to an orthonormal basis of `EuclideanSpace ℝ (Fin n)`.
  let s : Set (Fin n) := {i | (i : ℕ) < k}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => if h : (j : ℕ) < k then col ⟨j, h⟩ else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have hcomp : s.domRestrict v = col ∘ (fun (j : s) => (⟨j.val, j.property⟩ : Fin k)) := by
      funext j
      simp only [Set.domRestrict, Function.comp_apply, v]
      have hjk : ((↑j : Fin n) : ℕ) < k := j.property
      rw [dif_pos hjk]
    rw [hcomp]
    exact hcol.comp _ (fun a b hab => by
      have h2 : ((a : Fin n) : ℕ) = ((b : Fin n) : ℕ) := by
        simpa using congrArg Fin.val hab
      exact Subtype.ext (Fin.ext h2))
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (by simp) (v := v) (s := s) hv
  -- The `n - k` remaining basis vectors, indexed by `k, k+1, …, n-1`.
  let e : Fin (n - k) → Fin n := fun t => ⟨k + t.val, by have := t.isLt; omega⟩
  have he : Function.Injective e := fun a b hab => by
    simp only [e, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  have hne : ∀ (j : Fin k) (t : Fin (n - k)),
      (⟨(j:ℕ), lt_of_lt_of_le j.isLt hk⟩ : Fin n) ≠ e t := by
    intro j t hcontra
    have h1 : (j : ℕ) = k + t.val := by
      have h2 := congrArg Fin.val hcontra
      simpa [e] using h2
    have hj : (j : ℕ) < k := j.isLt
    omega
  have hb_orth : ∀ p q : Fin n, inner ℝ (b p) (b q) = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  refine ⟨Matrix.of (fun i t => (b (e t)).ofLp i), ?_, ?_⟩
  · -- The columns of `Bp` are orthonormal.
    ext t1 t2
    have hsum : ∑ x : Fin n, (b (e t1)).ofLp x * (b (e t2)).ofLp x
        = inner ℝ (b (e t1)) (b (e t2)) := by
      rw [bwLocal144_bw_inner_eq_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [hsum, hb_orth (e t1) (e t2), Matrix.one_apply]
    exact if_congr he.eq_iff rfl rfl
  · -- The columns of `Bp` are orthogonal to the columns of `B`.
    ext j t
    have hsum : ∑ x : Fin n, B x j * (b (e t)).ofLp x = inner ℝ (col j) (b (e t)) := by
      rw [bwLocal144_bw_inner_eq_sum]
    have hcolb : col j = b ⟨(j:ℕ), lt_of_lt_of_le j.isLt hk⟩ := by
      have hjs : (⟨(j:ℕ), lt_of_lt_of_le j.isLt hk⟩ : Fin n) ∈ s := j.isLt
      have h := hb _ hjs
      rw [h]
      simp only [v]
      rw [dif_pos j.isLt]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [hsum, hcolb, hb_orth _ (e t), if_neg (hne j t)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.measurePreservingOrthogonal -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Orthogonal matrices preserve Lebesgue measure

The lemma `Work.BW.measurePreservingOrthogonal`: if `M` is a real orthogonal matrix
(`Mᵀ * M = 1`), then the linear map `u ↦ M.mulVec u` preserves Lebesgue measure on
`Fin n → ℝ`.

The measure `volume` on `Fin n → ℝ` is the product (Haar) measure.  The matrix `M` is an
isometry for the Euclidean (L²) norm, hence measure preserving; the one subtlety is that the
*default* norm on `Fin n → ℝ` is the sup norm, not the L² norm, so we transfer the statement
across the volume-preserving linear equivalence `WithLp.toLp 2` onto `EuclideanSpace ℝ (Fin n)`,
where the general theorem `LinearIsometryEquiv.measurePreserving` applies.
-/

namespace Work.BW

open MeasureTheory Matrix WithLp

/-- An orthogonal matrix preserves the sum of squares of the coordinates of a vector. -/
lemma sum_sq_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ * M = 1)
    (y : Fin n → ℝ) : ∑ i, (M.mulVec y i) ^ 2 = ∑ i, y i ^ 2 := by
  have h1 : ∑ i, (M.mulVec y i) ^ 2 = dotProduct (M.mulVec y) (M.mulVec y) := by
    simp [dotProduct, sq]
  have h2 : dotProduct (M.mulVec y) (M.mulVec y) = dotProduct y y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
      Matrix.one_mulVec]
  have h3 : dotProduct y y = ∑ i, y i ^ 2 := by
    simp [dotProduct, sq]
  rw [h1, h2, h3]

/-- The linear map `x ↦ toLp (M.mulVec (ofLp x))` on `EuclideanSpace ℝ (Fin n)` is an isometry
when `M` is orthogonal. -/
lemma norm_toLp_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ * M = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin n))‖ = ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin n))‖ ^ 2
      = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_mulVec M hM (WithLp.ofLp x)
  nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin n)),
    norm_nonneg x]

theorem measurePreservingOrthogonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose * M = 1) :
    MeasureTheory.MeasurePreserving (fun u : Fin n → ℝ => M.mulVec u)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) := by
  -- The linear map induced on the Euclidean space by `M`.
  let g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
  have hg : ∀ x, g x = WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) := by
    intro x
    show (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
        (M.mulVecLin ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) x)) =
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp x))
    rw [WithLp.coe_linearEquiv]
    rfl
  -- Package it as a linear isometry equivalence.
  let li : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometry.mk g (fun x => by rw [hg x]; exact norm_toLp_mulVec M hM x)
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    li.toLinearIsometryEquiv rfl
  have hT : ∀ x, T x = WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) := by
    intro x
    rw [LinearIsometry.toLinearIsometryEquiv_apply]
    exact hg x
  -- Conjugate by the volume preserving linear equivalences `toLp`/`ofLp`.
  have hmp : MeasureTheory.MeasurePreserving
      (fun u : Fin n → ℝ => WithLp.ofLp (T (WithLp.toLp 2 u)))
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp
      ((LinearIsometryEquiv.measurePreserving T).comp (PiLp.volume_preserving_toLp (Fin n)))
  have hfun : (fun u : Fin n → ℝ => M.mulVec u)
      = (fun u : Fin n → ℝ => WithLp.ofLp (T (WithLp.toLp 2 u))) := by
    funext u
    rw [hT (WithLp.toLp 2 u), WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  rw [hfun]
  exact hmp

end Work.BW

end

/- SOURCE: Submission.Work.BW.orthogonalParameterization -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Matrix

/-- The fixed identification `Fin k ⊕ Fin (n - k) ≃ Fin n` used to split coordinates. -/
noncomputable def orthoParamE1 {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_cancel' hk)).toEquiv

/-- The measure-preserving coordinate split `ℝⁿ ≃ ℝᵏ × ℝⁿ⁻ᵏ`. -/
noncomputable def orthoParamV {n k : ℕ} (hk : k ≤ n) :
    (Fin n → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (n - k) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (orthoParamE1 hk)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (n - k) => ℝ))

lemma orthoParamV_apply {n k : ℕ} (hk : k ≤ n) (u : Fin n → ℝ) :
    orthoParamV hk u =
      (fun i => u (orthoParamE1 hk (Sum.inl i)), fun j => u (orthoParamE1 hk (Sum.inr j))) := by
  have hg : ∀ b, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (orthoParamE1 hk)).symm u b
      = u (orthoParamE1 hk b) := by
    intro b
    rw [show (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (orthoParamE1 hk)).symm u b
        = (Equiv.piCongrLeft (fun _ : Fin n => ℝ) (orthoParamE1 hk)).symm u b from rfl,
      Equiv.piCongrLeft_symm_apply]
  unfold orthoParamV
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi_apply, hg]

lemma orthoParamV_measurePreserving {n k : ℕ} (hk : k ≤ n) :
    MeasurePreserving (orthoParamV hk) (volume : Measure (Fin n → ℝ))
      (volume : Measure ((Fin k → ℝ) × (Fin (n - k) → ℝ))) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (n - k) => ℝ)).comp
    (MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) (orthoParamE1 hk)))

/-- The `n × n` orthogonal matrix whose columns are those of `B` and `Bp`, reindexed by
`orthoParamE1`. -/
noncomputable def orthoParamM {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun p q => Sum.elim (fun i => B p i) (fun j => Bp p j) ((orthoParamE1 hk).symm q)

lemma orthoParamM_mulVec {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ) (u : Fin n → ℝ) :
    (orthoParamM hk B Bp).mulVec u =
      B.mulVec (orthoParamV hk u).1 + Bp.mulVec (orthoParamV hk u).2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Equiv.sum_comp (orthoParamE1 hk) (fun q => orthoParamM hk B Bp p q * u q),
    Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by
      simp only [orthoParamM, Sum.elim_inl, Equiv.symm_apply_apply]; rw [orthoParamV_apply])
  · exact Finset.sum_congr rfl (fun j _ => by
      simp only [orthoParamM, Sum.elim_inr, Equiv.symm_apply_apply]; rw [orthoParamV_apply])

lemma orthoParamM_transpose_mul_self {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ)
    (hB : B.transpose * B = 1) (hBp : Bp.transpose * Bp = 1) (hBo : B.transpose * Bp = 0) :
    (orthoParamM hk B Bp).transpose * (orthoParamM hk B Bp) = 1 := by
  ext q q'
  obtain ⟨a, rfl⟩ := (orthoParamE1 hk).surjective q
  obtain ⟨a', rfl⟩ := (orthoParamE1 hk).surjective q'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, orthoParamM, Equiv.symm_apply_apply]
  rcases a with i | j
  · rcases a' with i' | j'
    · simp only [Sum.elim_inl]
      rw [show (∑ x, B x i * B x i') = (B.transpose * B) i i' by
        rw [Matrix.mul_apply]; simp [Matrix.transpose_apply], hB, Matrix.one_apply,
        Matrix.one_apply]
      by_cases h : i = i'
      · simp [h]
      · have h2 : orthoParamE1 hk (Sum.inl i) ≠ orthoParamE1 hk (Sum.inl i') :=
          fun hc => h (Sum.inl_injective ((orthoParamE1 hk).injective hc))
        simp [h, h2]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : (∑ x, B x i * Bp x j') = 0 := by
        have h := congrFun (congrFun hBo i) j'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
        rw [← h]
      rw [hsum, Matrix.one_apply]
      have h2 : ¬ (orthoParamE1 hk (Sum.inl i) = orthoParamE1 hk (Sum.inr j')) :=
        fun hc => Sum.inl_ne_inr ((orthoParamE1 hk).injective hc)
      simp [h2]
  · rcases a' with i' | j'
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : (∑ x, Bp x j * B x i') = 0 := by
        have h := congrFun (congrFun hBo i') j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [hsum, Matrix.one_apply]
      have h2 : ¬ (orthoParamE1 hk (Sum.inr j) = orthoParamE1 hk (Sum.inl i')) :=
        fun hc => Sum.inr_ne_inl ((orthoParamE1 hk).injective hc)
      simp [h2]
    · simp only [Sum.elim_inr]
      rw [show (∑ x, Bp x j * Bp x j') = (Bp.transpose * Bp) j j' by
        rw [Matrix.mul_apply]; simp [Matrix.transpose_apply], hBp, Matrix.one_apply,
        Matrix.one_apply]
      by_cases h : j = j'
      · simp [h]
      · have h2 : orthoParamE1 hk (Sum.inr j) ≠ orthoParamE1 hk (Sum.inr j') :=
          fun hc => h (Sum.inr_injective ((orthoParamE1 hk).injective hc))
        simp [h, h2]

theorem orthogonalParameterization {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hk : k ≤ n)
    (hB : B.transpose * B = 1) :
    ∃ Bp : Matrix (Fin n) (Fin (n - k)) ℝ, Bp.transpose * Bp = 1 ∧ B.transpose * Bp = 0 ∧
      (∀ F : (Fin n → ℝ) → ENNReal, Measurable F →
        ∫⁻ u, F u ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) =
          ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n - k) → ℝ,
            F (B.mulVec x + Bp.mulVec y)) := by
  obtain ⟨Bp, hBp, hBo⟩ := existsOrthonormalComplement hk B hB
  refine ⟨Bp, hBp, hBo, fun F hF => ?_⟩
  have hMP : MeasurePreserving (fun u : Fin n → ℝ => (orthoParamM hk B Bp).mulVec u)
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) :=
    measurePreservingOrthogonal _ (orthoParamM_transpose_mul_self hk B Bp hB hBp hBo)
  have hV := orthoParamV_measurePreserving hk
  have hmul := orthoParamM_mulVec hk B Bp
  have hBc : Continuous (fun x : Fin k → ℝ => B.mulVec x) := by
    rw [show (fun x : Fin k → ℝ => B.mulVec x) =
        (⇑(toLin' B) : (Fin k → ℝ) → (Fin n → ℝ)) from by funext x; rw [toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hBpc : Continuous (fun y : Fin (n - k) → ℝ => Bp.mulVec y) := by
    rw [show (fun y : Fin (n - k) → ℝ => Bp.mulVec y) =
        (⇑(toLin' Bp) : (Fin (n - k) → ℝ) → (Fin n → ℝ)) from by funext y; rw [toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hG : Measurable (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) =>
      F (B.mulVec p.1 + Bp.mulVec p.2)) :=
    hF.comp ((hBc.comp continuous_fst).add (hBpc.comp continuous_snd)).measurable
  calc ∫⁻ u, F u ∂(volume : Measure (Fin n → ℝ))
      = ∫⁻ u, F ((orthoParamM hk B Bp).mulVec u) ∂(volume : Measure (Fin n → ℝ)) :=
        (hMP.lintegral_comp hF).symm
    _ = ∫⁻ u, F (B.mulVec (orthoParamV hk u).1 + Bp.mulVec (orthoParamV hk u).2)
          ∂(volume : Measure (Fin n → ℝ)) :=
        lintegral_congr (fun u => by rw [hmul u])
    _ = ∫⁻ p : (Fin k → ℝ) × (Fin (n - k) → ℝ),
          F (B.mulVec p.1 + Bp.mulVec p.2)
          ∂(volume : Measure ((Fin k → ℝ) × (Fin (n - k) → ℝ))) :=
        hV.lintegral_comp hG
    _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n - k) → ℝ, F (B.mulVec x + Bp.mulVec y) :=
        (lintegral_lintegral (μ := (volume : Measure (Fin k → ℝ)))
          (ν := (volume : Measure (Fin (n - k) → ℝ)))
          (f := fun x y => F (B.mulVec x + Bp.mulVec y)) hG.aemeasurable).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerAvgBox -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Set Filter

/-- The box `∏ᵢ [-δ/2, δ/2]` of side `δ` around the origin is contained in the metric
ball of radius `η` as soon as `δ/2 < η`.  (The metric on `Fin m → ℝ` is the sup metric, so
the distance to the origin is bounded by the largest coordinate, which is `≤ δ/2`.) -/
lemma vaalerAvgBox_box_subset_ball {m : ℕ} {δ η : ℝ} (hδ : 0 < δ) (hδη : δ/2 < η) :
    Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)) ⊆ Metric.ball (0 : Fin m → ℝ) η := by
  intro y hy
  rw [Metric.mem_ball]
  have h2 : (0:ℝ) ≤ δ/2 := by linarith
  have hle : dist y (0 : Fin m → ℝ) ≤ δ/2 := by
    rw [dist_pi_le_iff h2]
    intro i
    have hi := Set.mem_univ_pi.mp hy i
    simp only [Pi.zero_apply]
    rw [Real.dist_eq, sub_zero, abs_le]
    exact ⟨(Set.mem_Icc.mp hi).1, (Set.mem_Icc.mp hi).2⟩
  linarith

/-- Averaging estimate: if `F` is measurable and `‖F y - F 0‖ ≤ ε` on the box of side `δ`
(with `δ > 0`), then the average of `F` over the box differs from `F 0` by at most `ε`.
The volume of the box is `δ ^ m`, which cancels the normalising factor `1 / δ ^ m`. -/
lemma vaalerAvgBox_bound {m : ℕ} {F : (Fin m → ℝ) → ℝ} (hm : Measurable F) {δ ε : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ y ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)), ‖F y - F 0‖ ≤ ε) :
    ‖(1/δ^m) * (∫ y in Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)), F y) - F 0‖ ≤ ε := by
  set s : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)) with hs
  have hmeas_s : MeasurableSet s := by
    rw [hs]
    exact MeasurableSet.univ_pi (fun _ => isClosed_Icc.measurableSet)
  have hvol : volume s = ENNReal.ofReal (δ^m) := by
    rw [hs, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Icc]
    have h2 : (∏ x : Fin m, ENNReal.ofReal (δ / 2 - -(δ / 2))) = ∏ _x : Fin m, ENNReal.ofReal δ := by
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    rw [h2, Fin.prod_const, ← ENNReal.ofReal_pow (le_of_lt hδ)]
  have hvol_real : volume.real s = δ^m := by
    rw [MeasureTheory.Measure.real_def, hvol, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hδ) m)]
  have hs_top : volume s < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hs_ne : volume s ≠ ⊤ := ne_of_lt hs_top
  have hFasm : AEStronglyMeasurable F (volume.restrict s) :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hIntF : IntegrableOn F s volume :=
    IntegrableOn.of_bound hs_top hFasm (‖F 0‖ + ε) (by
      rw [MeasureTheory.ae_restrict_iff' hmeas_s]
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      have hyb := hbound y hy
      calc ‖F y‖ = ‖(F y - F 0) + F 0‖ := by ring_nf
        _ ≤ ‖F y - F 0‖ + ‖F 0‖ := norm_add_le _ _
        _ ≤ ε + ‖F 0‖ := by linarith
        _ = ‖F 0‖ + ε := by ring)
  have hIntC : IntegrableOn (fun _ : Fin m → ℝ => F 0) s volume :=
    integrableOn_const hs_ne
  have hsub_int : (∫ y in s, (F y - F 0)) = (∫ y in s, F y) - (∫ y in s, (F 0)) :=
    integral_sub hIntF hIntC
  have hconst : (∫ y in s, (F 0)) = volume.real s * F 0 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hnorm : ‖∫ y in s, (F y - F 0)‖ ≤ ε * volume.real s :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const hs_top (fun y hy => hbound y hy)
  have hkey : (1/δ^m) * (∫ y in s, F y) - F 0 = (1/δ^m) * (∫ y in s, (F y - F 0)) := by
    rw [hsub_int, hconst, hvol_real]
    set A : ℝ := ∫ y in s, F y with hA
    have hδm : δ^m ≠ 0 := pow_ne_zero m (ne_of_gt hδ)
    field_simp
  calc ‖(1/δ^m) * (∫ y in s, F y) - F 0‖
      = ‖(1/δ^m) * (∫ y in s, (F y - F 0))‖ := by rw [hkey]
    _ = (1/δ^m) * ‖∫ y in s, (F y - F 0)‖ := by
          rw [norm_mul]
          congr 1
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (1/δ^m) * (ε * volume.real s) := by
          apply mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε := by
          rw [hvol_real]
          field_simp

theorem vaalerAvgBox {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (hF : ContinuousAt F 0) (hm : Measurable F) :
    Filter.Tendsto
      (fun δ : ℝ => (1/δ^m) * ∫ y in Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)), F y)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (F 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ∀ᶠ y in nhds (0 : Fin m → ℝ), dist (F y) (F 0) < ε/2 :=
    (Metric.tendsto_nhds.mp hF) (ε/2) (by linarith)
  obtain ⟨η, hηpos, hηsub⟩ := Metric.mem_nhds_iff.mp hcont
  have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), δ ∈ Set.Ioo (0:ℝ) (2*η) := by
    rw [Set.Ioo]
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0:ℝ) < 2*η)))
  refine Filter.Eventually.mono hev ?_
  intro δ hδ
  obtain ⟨hδpos, hδlt⟩ := hδ
  have hδη : δ/2 < η := by linarith
  have hsub := vaalerAvgBox_box_subset_ball (m := m) hδpos hδη
  have hbound : ∀ y ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-(δ/2)) (δ/2)),
      ‖F y - F 0‖ ≤ ε/2 := by
    intro y hy
    have h1 : dist (F y) (F 0) < ε/2 := hηsub (hsub hy)
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    linarith
  have hmain := vaalerAvgBox_bound hm hδpos hbound
  rw [Real.dist_eq]
  rw [Real.norm_eq_abs] at hmain
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerInner_measurable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Matrix

/-- The Vaaler "inner" count
`y ↦ ∫ x, 1_{∀ i, |(B x + B' y)_i| ≤ 1/2}(x) dx` is a measurable function of `y`.

The integrand, viewed as a function of the pair `(x, y)`, is the indicator of a closed
(hence Borel measurable) set, so it is jointly measurable.  The Bochner integral of a
jointly measurable function in one variable is again measurable
(`MeasureTheory.StronglyMeasurable.integral_prod_left`). -/
theorem vaalerInner_measurable {n k m : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (Bp : Matrix (Fin n) (Fin m) ℝ) :
    Measurable (fun y : Fin m → ℝ =>
      ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) := by
  -- The affine map `p ↦ B *ᵥ p.1 + Bp *ᵥ p.2` is continuous.
  have hcont : Continuous (fun p : (Fin k → ℝ) × (Fin m → ℝ) => B.mulVec p.1 + Bp.mulVec p.2) := by
    fun_prop
  -- Hence its preimage of the closed unit box is closed, hence measurable.
  have hcl : IsClosed {p : (Fin k → ℝ) × (Fin m → ℝ) | ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2} := by
    rw [show {p : (Fin k → ℝ) × (Fin m → ℝ) | ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2}
        = ⋂ i, {p | |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2} by ext p; simp]
    exact isClosed_iInter fun i => isClosed_le (((continuous_apply i).comp hcont).abs) continuous_const
  -- The uncurried integrand is the indicator of that set, hence measurable.
  have hmeas : Measurable (fun p : (Fin k → ℝ) × (Fin m → ℝ) =>
      (if (∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2) then (1:ℝ) else 0)) := by
    have h_eq : (fun p : (Fin k → ℝ) × (Fin m → ℝ) =>
        (if (∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2) then (1:ℝ) else 0))
        = Set.indicator
            {p : (Fin k → ℝ) × (Fin m → ℝ) | ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2}
            (fun _ => (1:ℝ)) := by
      funext p
      rw [Set.indicator_apply]
      by_cases h : (∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2) <;> simp
    rw [h_eq]
    exact Measurable.indicator measurable_const hcl.measurableSet
  -- Integrate the jointly measurable integrand in `x`: the result is measurable in `y`.
  exact (hmeas.stronglyMeasurable.integral_prod_left).measurable

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerTubeLimit -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Filter
open scoped Topology Pointwise symmDiff

noncomputable section

/-- The closed cube `[-1/2, 1/2]^N` in `ℝ^N`. -/
def cube (N : ℕ) : Set (Fin N → ℝ) := Set.Icc (fun _ => -(1/2 : ℝ)) (fun _ => (1/2 : ℝ))

lemma mem_cube {N : ℕ} {w : Fin N → ℝ} : w ∈ cube N ↔ ∀ i, |w i| ≤ 1/2 := by
  simp only [cube, Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact abs_le.mpr ⟨h1 i, h2 i⟩
  · intro h
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

lemma isClosed_cube (N : ℕ) : IsClosed (cube N) := isClosed_Icc

lemma measurableSet_cube (N : ℕ) : MeasurableSet (cube N) := (isClosed_cube N).measurableSet

lemma isCompact_cube (N : ℕ) : IsCompact (cube N) := isCompact_Icc

lemma smul_cube_subset {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r • cube N ⊆ cube N := by
  intro w hw
  rw [Set.mem_smul_set] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [mem_cube] at hc ⊢
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
  calc r * |c i| ≤ 1 * (1 / 2) := mul_le_mul hr1 (hc i) (abs_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

lemma cube_add_closedBall_subset {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    cube N + Metric.closedBall 0 r ⊆ (1 + 2 * r) • cube N := by
  have hpos : (0 : ℝ) < 1 + 2 * r := by linarith
  intro u hu
  rw [Set.mem_add] at hu
  obtain ⟨c, hc, b, hb, rfl⟩ := hu
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hb
  rw [Set.mem_smul_set]
  refine ⟨(1 + 2 * r)⁻¹ • (c + b), ?_, ?_⟩
  · rw [mem_cube]
    intro i
    have h1 : |c i| ≤ 1 / 2 := (mem_cube.mp hc) i
    have h2 : |b i| ≤ r := by
      have h3 := norm_le_pi_norm b i
      rw [Real.norm_eq_abs] at h3
      linarith
    have hsum : |c i + b i| ≤ 1 / 2 + r := by
      calc |c i + b i| ≤ |c i| + |b i| := by simpa only [Real.norm_eq_abs] using norm_add_le (c i) (b i)
        _ ≤ 1 / 2 + r := by linarith
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (1 + 2 * r)⁻¹ * |c i + b i| ≤ (1 + 2 * r)⁻¹ * (1 / 2 + r) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = 1 / 2 := by
          have hh : (1 / 2 + r) = (1 + 2 * r) * (1 / 2) := by ring
          rw [hh, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]

lemma mulVec_smul {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) (x : Fin k → ℝ) :
    B.mulVec (r • x) = r • B.mulVec x := by
  rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, map_smul]

lemma continuous_mulVec {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) :
    Continuous (fun x : Fin k → ℝ => B.mulVec x) := by
  rw [show (fun x : Fin k → ℝ => B.mulVec x) = fun x => Matrix.mulVecLin B x from by
        ext x; rw [Matrix.mulVecLin_apply]]
  exact (Matrix.mulVecLin B).continuous_of_finiteDimensional

lemma preimage_smul_cube {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 < r) :
    B.mulVec ⁻¹' (r • cube n) = r • (B.mulVec ⁻¹' cube n) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_smul_set]
  constructor
  · rintro ⟨c, hc, hxc⟩
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [mulVec_smul, ← hxc, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
      exact hc
    · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  · rintro ⟨y, hy, hry⟩
    exact ⟨B.mulVec y, hy, by rw [← hry, mulVec_smul]⟩

lemma measureReal_smul {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (s : Set (Fin k → ℝ)) :
    (volume : Measure (Fin k → ℝ)).real (r • s) = r^k * (volume : Measure (Fin k → ℝ)).real s := by
  rw [Measure.real_def, Measure.real_def]
  rw [Measure.addHaar_smul_of_nonneg (volume : Measure (Fin k → ℝ)) hr]
  have hfr : Module.finrank ℝ (Fin k → ℝ) = k := by simp
  rw [hfr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr k)]

lemma measure_preimage_lt_top {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : B.transpose * B = 1)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    (volume : Measure (Fin k → ℝ)) (B.mulVec ⁻¹' K) ≠ ⊤ := by
  have hsub : B.mulVec ⁻¹' K ⊆ B.transpose.mulVec '' K := by
    intro x hx
    exact ⟨B.mulVec x, hx, by rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]⟩
  have hcomp : IsCompact (B.transpose.mulVec '' K) := hK.image (continuous_mulVec B.transpose)
  exact ne_top_of_le_ne_top hcomp.measure_lt_top.ne (measure_mono hsub)

lemma isCompact_shift_cube {N : ℕ} (z : Fin N → ℝ) :
    IsCompact {u : Fin N → ℝ | u + z ∈ cube N} := by
  have h : {u : Fin N → ℝ | u + z ∈ cube N} = (fun v : Fin N → ℝ => v - z) '' cube N := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hu; exact ⟨u + z, hu, by simp⟩
    · rintro ⟨v, hv, rfl⟩; simpa using hv
  rw [h]
  exact (isCompact_cube N).image (by continuity)

lemma symmDiff_shift_cube_subset {N : ℕ} {z : Fin N → ℝ} (hz : 0 < ‖z‖) (hz4 : ‖z‖ < 1/4) :
    {u : Fin N → ℝ | u + z ∈ cube N} ∆ cube N
      ⊆ (cube N + Metric.closedBall 0 ‖z‖) \ ((1 - 4 * ‖z‖) • cube N) := by
  intro u hu
  rw [Set.mem_symmDiff] at hu
  simp only [Set.mem_setOf_eq] at hu
  obtain (⟨huSh, huc⟩ | ⟨huc, huSh⟩) := hu
  · refine ⟨?_, ?_⟩
    · rw [Set.mem_add]
      exact ⟨u + z, huSh, -z, by rw [Metric.mem_closedBall, dist_eq_norm]; simp, by simp⟩
    · intro hQ
      exact huc (smul_cube_subset (by linarith [hz4]) (by linarith [hz]) hQ)
  · refine ⟨?_, ?_⟩
    · rw [Set.mem_add]
      exact ⟨u, huc, 0, by rw [Metric.mem_closedBall]; simp, by simp⟩
    · intro hQ
      apply huSh
      rw [Set.mem_smul_set] at hQ
      obtain ⟨c, hc, hcu⟩ := hQ
      rw [mem_cube]
      intro i
      have h4 : 0 ≤ 1 - 4 * ‖z‖ := by linarith [hz4]
      have h1 : |u i| ≤ 1 / 2 - 2 * ‖z‖ := by
        rw [← hcu, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h4]
        calc (1 - 4 * ‖z‖) * |c i| ≤ (1 - 4 * ‖z‖) * (1 / 2) :=
              mul_le_mul_of_nonneg_left ((mem_cube.mp hc) i) h4
          _ = 1 / 2 - 2 * ‖z‖ := by ring
      have h2 : |z i| ≤ ‖z‖ := by
        have h3 := norm_le_pi_norm z i
        rwa [Real.norm_eq_abs] at h3
      calc |(u + z) i| = |u i + z i| := by rw [Pi.add_apply]
        _ ≤ |u i| + |z i| := by simpa only [Real.norm_eq_abs] using norm_add_le (u i) (z i)
        _ ≤ (1 / 2 - 2 * ‖z‖) + ‖z‖ := by linarith
        _ = 1 / 2 - ‖z‖ := by ring
        _ ≤ 1 / 2 := by linarith [hz]

lemma preimage_symmDiff_bound {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : B.transpose * B = 1) {z : Fin n → ℝ} (hz : ‖z‖ < 1/4) :
    (volume : Measure (Fin k → ℝ)).real
        (symmDiff (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) (B.mulVec ⁻¹' cube n))
      ≤ ((1 + 2 * ‖z‖)^k - (1 - 4 * ‖z‖)^k) *
        (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hset : B.mulVec ⁻¹' {u : Fin n → ℝ | u + 0 ∈ cube n} = B.mulVec ⁻¹' cube n := by
      simp only [add_zero, Set.setOf_mem_eq]
    rw [hset, symmDiff_self]
    simp [Measure.real_def]
  · have hzw : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hsub : {u : Fin n → ℝ | u + z ∈ cube n} ∆ cube n ⊆
        (cube n + Metric.closedBall 0 ‖z‖) \ ((1 - 4 * ‖z‖) • cube n) :=
      symmDiff_shift_cube_subset hzw hz
    have hPcomp : IsCompact (cube n + Metric.closedBall 0 ‖z‖) :=
      (isCompact_cube n).add (isCompact_closedBall (0 : Fin n → ℝ) ‖z‖)
    have hPfin : (volume : Measure (Fin k → ℝ))
        (B.mulVec ⁻¹' (cube n + Metric.closedBall 0 ‖z‖)) ≠ ⊤ :=
      measure_preimage_lt_top B hB hPcomp
    have hQclosed : IsClosed ((1 - 4 * ‖z‖) • cube n) :=
      (isCompact_cube n).smul _ |>.isClosed
    have hQsubP : (1 - 4 * ‖z‖) • cube n ⊆ cube n + Metric.closedBall 0 ‖z‖ :=
      (fun u hu => by
        rw [Set.mem_add]
        exact ⟨u, smul_cube_subset (r := 1 - 4 * ‖z‖) (by linarith [hz]) (by linarith [norm_nonneg z]) hu, 0, by simp [Metric.mem_closedBall],
          by simp⟩)
    have hPbound : (volume : Measure (Fin k → ℝ)).real
          (B.mulVec ⁻¹' (cube n + Metric.closedBall 0 ‖z‖))
        ≤ (1 + 2 * ‖z‖)^k * (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) := by
      have h1 : (volume : Measure (Fin k → ℝ)).real
            (B.mulVec ⁻¹' (cube n + Metric.closedBall 0 ‖z‖))
          ≤ (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' ((1 + 2 * ‖z‖) • cube n)) :=
        measureReal_mono (Set.preimage_mono (cube_add_closedBall_subset (norm_nonneg z)))
          (measure_preimage_lt_top B hB ((isCompact_cube n).smul _))
      rw [preimage_smul_cube B (by positivity : (0:ℝ) < 1 + 2*‖z‖),
          measureReal_smul (by positivity : (0:ℝ) ≤ 1 + 2*‖z‖)] at h1
      exact h1
    have hQeq : (volume : Measure (Fin k → ℝ)).real
          (B.mulVec ⁻¹' ((1 - 4 * ‖z‖) • cube n))
        = (1 - 4 * ‖z‖)^k * (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) := by
      rw [preimage_smul_cube B (by linarith : (0:ℝ) < 1 - 4*‖z‖),
          measureReal_smul (by linarith : (0:ℝ) ≤ 1 - 4*‖z‖)]
    calc (volume : Measure (Fin k → ℝ)).real
            (symmDiff (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) (B.mulVec ⁻¹' cube n))
        ≤ (volume : Measure (Fin k → ℝ)).real
            (B.mulVec ⁻¹' ((cube n + Metric.closedBall 0 ‖z‖) \ ((1 - 4 * ‖z‖) • cube n))) :=
          measureReal_mono (Set.preimage_mono hsub)
            (ne_top_of_le_ne_top hPfin (measure_mono (Set.preimage_mono Set.sdiff_subset)))
      _ = (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' (cube n + Metric.closedBall 0 ‖z‖))
            - (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' ((1 - 4 * ‖z‖) • cube n)) := by
          rw [Set.preimage_sdiff,
            measureReal_sdiff (Set.preimage_mono hQsubP)
              (hQclosed.preimage (continuous_mulVec B)).measurableSet hPfin]
      _ ≤ (1 + 2 * ‖z‖)^k * (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n)
            - (1 - 4 * ‖z‖)^k * (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) := by
          rw [hQeq]
          exact sub_le_sub_right hPbound _
      _ = ((1 + 2 * ‖z‖)^k - (1 - 4 * ‖z‖)^k) *
            (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) := by ring

/-- `|μ.real s - μ.real t|` is bounded by the measure of the symmetric difference. -/
lemma abs_real_sub_le_real_symmDiff {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsf : μ s ≠ ⊤) (htf : μ t ≠ ⊤) :
    |μ.real s - μ.real t| ≤ μ.real (symmDiff s t) := by
  have h1 : μ.real s = μ.real (s ∩ t) + μ.real (s \ t) :=
    (measureReal_inter_add_sdiff ht hsf).symm
  have h2 : μ.real t = μ.real (s ∩ t) + μ.real (t \ s) := by
    have h : μ.real (t ∩ s) + μ.real (t \ s) = μ.real t := measureReal_inter_add_sdiff hs htf
    exact (Set.inter_comm t s ▸ h).symm
  have hd : symmDiff s t = (s \ t) ∪ (t \ s) := by
    ext x
    rw [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff]
  have hdisj : Disjoint (s \ t) (t \ s) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => hx1.2 hx2.1)
  have h3 : μ.real (symmDiff s t) = μ.real (s \ t) + μ.real (t \ s) := by
    rw [hd, measureReal_union hdisj (ht.diff hs)
      (ne_top_of_le_ne_top hsf (measure_mono Set.sdiff_subset))
      (ne_top_of_le_ne_top htf (measure_mono Set.sdiff_subset))]
  have ha : 0 ≤ μ.real (s \ t) := measureReal_nonneg
  have hb : 0 ≤ μ.real (t \ s) := measureReal_nonneg
  rw [h1, h2, h3, abs_le]
  constructor <;> linarith

/-- The inner integral is the measure of the corresponding slice. -/
lemma integral_indicator_cube {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (z : Fin n → ℝ) :
    (∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + z) i| ≤ 1/2) then (1:ℝ) else 0))
      = (volume : Measure (Fin k → ℝ)).real
          (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) := by
  classical
  have hmeas : MeasurableSet (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) := by
    have hc : Continuous (fun x : Fin k → ℝ => B.mulVec x + z) :=
      (continuous_mulVec B).add continuous_const
    exact ((isClosed_cube n).preimage hc).measurableSet
  rw [← MeasureTheory.integral_indicator_one hmeas]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [Set.indicator_apply]
  by_cases h : (∀ i, |(B.mulVec x + z) i| ≤ 1/2)
  · have hx : x ∈ B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n} :=
      Set.mem_preimage.mpr (mem_cube.mpr h)
    rw [if_pos h, if_pos hx]
    rfl
  · have hx : x ∉ B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n} :=
      fun hc => h (mem_cube.mp (Set.mem_preimage.mp hc))
    rw [if_neg h, if_neg hx]

/-- The inner Vaaler count is continuous at `z = 0`. -/
lemma inner_continuousAt_zero {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : B.transpose * B = 1) :
    ContinuousAt (fun z : Fin n → ℝ =>
      ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + z) i| ≤ 1/2) then (1:ℝ) else 0)) 0 := by
  set F : (Fin n → ℝ) → ℝ := fun z =>
      ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + z) i| ≤ 1/2) then (1:ℝ) else 0) with hF
  change ContinuousAt F 0
  rw [Metric.continuousAt_iff]
  intro ε hε
  set V : ℝ := (volume : Measure (Fin k → ℝ)).real (B.mulVec ⁻¹' cube n) with hV
  have hFz : ∀ z, F z = (volume : Measure (Fin k → ℝ)).real
      (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) := by
    intro z
    rw [hF]
    exact integral_indicator_cube B z
  have hF0 : F 0 = V := by
    have hset : B.mulVec ⁻¹' {u : Fin n → ℝ | u + 0 ∈ cube n} = B.mulVec ⁻¹' cube n := by
      simp only [add_zero, Set.ofPred_mem_eq]
    rw [hFz 0, hset]
  have hlim : Tendsto (fun w : ℝ => ((1 + 2*w)^k - (1 - 4*w)^k) * V) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ => ((1 + 2*w)^k - (1 - 4*w)^k) * V) := by continuity
    simpa using hc.tendsto 0
  rw [Metric.tendsto_nhds] at hlim
  have hev : ∀ᶠ w : ℝ in 𝓝 0, ((1 + 2*w)^k - (1 - 4*w)^k) * V < ε := by
    filter_upwards [hlim ε hε] with w hw
    rw [Real.dist_eq, sub_zero] at hw
    exact lt_of_le_of_lt (le_abs_self _) hw
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min η (1/8), by positivity, ?_⟩
  intro z hz
  rw [dist_eq_norm, sub_zero] at hz
  have hzn : ‖z‖ < η := lt_of_lt_of_le hz (min_le_left _ _)
  have hz4 : ‖z‖ < 1/4 :=
    lt_of_lt_of_le (lt_of_lt_of_le hz (min_le_right _ _)) (by norm_num)
  have hmeas1 : MeasurableSet (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) := by
    have hc : Continuous (fun x : Fin k → ℝ => B.mulVec x + z) :=
      (continuous_mulVec B).add continuous_const
    exact ((isClosed_cube n).preimage hc).measurableSet
  have hmeas2 : MeasurableSet (B.mulVec ⁻¹' cube n) :=
    ((isClosed_cube n).preimage (continuous_mulVec B)).measurableSet
  have hfin1 : (volume : Measure (Fin k → ℝ))
      (B.mulVec ⁻¹' {u : Fin n → ℝ | u + z ∈ cube n}) ≠ ⊤ :=
    measure_preimage_lt_top B hB (isCompact_shift_cube z)
  have hfin2 : (volume : Measure (Fin k → ℝ)) (B.mulVec ⁻¹' cube n) ≠ ⊤ :=
    measure_preimage_lt_top B hB (isCompact_cube n)
  have hbound : |F z - F 0| ≤ ((1 + 2*‖z‖)^k - (1 - 4*‖z‖)^k) * V := by
    rw [hFz z, hF0, hV]
    exact (abs_real_sub_le_real_symmDiff hmeas1 hmeas2 hfin1 hfin2).trans
      (preimage_symmDiff_bound B hB hz4)
  have hlt : ((1 + 2*‖z‖)^k - (1 - 4*‖z‖)^k) * V < ε := by
    apply hη
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg z)]
    exact hzn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound hlt

theorem vaalerTubeLimit {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : B.transpose * B = 1)
    (Bp : Matrix (Fin n) (Fin (n-k)) ℝ) (hBp : Bp.transpose * Bp = 1) (hBBp : B.transpose * Bp = 0)
    (hk : k ≤ n) :
    Filter.Tendsto
      (fun δ : ℝ => (1/δ^(n-k)) * ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
        ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x) i| ≤ 1/2) then (1:ℝ) else 0))) := by
  have hmeas : Measurable (fun y : Fin (n-k) → ℝ =>
      ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) :=
    vaalerInner_measurable B Bp
  have hcont : ContinuousAt (fun y : Fin (n-k) → ℝ =>
      ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) 0 := by
    have hg : ContinuousAt (fun z : Fin n → ℝ =>
        ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + z) i| ≤ 1/2) then (1:ℝ) else 0)) 0 :=
      inner_continuousAt_zero B hB
    have hg' : ContinuousAt (fun z : Fin n → ℝ =>
        ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + z) i| ≤ 1/2) then (1:ℝ) else 0))
        ((fun y : Fin (n-k) → ℝ => Bp.mulVec y) 0) := by
      simpa only [Matrix.mulVec_zero] using hg
    exact hg'.comp (continuous_mulVec Bp).continuousAt
  have hRHS : (∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x) i| ≤ 1/2) then (1:ℝ) else 0))
      = (fun y : Fin (n-k) → ℝ =>
          ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) 0 := by
    simp [Matrix.mulVec_zero]
  rw [hRHS]
  exact vaalerAvgBox _ hcont hmeas

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sectionReduction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MeasureTheory Matrix

section SectionFactor

open scoped MatrixOrder

/-- **Matrix factorisation.**  If `Aᵀ * A` is invertible (i.e. `A` has full column rank) then `A`
factors as `A = B * S` with `Bᵀ * B = 1` (orthonormal columns) and `S` invertible with
`S.det = √(Aᵀ * A).det`.

The construction takes `S` to be the positive semidefinite square root of the Gram matrix
`Aᵀ * A` and `B = A * S⁻¹`; then `Bᵀ * B = S⁻¹ (Aᵀ A) S⁻¹ = S⁻¹ S S S⁻¹ = 1`. -/
theorem sectionFactor {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (hA : (A.transpose * A).det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin k) ℝ, ∃ S : Matrix (Fin k) (Fin k) ℝ,
      B.transpose * B = 1 ∧ A = B * S ∧ S.det = Real.sqrt (A.transpose * A).det ∧ S.det ≠ 0 := by
  classical
  have hG : (A.transpose * A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    have hc : Aᴴ = A.transpose := by ext i j; simp [Matrix.conjTranspose_apply]
    rwa [hc] at h
  set S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (A.transpose * A) with hS
  have hS2 : S * S = A.transpose * A := by
    rw [hS]
    have := CFC.sq_sqrt (A.transpose * A)
    simpa [sq] using this
  have hSt : Sᵀ = S := by
    rw [hS]
    have h : IsSelfAdjoint (CFC.sqrt (A.transpose * A)) :=
      IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have h' : (CFC.sqrt (A.transpose * A))ᴴ = CFC.sqrt (A.transpose * A) := h
    simpa using h'
  have hSsig : S.det * S.det = (A.transpose * A).det := by
    rw [← Matrix.det_mul, hS2]
  have hSdet_ne : S.det ≠ 0 := fun h => hA (by rw [← hSsig]; simp [h])
  have hSdet_eq : S.det = Real.sqrt (A.transpose * A).det := by
    rw [hS]
    have := Matrix.PosSemidef.det_sqrt hG
    simpa using this
  have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet_ne)
  have h2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet_ne)
  refine ⟨A * S⁻¹, S, ?_, ?_, hSdet_eq, hSdet_ne⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt]
    calc (S⁻¹ * Aᵀ) * (A * S⁻¹)
        = S⁻¹ * (Aᵀ * (A * S⁻¹)) := by rw [Matrix.mul_assoc (S⁻¹) Aᵀ (A * S⁻¹)]
      _ = S⁻¹ * ((Aᵀ * A) * S⁻¹) := by rw [← Matrix.mul_assoc Aᵀ A S⁻¹]
      _ = S⁻¹ * ((S * S) * S⁻¹) := by rw [hS2]
      _ = S⁻¹ * (S * (S * S⁻¹)) := by rw [Matrix.mul_assoc S S S⁻¹]
      _ = S⁻¹ * (S * 1) := by rw [h2]
      _ = S⁻¹ * S := by rw [Matrix.mul_one]
      _ = 1 := h1
  · rw [Matrix.mul_assoc, h1, Matrix.mul_one]

end SectionFactor

/-- **Change of variables for an invertible matrix.**  For `S : Matrix (Fin k) (Fin k) ℝ` with
`S.det ≠ 0` and any measurable `g`, the integral of `g ∘ (fun x ↦ S *ᵥ x)` against Lebesgue
measure on `ℝᵏ` is `|S.det|⁻¹` times the integral of `g`.

This is `Real.map_matrix_volume_pi_eq_smul_volume_pi` composed with `MeasureTheory.integral_map`
and `MeasureTheory.integral_smul_measure`. -/
theorem integral_comp_mulVec {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.det ≠ 0)
    (g : (Fin k → ℝ) → ℝ) (hg : Measurable g) :
    ∫ x : Fin k → ℝ, g (S *ᵥ x) = |S.det|⁻¹ * ∫ x : Fin k → ℝ, g x := by
  have hφ : AEMeasurable (Matrix.toLin' S) (volume : Measure (Fin k → ℝ)) :=
    ((Matrix.toLin' S).continuous_of_finiteDimensional.measurable).aemeasurable
  calc ∫ x : Fin k → ℝ, g (S *ᵥ x)
      = ∫ x : Fin k → ℝ, g ((Matrix.toLin' S) x) := by simp [Matrix.toLin'_apply]
    _ = ∫ y : Fin k → ℝ, g y ∂(Measure.map (Matrix.toLin' S) volume) :=
        (integral_map hφ hg.aestronglyMeasurable).symm
    _ = ∫ y : Fin k → ℝ, g y ∂(ENNReal.ofReal |S.det⁻¹| • volume) := by
        rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hS]
    _ = (ENNReal.ofReal |S.det⁻¹|).toReal * ∫ y : Fin k → ℝ, g y := by
        rw [integral_smul_measure, smul_eq_mul]
    _ = |S.det|⁻¹ * ∫ y : Fin k → ℝ, g y := by
        rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

/-- **Section reduction.**  For a real `n × k` matrix `A` whose Gram matrix `Aᵀ * A` is invertible,
there is an `n × k` matrix `B` with orthonormal columns (`Bᵀ * B = 1`) such that the volume of
`{x : ℝᵏ | |(A x)ᵢ| ≤ 1/2 for all i}` equals `(det (Aᵀ * A))^{-1/2}` times the volume of
`{z : ℝᵏ | |(B z)ᵢ| ≤ 1/2 for all i}`.

Indeed, writing `A = B * S` with `S` invertible (`sectionFactor`), the left-hand side is the
integral of `1_C ∘ (fun x ↦ A *ᵥ x) = (1_C ∘ (fun w ↦ B *ᵥ w)) ∘ (fun x ↦ S *ᵥ x)` where `C` is
the cube `{y : ℝⁿ | |yᵢ| ≤ 1/2}`, so the change-of-variables formula `integral_comp_mulVec` turns
it into `|S.det|⁻¹` times the right-hand side, and `|S.det| = S.det = √(det (Aᵀ * A))`. -/
theorem sectionReduction {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (hA : (A.transpose * A).det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin k) ℝ, B.transpose * B = 1 ∧
      ∫ x : Fin k → ℝ, (if ∀ i, |(A.mulVec x) i| ≤ 1/2 then (1:ℝ) else 0)
        = (Real.sqrt (A.transpose*A).det)⁻¹ * ∫ z : Fin k → ℝ, (if ∀ i, |(B.mulVec z) i| ≤ 1/2 then (1:ℝ) else 0) := by
  obtain ⟨B, S, hB, hAeq, hSdet_eq, hSdet_ne⟩ := sectionFactor A hA
  refine ⟨B, hB, ?_⟩
  set C : Set (Fin n → ℝ) := {y | ∀ i, |y i| ≤ 1/2} with hC
  have hCmeas : MeasurableSet C := by
    rw [hC, show {y : Fin n → ℝ | ∀ i, |y i| ≤ 1/2} = ⋂ i, {y | |y i| ≤ 1/2} by ext y; simp]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_apply i).abs continuous_const).measurableSet
  have hg : Measurable (fun w : Fin k → ℝ => C.indicator (fun _ => (1:ℝ)) (B.mulVec w)) := by
    fun_prop
  have step1 : ∫ x : Fin k → ℝ, (if ∀ i, |(A.mulVec x) i| ≤ 1/2 then (1:ℝ) else 0)
      = ∫ x : Fin k → ℝ, (fun w => C.indicator (fun _ => (1:ℝ)) (B.mulVec w)) (S.mulVec x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hAeq, Matrix.mulVec_mulVec, hC]
    simp [Set.indicator_apply]
  rw [step1, integral_comp_mulVec S hSdet_ne _ hg]
  have key : |S.det|⁻¹ = (Real.sqrt (A.transpose * A).det)⁻¹ := by
    rw [hSdet_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [key]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [hC]
  simp [Set.indicator_apply]

end Work.BW

end

/- SOURCE: Submission.Work.BW.isometricAux.lintegral_comp_mulVec_add -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.isometricAux

open MeasureTheory Matrix

/-- Change of variables: if `B` and `Bp` have orthonormal columns which are mutually
orthogonal, then `(x, y) ↦ B.mulVec x + Bp.mulVec y` is a measure-preserving
parameterisation of `ℝⁿ`, so it can be used to compute the outer integral. -/
theorem lintegral_comp_mulVec_add {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ)
    (hB : B.transpose * B = 1) (hBp : Bp.transpose * Bp = 1) (hBBp : B.transpose * Bp = 0)
    (F : (Fin n → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ u, F u
      = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n - k) → ℝ, F (B.mulVec x + Bp.mulVec y) := by
  have hMP : MeasurePreserving (fun u : Fin n → ℝ => (Work.BW.orthoParamM hk B Bp).mulVec u)
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) :=
    Work.BW.measurePreservingOrthogonal _
      (Work.BW.orthoParamM_transpose_mul_self hk B Bp hB hBp hBBp)
  have hV := Work.BW.orthoParamV_measurePreserving hk
  have hmul := Work.BW.orthoParamM_mulVec hk B Bp
  have hBc : Continuous (fun x : Fin k → ℝ => B.mulVec x) := by
    rw [show (fun x : Fin k → ℝ => B.mulVec x) =
        (⇑(toLin' B) : (Fin k → ℝ) → (Fin n → ℝ)) from by funext x; rw [toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hBpc : Continuous (fun y : Fin (n - k) → ℝ => Bp.mulVec y) := by
    rw [show (fun y : Fin (n - k) → ℝ => Bp.mulVec y) =
        (⇑(toLin' Bp) : (Fin (n - k) → ℝ) → (Fin n → ℝ)) from by funext y; rw [toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hG : Measurable (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) =>
      F (B.mulVec p.1 + Bp.mulVec p.2)) :=
    hF.comp ((hBc.comp continuous_fst).add (hBpc.comp continuous_snd)).measurable
  calc ∫⁻ u, F u ∂(volume : Measure (Fin n → ℝ))
      = ∫⁻ u, F ((Work.BW.orthoParamM hk B Bp).mulVec u)
          ∂(volume : Measure (Fin n → ℝ)) :=
        (hMP.lintegral_comp hF).symm
    _ = ∫⁻ u, F (B.mulVec (Work.BW.orthoParamV hk u).1 +
            Bp.mulVec (Work.BW.orthoParamV hk u).2)
          ∂(volume : Measure (Fin n → ℝ)) :=
        lintegral_congr (fun u => by rw [hmul u])
    _ = ∫⁻ p : (Fin k → ℝ) × (Fin (n - k) → ℝ),
          F (B.mulVec p.1 + Bp.mulVec p.2)
          ∂(volume : Measure ((Fin k → ℝ) × (Fin (n - k) → ℝ))) :=
        hV.lintegral_comp hG
    _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n - k) → ℝ, F (B.mulVec x + Bp.mulVec y) :=
        (lintegral_lintegral (μ := (volume : Measure (Fin k → ℝ)))
          (ν := (volume : Measure (Fin (n - k) → ℝ)))
          (f := fun x y => F (B.mulVec x + Bp.mulVec y)) hG.aemeasurable).symm

end Work.BW.isometricAux

end

/- SOURCE: Submission.Work.BW.isometricAux.ofReal_gauss_factor_mulVec -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.isometricAux

private lemma bwLocal152_sq_sum_eq_dotProduct {N : ℕ} (v : Fin N → ℝ) :
    (∑ i, (v i)^2) = v ⬝ᵥ v := by
  simp only [dotProduct, pow_two]

private lemma bwLocal152_dotProduct_self_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : A.transpose * A = 1) (v : n → ℝ) :
    (A.mulVec v) ⬝ᵥ (A.mulVec v) = v ⬝ᵥ v := by
  have h := Matrix.dotProduct_transpose_mulVec (A := A) (x := v) (y := A.mulVec v)
  simp only [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at h
  exact h.symm

private lemma bwLocal152_dotProduct_mulVec_eq_zero {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (h : A.transpose * B = 0) (x : n → ℝ) (y : p → ℝ) :
    (A.mulVec x) ⬝ᵥ (B.mulVec y) = 0 := by
  have h' : B.transpose * A = 0 := by
    have : B.transpose * A = (A.transpose * B).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [this, h, Matrix.transpose_zero]
  have h2 := Matrix.dotProduct_transpose_mulVec (A := B) (x := y) (y := A.mulVec x)
  rw [Matrix.mulVec_mulVec, h', Matrix.zero_mulVec] at h2
  have hzero : y ⬝ᵥ (0 : p → ℝ) = 0 := by simp [dotProduct]
  rw [hzero] at h2
  exact h2.symm

private lemma bwLocal152_prod_ofReal_exp {N : ℕ} (a : Fin N → ℝ) :
    (∏ i : Fin N, ENNReal.ofReal (Real.exp (a i))) = ENNReal.ofReal (Real.exp (∑ i, a i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun i => Real.exp (a i))
      (fun i _ => (Real.exp_pos _).le)]
  congr 1
  simpa using (Real.exp_sum Finset.univ a).symm

theorem ofReal_gauss_factor_mulVec {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ)
    (hB : B.transpose * B = 1) (hBp : Bp.transpose * Bp = 1) (hBBp : B.transpose * Bp = 0)
    (x : Fin k → ℝ) (y : Fin (n - k) → ℝ) :
    (∏ i : Fin n, ENNReal.ofReal (Real.exp (- Real.pi * ((B.mulVec x + Bp.mulVec y) i)^2)))
      = (∏ i : Fin k, ENNReal.ofReal (Real.exp (- Real.pi * (x i)^2)))
        * (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2))) := by
  have hBBpT : Bp.transpose * B = 0 := by
    have : Bp.transpose * B = (B.transpose * Bp).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [this, hBBp, Matrix.transpose_zero]
  have hdot : (B.mulVec x + Bp.mulVec y) ⬝ᵥ (B.mulVec x + Bp.mulVec y)
      = x ⬝ᵥ x + y ⬝ᵥ y := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      bwLocal152_dotProduct_self_mulVec B hB x, bwLocal152_dotProduct_self_mulVec Bp hBp y,
      bwLocal152_dotProduct_mulVec_eq_zero B Bp hBBp x y,
      bwLocal152_dotProduct_mulVec_eq_zero Bp B hBBpT y x]
    ring
  have hsum : (∑ i : Fin n, ((B.mulVec x + Bp.mulVec y) i)^2)
      = (∑ i : Fin k, (x i)^2) + (∑ l : Fin (n-k), (y l)^2) := by
    rw [bwLocal152_sq_sum_eq_dotProduct, bwLocal152_sq_sum_eq_dotProduct, bwLocal152_sq_sum_eq_dotProduct, hdot]
  have hL : (∏ i : Fin n, ENNReal.ofReal (Real.exp (-Real.pi * ((B.mulVec x + Bp.mulVec y) i)^2)))
      = ENNReal.ofReal (Real.exp (-Real.pi * ((∑ i : Fin k, (x i)^2) + ∑ l : Fin (n-k), (y l)^2))) := by
    rw [bwLocal152_prod_ofReal_exp (a := fun i => -Real.pi * ((B.mulVec x + Bp.mulVec y) i)^2)]
    congr 1
    congr 1
    rw [← hsum, Finset.mul_sum]
  have hR1 : (∏ i : Fin k, ENNReal.ofReal (Real.exp (-Real.pi * (x i)^2)))
      = ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin k, (x i)^2)) := by
    rw [bwLocal152_prod_ofReal_exp (a := fun i : Fin k => -Real.pi * (x i)^2)]
    congr 1
    congr 1
    rw [Finset.mul_sum]
  have hR2 : (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (-Real.pi * (y l)^2)))
      = ENNReal.ofReal (Real.exp (-Real.pi * ∑ l : Fin (n-k), (y l)^2)) := by
    rw [bwLocal152_prod_ofReal_exp (a := fun l : Fin (n-k) => -Real.pi * (y l)^2)]
    congr 1
    congr 1
    rw [Finset.mul_sum]
  rw [hL, hR1, hR2]
  rw [← ENNReal.ofReal_mul (p := Real.exp (-Real.pi * ∑ i : Fin k, (x i)^2))
      (le_of_lt (Real.exp_pos _))]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

end Work.BW.isometricAux

end

/- SOURCE: Submission.Work.BW.isometricAux.slab_convex_symm_closed -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.isometricAux

open Matrix

theorem slab_convex_symm_closed {n m : ℕ} (Bp : Matrix (Fin n) (Fin m) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Convex ℝ {z : Fin n → ℝ | ∀ l, |(Bp.transpose.mulVec z) l| ≤ δ/2} ∧
    ({z : Fin n → ℝ | ∀ l, |(Bp.transpose.mulVec z) l| ≤ δ/2}
       = -{z : Fin n → ℝ | ∀ l, |(Bp.transpose.mulVec z) l| ≤ δ/2}) ∧
    IsClosed {z : Fin n → ℝ | ∀ l, |(Bp.transpose.mulVec z) l| ≤ δ/2} := by
  -- coordinate linearity of `z ↦ Bpᵀ *ᵥ z`
  have hlin : ∀ l : Fin m, ∀ (z w : Fin n → ℝ) (a b : ℝ),
      (Bp.transpose.mulVec (a • z + b • w)) l
        = a * (Bp.transpose.mulVec z) l + b * (Bp.transpose.mulVec w) l := by
    intro l z w a b
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- coordinate behaviour under negation
  have hneg : ∀ l : Fin m, ∀ z : Fin n → ℝ,
      (Bp.transpose.mulVec (-z)) l = -((Bp.transpose.mulVec z) l) := by
    intro l z
    rw [Matrix.mulVec_neg]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab l
    rw [hlin l x y a b]
    calc |a * (Bp.transpose.mulVec x) l + b * (Bp.transpose.mulVec y) l|
        ≤ |a * (Bp.transpose.mulVec x) l| + |b * (Bp.transpose.mulVec y) l| := abs_add_le _ _
      _ = a * |(Bp.transpose.mulVec x) l| + b * |(Bp.transpose.mulVec y) l| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (δ/2) + b * (δ/2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (hx l) ha
            · exact mul_le_mul_of_nonneg_left (hy l) hb
      _ = δ/2 := by rw [← add_mul, hab, one_mul]
  · ext x
    rw [Set.mem_neg]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx l
      rw [hneg l x, abs_neg]
      exact hx l
    · intro hx l
      have hxl := hx l
      rw [hneg l x, abs_neg] at hxl
      exact hxl
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro l
    have hcont : Continuous (fun z : Fin n → ℝ => |(Bp.transpose.mulVec z) l|) := by
      have h2 : Continuous (fun z : Fin n → ℝ => (Bp.transpose.mulVecLin z) l) :=
        (continuous_apply l).comp (LinearMap.continuous_of_finiteDimensional _)
      have h3 : Continuous (fun z : Fin n → ℝ => (Bp.transpose.mulVec z) l) := by
        simpa only [Matrix.mulVecLin_apply] using h2
      exact h3.abs
    exact isClosed_le hcont continuous_const

end Work.BW.isometricAux

end

/- SOURCE: Submission.Work.BW.isometricDelta -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The isometric change of variables behind the Baker–Wüstholz peaked inequality

Let `B : Fin n × Fin k` and `Bp : Fin n × Fin (n-k)` have orthonormal columns, mutually
orthogonal, so that `(x, y) ↦ B.mulVec x + Bp.mulVec y` is a linear isometry of
`ℝᵏ × ℝⁿ⁻ᵏ` onto `ℝⁿ`.  Writing `U = {z | |(Bpᵀ z) l| ≤ δ/2}` for the slab whose coordinate
section is the box `∏ Icc (-δ/2) (δ/2)`, the peaked inequality
`∫_U ∏ 𝟙_{[-1/2,1/2]} ≥ ∫_U ∏ exp (-π ·²)` (hypothesis `hpeak`) turns into the claim that the
product of the one-dimensional Gaussian integrals over the box is bounded by the iterated
integrals of the indicator of the unit cube.
-/

namespace Work.BW

open MeasureTheory Matrix
open scoped ENNReal

/-! ## Elementary helpers -/

/-- The product of the indicators of `[-1/2,1/2]` is the indicator of the unit cube. -/
private lemma bwLocal154_prod_Icc_indicator_eq_ite {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (z i))
      = if (∀ i, |z i| ≤ 1/2) then 1 else 0 := by
  by_cases h : ∀ i, |z i| ≤ 1/2
  · rw [if_pos h]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [Set.indicator_apply, if_pos]
    exact Set.mem_Icc.mpr ⟨(abs_le.mp (h i)).1, (abs_le.mp (h i)).2⟩
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Set.indicator_apply, if_neg]
    exact fun hmem => hi (abs_le.mpr (Set.mem_Icc.mp hmem))

/-- The product of indicators is measurable. -/
private lemma bwLocal154_measurable_prod_indicator {ι : Type*} [Fintype ι] :
    Measurable fun z : ι → ℝ =>
      ∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (z i) := by
  refine Finset.measurable_prod _ (fun i _ => ?_)
  exact (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply i)

/-- One Gaussian factor is measurable. -/
private lemma bwLocal154_measurable_gauss_factor {ι : Type*} (l : ι) :
    Measurable fun y : ι → ℝ => ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2)) := by
  have hid : Measurable fun t : ℝ => t := measurable_id
  have hmul : Measurable fun t : ℝ => t * t := hid.mul hid
  have hc : Measurable fun _ : ℝ => (-Real.pi) := measurable_const
  have h2 : Measurable fun t : ℝ => (-Real.pi) * (t * t) := hc.mul hmul
  have h3 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp ((-Real.pi) * (t * t))) :=
    (Real.measurable_exp.comp h2).ennreal_ofReal
  have h4 : Measurable fun y : ι → ℝ =>
      ENNReal.ofReal (Real.exp ((-Real.pi) * (y l * y l))) :=
    h3.comp (measurable_pi_apply l)
  have hgoal : (fun y : ι → ℝ => ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2)))
      = (fun y : ι → ℝ => ENNReal.ofReal (Real.exp ((-Real.pi) * (y l * y l)))) := by
    funext y
    rw [pow_two]
  rw [hgoal]
  exact h4

/-- Membership in `Icc (-b) b` is `|a| ≤ b`. -/
private lemma bwLocal154_mem_Icc_neg_abs {a b : ℝ} : a ∈ Set.Icc (-b) b ↔ |a| ≤ b := by
  rw [Set.mem_Icc, abs_le]

/-- Tonelli for a product of nonnegative integrable functions of one coordinate each. -/
private lemma bwLocal154_lintegral_pi_prod_eq_prod {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (f : ι → ℝ → ℝ) (hnn : ∀ i x, 0 ≤ f i x)
    (hint : ∀ i, Integrable (f i) (μ i)) :
    ∫⁻ x : ι → ℝ, ∏ i, ENNReal.ofReal (f i (x i)) ∂(Measure.pi μ)
      = ∏ i, ENNReal.ofReal (∫ x, f i x ∂(μ i)) := by
  have hfun : (fun x : ι → ℝ => ∏ i, ENNReal.ofReal (f i (x i)))
      = (fun x : ι → ℝ => ENNReal.ofReal (∏ i, f i (x i))) := by
    funext x
    rw [ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => hnn i (x i)
  rw [hfun, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hnn i (x i)))),
    MeasureTheory.integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => hnn i x))]

private lemma bwLocal154_integrable_gauss : Integrable (fun t : ℝ => Real.exp (- Real.pi * t^2)) :=
  integrable_exp_neg_mul_sq (b := Real.pi) Real.pi_pos

private lemma bwLocal154_integral_gauss : ∫ t : ℝ, Real.exp (- Real.pi * t^2) = 1 := by
  have h := integral_gaussian Real.pi
  rw [div_self (ne_of_gt Real.pi_pos), Real.sqrt_one] at h
  simpa using h

/-! ## The main theorem -/

theorem isometricDelta {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : B.transpose * B = 1)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ) (hBp : Bp.transpose * Bp = 1) (hBBp : B.transpose * Bp = 0)
    (hk : k ≤ n)
    (hpeak : ∀ (U : Set (Fin n → ℝ)), Convex ℝ U → U = -U → IsClosed U →
      ∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
        ≥ ∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))))
    {δ : ℝ} (hδ : 0 < δ) :
    (∏ l : Fin (n-k), ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2))
      ≤ ∫ x : Fin k → ℝ, ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
          (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) := by
  classical
  -- ## Notation
  set box : Set (Fin (n-k) → ℝ) :=
    Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)) with hboxdef
  set U : Set (Fin n → ℝ) := {z | ∀ l : Fin (n-k), |(Bp.transpose.mulVec z) l| ≤ δ/2} with hUdef
  -- ## The slab is convex, symmetric and closed
  obtain ⟨hcU0, hsU0, hclU0⟩ := isometricAux.slab_convex_symm_closed (m := n-k) Bp (δ := δ) hδ
  have hcU : Convex ℝ U := by rw [hUdef]; exact hcU0
  have hsU : U = -U := by rw [hUdef]; exact hsU0
  have hclU : IsClosed U := by rw [hUdef]; exact hclU0
  have hUmeas : MeasurableSet U := hclU.measurableSet
  have hboxmeas : MeasurableSet box := by
    rw [hboxdef]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  -- ## The unit cube is closed
  have hcle : IsClosed {z : Fin n → ℝ | ∀ i, |z i| ≤ 1/2} := by
    have hset : {z : Fin n → ℝ | ∀ i, |z i| ≤ 1/2}
        = ⋂ i : Fin n, (fun z : Fin n → ℝ => z i) ⁻¹' (Set.Icc (-(1/2:ℝ)) (1/2)) := by
      ext z
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, bwLocal154_mem_Icc_neg_abs]
    rw [hset]
    exact isClosed_iInter (fun i => isClosed_Icc.preimage (continuous_apply i))
  -- ## Matrix identities
  have hBpB : Bp.transpose * B = 0 := by
    have h := congrArg Matrix.transpose hBBp
    simpa [Matrix.transpose_mul] using h
  have hmv : ∀ (x : Fin k → ℝ) (y : Fin (n-k) → ℝ),
      Bp.transpose.mulVec (B.mulVec x + Bp.mulVec y) = y := by
    intro x y
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBpB, hBp,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  have hmem : ∀ (x : Fin k → ℝ) (y : Fin (n-k) → ℝ),
      (B.mulVec x + Bp.mulVec y ∈ U) ↔ y ∈ box := by
    intro x y
    have hb : y ∈ box ↔ ∀ l, -(δ/2) ≤ y l ∧ y l ≤ δ/2 := by
      rw [hboxdef]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    rw [hb]
    simp only [hUdef, Set.mem_setOf_eq, hmv x y]
    exact ⟨fun h l => abs_le.mp (h l), fun h l => abs_le.mpr (h l)⟩
  -- ## Continuity of the parametrisation
  have hcB : Continuous fun x : Fin k → ℝ => B.mulVec x := by
    rw [show (fun x : Fin k → ℝ => B.mulVec x) =
        (⇑(Matrix.toLin' B) : (Fin k → ℝ) → (Fin n → ℝ)) from by
      funext x; rw [Matrix.toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hcBp : Continuous fun y : Fin (n-k) → ℝ => Bp.mulVec y := by
    rw [show (fun y : Fin (n-k) → ℝ => Bp.mulVec y) =
        (⇑(Matrix.toLin' Bp) : (Fin (n-k) → ℝ) → (Fin n → ℝ)) from by
      funext y; rw [Matrix.toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hcont : Continuous fun p : (Fin k → ℝ) × (Fin (n-k) → ℝ) =>
      B.mulVec p.1 + Bp.mulVec p.2 := (hcB.comp continuous_fst).add (hcBp.comp continuous_snd)
  -- ## The peaked inequality
  have hpeakU := hpeak U hcU hsU hclU
  -- ## The set `S` of pairs whose image lies in the unit cube, over the box
  set S : Set ((Fin k → ℝ) × (Fin (n-k) → ℝ)) :=
    {p | p.2 ∈ box ∧ ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2} with hSdef
  have hSmeas : MeasurableSet S := by
    rw [hSdef]
    refine MeasurableSet.inter ?_ ?_
    · exact hboxmeas.preimage continuous_snd.measurable
    · exact (hcle.preimage hcont).measurableSet
  -- ## The inner function `H`
  set H : (Fin k → ℝ) → ENNReal := fun x =>
    ∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)
    with hHdef
  -- ## `H x` is the real inner integral
  have hHval : ∀ x : Fin k → ℝ,
      (H x).toReal = ∫ y in box,
        (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) := by
    intro x
    set T : Set (Fin (n-k) → ℝ) := {y | ∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2} with hTdef
    have hTmeas : MeasurableSet T := (hcle.preimage (continuous_const.add hcBp)).measurableSet
    have hHx : H x = (volume : Measure (Fin (n-k) → ℝ)) (box ∩ T) := by
      show (∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
            then (1:ℝ) else 0)) = (volume : Measure (Fin (n-k) → ℝ)) (box ∩ T)
      have h1 : (fun y : Fin (n-k) → ℝ =>
            ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
          = T.indicator (fun _ => (1:ENNReal)) := by
        funext y
        by_cases h : (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
        · rw [if_pos h, Set.indicator_of_mem (show y ∈ T from by rw [hTdef]; exact h),
            ENNReal.ofReal_one]
        · rw [if_neg h, Set.indicator_of_notMem (show y ∉ T from fun hy => h hy),
            ENNReal.ofReal_zero]
      rw [h1, ← lintegral_indicator hboxmeas]
      rw [show (fun y => box.indicator (T.indicator (fun _ => (1:ENNReal))) y)
            = (box ∩ T).indicator (fun _ => (1:ENNReal)) from by
          funext y; by_cases hy : y ∈ box <;> by_cases hz : y ∈ T <;>
            simp [Set.indicator_apply, hy, hz]]
      exact lintegral_indicator_one (hboxmeas.inter hTmeas)
    have hRx : (∫ y in box,
          (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
        = (volume : Measure (Fin (n-k) → ℝ)).real (box ∩ T) := by
      have h1 : (fun y : Fin (n-k) → ℝ =>
            (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
          = T.indicator (fun _ => (1:ℝ)) := by
        funext y
        by_cases h : (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
        · rw [if_pos h, Set.indicator_of_mem (show y ∈ T from by rw [hTdef]; exact h)]
        · rw [if_neg h, Set.indicator_of_notMem (show y ∉ T from fun hy => h hy)]
      rw [h1, ← integral_indicator hboxmeas]
      rw [show (fun y => box.indicator (T.indicator (fun _ => (1:ℝ))) y)
            = (box ∩ T).indicator (fun _ => (1:ℝ)) from by
          funext y; by_cases hy : y ∈ box <;> by_cases hz : y ∈ T <;>
            simp [Set.indicator_apply, hy, hz]]
      exact integral_indicator_one (hboxmeas.inter hTmeas)
    rw [hHx, hRx, Measure.real_def]
  -- ## `H` is measurable
  have hHmeas : AEMeasurable H (volume : Measure (Fin k → ℝ)) := by
    have hmain : Measurable fun x : Fin k → ℝ =>
        ∫⁻ y, S.indicator (fun _ => (1:ENNReal)) (x, y) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator hSmeas :
        Measurable (S.indicator (fun _ => (1:ENNReal))))
    have hEq : H = fun x : Fin k → ℝ => ∫⁻ y, S.indicator (fun _ => (1:ENNReal)) (x, y) := by
      funext x
      show (∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
            then (1:ℝ) else 0)) = ∫⁻ y, S.indicator (fun _ => (1:ENNReal)) (x, y)
      rw [← lintegral_indicator hboxmeas (f := fun y => ENNReal.ofReal
        (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))]
      refine lintegral_congr (fun y => ?_)
      by_cases hy : y ∈ box <;> by_cases hc : (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
      · rw [Set.indicator_of_mem hy, if_pos hc,
          Set.indicator_of_mem (show (x, y) ∈ S from by rw [hSdef]; exact ⟨hy, hc⟩)]
        simp
      · rw [Set.indicator_of_mem hy, if_neg hc,
          Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hc h.2)]
        simp
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.1)]
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.1)]
    rw [hEq]
    exact hmain.aemeasurable
  -- ## The box has finite volume
  have hbox_lt : (volume : Measure (Fin (n-k) → ℝ)) box < ⊤ := by
    rw [hboxdef]
    exact (isCompact_univ_pi (fun _ : Fin (n-k) => isCompact_Icc)).measure_lt_top
  -- ## `H` is finite
  have hHfin : ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), H x < ⊤ := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    show (∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
          then (1:ℝ) else 0)) < ⊤
    have hle : (∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
          then (1:ℝ) else 0)) ≤ ∫⁻ y in box, (1 : ENNReal) := by
      refine lintegral_mono (fun y => ?_)
      rw [apply_ite ENNReal.ofReal]
      split_ifs <;> simp
    refine lt_of_le_of_lt hle ?_
    have : (∫⁻ y in box, (1 : ENNReal)) = (volume : Measure (Fin (n-k) → ℝ)) box :=
      (lintegral_indicator hboxmeas (fun _ => 1)).symm.trans (lintegral_indicator_one hboxmeas)
    rw [this]
    exact hbox_lt
  -- ## The real RHS is the `toReal` of `∫⁻ x, H x`
  have hconv : (∫ x : Fin k → ℝ, ∫ y in box,
        (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
      = (∫⁻ x : Fin k → ℝ, H x).toReal := by
    have h1 : (∫ x : Fin k → ℝ, ∫ y in box,
          (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
        = ∫ x : Fin k → ℝ, (H x).toReal :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => (hHval x).symm))
    rw [h1]
    exact integral_toReal hHmeas hHfin
  -- ## Pointwise identification of the two indicator integrands
  have hpoint1 : ∀ (x : Fin k → ℝ) (y : Fin (n-k) → ℝ),
      (U.indicator (fun u => ∏ i, (Set.Icc (-(1/2:ℝ)) (1/2)).indicator
          (fun _ => (1:ENNReal)) (u i)) (B.mulVec x + Bp.mulVec y))
      = S.indicator (fun _ => (1:ENNReal)) (x, y) := by
    intro x y
    by_cases hy : y ∈ box
    · have hUy : B.mulVec x + Bp.mulVec y ∈ U := (hmem x y).mpr hy
      rw [Set.indicator_of_mem hUy, bwLocal154_prod_Icc_indicator_eq_ite]
      by_cases hc : ∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2
      · rw [if_pos hc, Set.indicator_of_mem (show (x, y) ∈ S from by rw [hSdef]; exact ⟨hy, hc⟩)]
      · rw [if_neg hc, Set.indicator_of_notMem]
        intro hcon; exact hc hcon.2
    · have hUy : B.mulVec x + Bp.mulVec y ∉ U := fun h => hy ((hmem x y).mp h)
      rw [Set.indicator_of_notMem hUy, Set.indicator_of_notMem]
      intro hcon; exact hy hcon.1
  have hstep1 : ∫⁻ u in U,
        (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
      = ∫⁻ x : Fin k → ℝ, H x := by
    calc ∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
        = ∫⁻ u, U.indicator (fun u => ∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator
              (fun _ => (1:ENNReal)) (u i)) u :=
          (lintegral_indicator hUmeas _).symm
      _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n-k) → ℝ,
            U.indicator (fun u => ∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator
              (fun _ => (1:ENNReal)) (u i)) (B.mulVec x + Bp.mulVec y) :=
          isometricAux.lintegral_comp_mulVec_add hk B Bp hB hBp hBBp _
            ((bwLocal154_measurable_prod_indicator (ι := Fin n)).indicator hUmeas)
      _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n-k) → ℝ,
            S.indicator (fun _ => (1:ENNReal)) (x, y) :=
          lintegral_congr (fun x => lintegral_congr (fun y => hpoint1 x y))
      _ = ∫⁻ x : Fin k → ℝ, H x := by
          refine lintegral_congr (fun x => ?_)
          show (∫⁻ y, S.indicator (fun _ => (1:ENNReal)) (x, y))
            = ∫⁻ y in box, ENNReal.ofReal (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
                then (1:ℝ) else 0)
          rw [← lintegral_indicator hboxmeas (f := fun y => ENNReal.ofReal
            (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))]
          refine lintegral_congr (fun y => ?_)
          by_cases hy : y ∈ box <;> by_cases hc : (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2)
          · rw [Set.indicator_of_mem (show (x, y) ∈ S from by rw [hSdef]; exact ⟨hy, hc⟩),
              Set.indicator_of_mem hy, if_pos hc]
            simp
          · rw [Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hc h.2),
              Set.indicator_of_mem hy, if_neg hc]
            simp
          · rw [Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.1),
              Set.indicator_of_notMem hy]
          · rw [Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.1),
              Set.indicator_of_notMem hy]
  -- ## `∫⁻_U` of the cube-indicator is finite
  have hPNlt : ∫⁻ u in U,
        (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)) < ⊤ := by
    have hle : (∫⁻ u in U,
          (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)))
        ≤ ∫⁻ u : Fin n → ℝ,
          (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)) := by
      rw [← lintegral_indicator hUmeas]
      exact lintegral_mono (fun u => by
        by_cases h : u ∈ U
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; simp)
    refine lt_of_le_of_lt hle ?_
    have hfun : (fun u : Fin n → ℝ =>
          ∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
        = (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1/2 : ℝ)) (1/2))).indicator
            (fun _ => (1:ENNReal)) := by
      funext u
      rw [bwLocal154_prod_Icc_indicator_eq_ite, Set.indicator_apply, Set.mem_univ_pi]
      simp only [Set.mem_Icc, abs_le]
    have hcube : (∫⁻ u : Fin n → ℝ,
          (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))) = 1 := by
      have hmeas_cube : MeasurableSet
          (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1/2:ℝ)) (1/2))) :=
        MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
      have hlint : (∫⁻ u : Fin n → ℝ,
            (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1/2:ℝ)) (1/2))).indicator
              (fun _ => (1:ENNReal)) u)
          = (volume : Measure (Fin n → ℝ))
              (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1/2:ℝ)) (1/2))) :=
        lintegral_indicator_one hmeas_cube
      rw [hfun, hlint, MeasureTheory.volume_pi_pi]
      calc (∏ i : Fin n, (volume : Measure ℝ) (Set.Icc (-(1/2:ℝ)) (1/2)))
          = ∏ _i : Fin n, (1 : ENNReal) :=
            Finset.prod_congr rfl (fun i _ => by
              rw [Real.volume_Icc, show (1/2:ℝ) - (-(1/2)) = 1 by norm_num,
                ENNReal.ofReal_one])
        _ = 1 := Finset.prod_const_one
    rw [hcube]
    exact ENNReal.one_lt_top
  have hHlt : (∫⁻ x : Fin k → ℝ, H x) < ⊤ := by rw [← hstep1]; exact hPNlt
  -- ## The two sides
  have hPN : (∫⁻ u in U,
        (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)))
      = ENNReal.ofReal (∫ x : Fin k → ℝ, ∫ y in box,
          (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) := by
    rw [hstep1, hconv]
    exact (ENNReal.ofReal_toReal (ne_top_of_lt hHlt)).symm
  have hGN : (∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))))
      = ENNReal.ofReal (∏ l : Fin (n-k),
          ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2)) := by
    have hxint : (∫⁻ x : Fin k → ℝ,
          (∏ i : Fin k, ENNReal.ofReal (Real.exp (- Real.pi * (x i)^2)))) = 1 := by
      have h := bwLocal154_lintegral_pi_prod_eq_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
        (f := fun _ (t : ℝ) => Real.exp (- Real.pi * t^2))
        (fun _ t => Real.exp_nonneg _) (fun _ => bwLocal154_integrable_gauss)
      simp only [bwLocal154_integral_gauss] at h
      simpa [← MeasureTheory.volume_pi] using h
    have hyint : (∫⁻ y in box,
          (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2))))
        = ∏ l : Fin (n-k), ENNReal.ofReal
            (∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2)) := by
      have hmeas : (volume : Measure (Fin (n-k) → ℝ)).restrict box
          = Measure.pi (fun _ : Fin (n-k) =>
              (volume : Measure ℝ).restrict (Set.Icc (-(δ/2)) (δ/2))) := by
        rw [hboxdef, ← Measure.restrict_pi_pi (fun _ : Fin (n-k) => (volume : Measure ℝ))
            (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)), MeasureTheory.volume_pi]
      rw [hmeas]
      have h := bwLocal154_lintegral_pi_prod_eq_prod
        (μ := fun _ : Fin (n-k) => (volume : Measure ℝ).restrict (Set.Icc (-(δ/2)) (δ/2)))
        (f := fun _ (t : ℝ) => Real.exp (- Real.pi * t^2))
        (fun _ t => Real.exp_nonneg _) (fun _ => bwLocal154_integrable_gauss.integrableOn)
      exact h
    calc (∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))))
        = ∫⁻ u, U.indicator (fun u => ∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))) u :=
          (lintegral_indicator hUmeas _).symm
      _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin (n-k) → ℝ,
            U.indicator (fun u => ∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2)))
              (B.mulVec x + Bp.mulVec y) :=
          isometricAux.lintegral_comp_mulVec_add hk B Bp hB hBp hBBp _
            ((Finset.measurable_prod _ (fun i _ => bwLocal154_measurable_gauss_factor i)).indicator hUmeas)
      _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y in box,
            (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * ((B.mulVec x + Bp.mulVec y) i)^2))) := by
          refine lintegral_congr (fun x => ?_)
          rw [← lintegral_indicator hboxmeas (f := fun y => ∏ i, ENNReal.ofReal
            (Real.exp (- Real.pi * ((B.mulVec x + Bp.mulVec y) i)^2)))]
          refine lintegral_congr (fun y => ?_)
          by_cases h : y ∈ box
          · rw [Set.indicator_of_mem ((hmem x y).mpr h), Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem (fun hc => h ((hmem x y).mp hc)),
              Set.indicator_of_notMem h]
      _ = ∫⁻ x : Fin k → ℝ, ∫⁻ y in box,
            (∏ i : Fin k, ENNReal.ofReal (Real.exp (- Real.pi * (x i)^2)))
              * (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2))) :=
          lintegral_congr (fun x => lintegral_congr (fun y =>
            isometricAux.ofReal_gauss_factor_mulVec B Bp hB hBp hBBp x y))
      _ = ∫⁻ x : Fin k → ℝ, (∏ i : Fin k, ENNReal.ofReal (Real.exp (- Real.pi * (x i)^2)))
            * (∫⁻ y in box,
                (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2)))) := by
          refine lintegral_congr (fun x => ?_)
          exact lintegral_const_mul _ (Finset.measurable_prod _ (fun l _ => bwLocal154_measurable_gauss_factor l))
      _ = (∫⁻ x : Fin k → ℝ, (∏ i : Fin k, ENNReal.ofReal (Real.exp (- Real.pi * (x i)^2))))
            * (∫⁻ y in box,
                (∏ l : Fin (n-k), ENNReal.ofReal (Real.exp (- Real.pi * (y l)^2)))) :=
          lintegral_mul_const _ (Finset.measurable_prod _ (fun i _ => bwLocal154_measurable_gauss_factor i))
      _ = 1 * (∏ l : Fin (n-k), ENNReal.ofReal
            (∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2))) := by
          rw [hxint, hyint]
      _ = ENNReal.ofReal (∏ l : Fin (n-k),
            ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2)) := by
          rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg
            (fun l _ => setIntegral_nonneg measurableSet_Icc (fun t _ => Real.exp_nonneg _))]
  -- ## Conclusion
  have hLHSnn : 0 ≤ ∏ l : Fin (n-k),
      ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2) :=
    Finset.prod_nonneg (fun l _ =>
      setIntegral_nonneg measurableSet_Icc (fun t _ => Real.exp_nonneg _))
  have hRHSnn : 0 ≤ ∫ x : Fin k → ℝ, ∫ y in box,
      (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) :=
    integral_nonneg (fun x => integral_nonneg (fun y => by
      split_ifs <;> norm_num))
  have hmono := ENNReal.toReal_mono (ne_top_of_lt hPNlt) hpeakU
  rw [hGN, hPN] at hmono
  rw [ENNReal.toReal_ofReal hLHSnn, ENNReal.toReal_ofReal hRHSnn] at hmono
  simpa only [hboxdef] using hmono

end Work.BW

end

/- SOURCE: Submission.Work.BW.gaussCubeRatio -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Filter MeasureTheory

/-- Auxiliary lemma: for a continuous function `f : ℝ → ℝ`, the symmetric average
`δ ↦ δ⁻¹ ∫_{[-δ/2, δ/2]} f` tends to `f 0` as `δ → 0⁺`. -/
lemma gaussAux (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ t in Set.Icc (-(δ/2)) (δ/2), f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
  have hg : Continuous (fun t : ℝ => f (-t) + f t) := (hf.comp continuous_neg).add hf
  have hfneg : Continuous (fun t : ℝ => f (-t)) := hf.comp continuous_neg
  -- The symmetric integral equals the interval integral of `t ↦ f (-t) + f t` over `[0, δ/2]`.
  have key : ∀ δ : ℝ, 0 < δ →
      (∫ t in Set.Icc (-(δ/2)) (δ/2), f t) = ∫ s in (0:ℝ)..(δ/2), (f (-s) + f s) := by
    intro δ hδ
    have hle : -(δ/2) ≤ δ/2 := by linarith
    have h3 : (∫ t in (-(δ/2))..(0:ℝ), f t) = ∫ s in (0:ℝ)..(δ/2), f (-s) := by
      simp
    rw [show (∫ t in Set.Icc (-(δ/2)) (δ/2), f t) = ∫ t in (-(δ/2))..(δ/2), f t from
      (MeasureTheory.integral_Icc_eq_integral_Ioc).trans
        (intervalIntegral.integral_of_le hle).symm]
    have hab : IntervalIntegrable f volume (-(δ/2)) (0:ℝ) := hf.intervalIntegrable _ _
    have hbc : IntervalIntegrable f volume (0:ℝ) (δ/2) := hf.intervalIntegrable _ _
    have ha : IntervalIntegrable (fun s : ℝ => f (-s)) volume (0:ℝ) (δ/2) :=
      hfneg.intervalIntegrable _ _
    calc ∫ t in (-(δ/2))..(δ/2), f t
        = (∫ t in (-(δ/2))..(0:ℝ), f t) + (∫ t in (0:ℝ)..(δ/2), f t) :=
          (intervalIntegral.integral_add_adjacent_intervals hab hbc).symm
      _ = (∫ s in (0:ℝ)..(δ/2), f (-s)) + (∫ s in (0:ℝ)..(δ/2), f s) := by rw [h3]
      _ = ∫ s in (0:ℝ)..(δ/2), (f (-s) + f s) :=
          (intervalIntegral.integral_add ha hbc).symm
  -- Rescaling `δ ↦ δ/2` and the coefficient identity.
  have key2 : ∀ δ : ℝ, 0 < δ →
      (1/δ) * (∫ s in (0:ℝ)..(δ/2), (f (-s) + f s))
        = (1/2) * (δ/2)⁻¹ * (∫ s in (0:ℝ)..(δ/2), (f (-s) + f s)) := by
    intro δ hδ
    simp only [one_div]
    rw [inv_div]
    ring
  -- Fundamental theorem of calculus: derivative of the primitive at `0`.
  have hderiv : HasDerivAt (fun x : ℝ => ∫ s in (0:ℝ)..x, (f (-s) + f s)) (f 0 + f 0) 0 := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := (0:ℝ))
      (f := fun s : ℝ => f (-s) + f s) (hg.intervalIntegrable 0 0)
      (hg.stronglyMeasurableAtFilter volume (nhds 0)) hg.continuousAt
    simpa using h
  have hH : Tendsto (fun x : ℝ => x⁻¹ * ∫ s in (0:ℝ)..x, (f (-s) + f s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0 + f 0)) := by
    have h := hderiv.tendsto_slope_zero_right
    simpa [intervalIntegral.integral_same] using h
  have hcont2 : Continuous (fun δ : ℝ => δ/2) := continuous_id.div_const 2
  have hdiv : Tendsto (fun δ : ℝ => δ/2) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (hcont2.tendsto 0).mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0)
    · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
      simp only [Set.mem_Ioi] at hδ ⊢
      linarith
  have hlim : Tendsto
      (fun δ : ℝ => (1/2) * (δ/2)⁻¹ * (∫ s in (0:ℝ)..(δ/2), (f (-s) + f s)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
    have h := (hH.comp hdiv).const_mul ((1:ℝ)/2)
    have hc : (1/2 : ℝ) * (f 0 + f 0) = f 0 := by ring
    rw [hc] at h
    refine h.congr' ?_
    filter_upwards with δ
    simp only [Function.comp_apply]
    ring
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  rw [key δ hδ, key2 δ hδ]

theorem gaussCubeRatio (m : ℕ) :
    Filter.Tendsto
      (fun δ : ℝ => ∏ _ : Fin m, (1 / δ) * ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hF : Tendsto
      (fun δ : ℝ => (1 / δ) * ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := gaussAux (fun t : ℝ => Real.exp (- Real.pi * t ^ 2)) (by fun_prop)
    simpa using h
  have hpow : Tendsto
      (fun δ : ℝ => ((1 / δ) * ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t ^ 2)) ^ m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using hF.pow m
  have hprod : Tendsto
      (fun δ : ℝ => ∏ _ : Fin m,
        ((1 / δ) * ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine hpow.congr ?_
    intro δ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hprod

end Work.BW

end

/- SOURCE: Submission.Work.BW.volDilate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

namespace Work.BW

open MeasureTheory Matrix
open scoped Pointwise

/-- Scaling the box where `|A x| ≤ 1` by the factor `2` yields the box where `|A x| ≤ 1/2`.
Since scaling a set in `ℝ^k` multiplies its Lebesgue measure by `2^k`, and the integral of the
indicator of a set is the (real) measure of that set, the two displayed quantities agree. -/
theorem volDilate {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (hA : (A.transpose * A).det ≠ 0) :
    (MeasureTheory.volume {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1}).toReal
      = 2^k * ∫ x : Fin k → ℝ, (if ∀ i, |(A.mulVec x) i| ≤ 1/2 then (1:ℝ) else 0) := by
  -- The half-box is measurable.
  have hS2 : MeasurableSet {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1/2} := by measurability
  -- The integral of the indicator of the half-box is its (real) measure.
  have hint : (∫ x : Fin k → ℝ, (if ∀ i, |(A.mulVec x) i| ≤ 1/2 then (1:ℝ) else 0))
      = (MeasureTheory.volume {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1/2}).toReal := by
    rw [← MeasureTheory.measureReal_def]
    rw [← MeasureTheory.integral_indicator_one (μ := MeasureTheory.volume) hS2]
    congr 1 with x
    simp [Set.indicator_apply]
  -- The two boxes are related by the homothety `x ↦ 2 • x`.
  have hset : (2:ℝ) • {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1/2}
      = {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1} := by
    ext x
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      intro i
      have h2 : (A.mulVec ((2:ℝ) • y)) i = 2 * (A.mulVec y) i := by
        rw [Matrix.mulVec_smul]; simp
      rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have := hy i
      linarith
    · intro hx
      refine ⟨(1/2:ℝ) • x, ?_, ?_⟩
      · intro i
        have h1 : (A.mulVec ((1/2:ℝ) • x)) i = (1/2) * (A.mulVec x) i := by
          rw [Matrix.mulVec_smul]; simp
        rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/2:ℝ))]
        have := hx i
        linarith
      · rw [smul_smul]; norm_num
  -- Scaling a set in `ℝ^k` multiplies its Lebesgue measure by `2^k`.
  have hvol : MeasureTheory.volume {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1}
      = ENNReal.ofReal (2^k) * MeasureTheory.volume {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1/2} := by
    rw [← hset, MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := MeasureTheory.volume) (r := 2)
      (by norm_num)]
    simp [Module.finrank_fintype_fun_eq_card]
  rw [hint, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_le_of_orthonormal -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If a real `n × k` matrix has orthonormal columns (i.e. `Bᵀ B = 1`), then there can be at
most `n` of them: `k ≤ n`.  Proof via ranks: `k = rank (Bᵀ B) ≤ rank (Bᵀ) = rank B ≤ n`. -/
theorem card_le_of_orthonormal {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : B.transpose * B = 1) : k ≤ n := by
  have h1 : (B.transpose * B).rank = k := by rw [hB, Matrix.rank_one, Fintype.card_fin]
  have h2 : (B.transpose * B).rank ≤ B.rank := by
    calc (B.transpose * B).rank ≤ B.transpose.rank := Matrix.rank_mul_le_left B.transpose B
      _ = B.rank := Matrix.rank_transpose B
  have h3 : B.rank ≤ n := Matrix.rank_le_height B
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.tubeSwap -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false
set_option linter.deprecated false

namespace Work.BW

open MeasureTheory MeasureTheory.Measure Set Matrix

/-- The integrand of the tube-swap statement: the indicator of the set of pairs `(x,y)`
for which every coordinate of `B x + Bp y` has absolute value at most `1/2`. -/
noncomputable def tubeIntegrand {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (Bp : Matrix (Fin n) (Fin (n - k)) ℝ) (x : Fin k → ℝ) (y : Fin (n-k) → ℝ) : ℝ :=
  if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then 1 else 0

theorem tubeSwap {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : B.transpose * B = 1)
    (Bp : Matrix (Fin n) (Fin (n-k)) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : Fin k → ℝ, ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
        (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0))
      = ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
          ∫ x : Fin k → ℝ,
            (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) := by
  classical
  set s : Set (Fin (n-k) → ℝ) :=
    Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)) with hsdef
  set C : ℝ := 1/2 + ∑ p : Fin n, ∑ j : Fin (n-k), |Bp p j| * (δ/2) with hCdef
  set V : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (-C) C) with hVdef
  set W : Set (Fin k → ℝ) := (fun v : Fin n → ℝ => B.transpose.mulVec v) '' V with hWdef
  change (∫ x : Fin k → ℝ, ∫ y in s, tubeIntegrand B Bp x y)
      = ∫ y in s, ∫ x : Fin k → ℝ, tubeIntegrand B Bp x y
  -- measurability / compactness of the two boxes and of `W`
  have hs_meas : MeasurableSet s := by
    rw [hsdef]
    exact MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Icc)
  have hs_compact : IsCompact s := by
    rw [hsdef]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hs_fin : volume s < ⊤ := hs_compact.measure_lt_top
  have hV_compact : IsCompact V := by
    rw [hVdef]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hT_cont : Continuous (fun v : Fin n → ℝ => B.transpose.mulVec v) := by
    rw [show (fun v : Fin n → ℝ => B.transpose.mulVec v)
        = (⇑(Matrix.toLin' B.transpose) : (Fin n → ℝ) → (Fin k → ℝ)) from
          by funext v; rw [Matrix.toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hW_compact : IsCompact W := by
    rw [hWdef]
    exact hV_compact.image hT_cont
  have hW_fin : volume W < ⊤ := hW_compact.measure_lt_top
  -- key pointwise fact: outside `W` the integrand vanishes on the tube over `s`
  have hkey : ∀ x y, y ∈ s → x ∉ W → tubeIntegrand B Bp x y = 0 := by
    intro x y hy hxW
    unfold tubeIntegrand
    rw [if_neg]
    intro hc
    apply hxW
    rw [hWdef]
    refine ⟨B.mulVec x, ?_, ?_⟩
    · rw [hVdef]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
      intro i
      have hy' : ∀ j : Fin (n-k), |y j| ≤ δ/2 := by
        have hy2 := hy
        rw [hsdef, Set.mem_pi] at hy2
        intro j
        exact abs_le.mpr (Set.mem_Icc.mp (hy2 j trivial))
      have h1 : |(B.mulVec x) i| ≤ 1/2 + |(Bp.mulVec y) i| := by
        have he : (B.mulVec x) i = (B.mulVec x + Bp.mulVec y) i - (Bp.mulVec y) i := by
          simp only [Pi.add_apply]; ring
        calc |(B.mulVec x) i| = |(B.mulVec x + Bp.mulVec y) i - (Bp.mulVec y) i| := by rw [he]
          _ = |(B.mulVec x + Bp.mulVec y) i + -(Bp.mulVec y) i| := by rw [sub_eq_add_neg]
          _ ≤ |(B.mulVec x + Bp.mulVec y) i| + |-(Bp.mulVec y) i| := abs_add_le _ _
          _ = |(B.mulVec x + Bp.mulVec y) i| + |(Bp.mulVec y) i| := by rw [abs_neg]
          _ ≤ 1/2 + |(Bp.mulVec y) i| := add_le_add (hc i) le_rfl
      have h2 : |(Bp.mulVec y) i| ≤ ∑ j : Fin (n-k), |Bp i j| * (δ/2) := by
        calc |(Bp.mulVec y) i| = |∑ j, Bp i j * y j| := by
                simp only [Matrix.mulVec, dotProduct]
          _ ≤ ∑ j, |Bp i j * y j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |Bp i j| * |y j| := by simp only [abs_mul]
          _ ≤ ∑ j, |Bp i j| * (δ/2) :=
              Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hy' j) (abs_nonneg _))
      have h2' : (∑ j : Fin (n-k), |Bp i j| * (δ/2))
          ≤ ∑ p : Fin n, ∑ j : Fin (n-k), |Bp p j| * (δ/2) := by
        have hslem := Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun p : Fin n => ∑ j : Fin (n-k), |Bp p j| * (δ/2))
          (fun p _ => Finset.sum_nonneg
            (fun j _ => mul_nonneg (abs_nonneg _) (by positivity)))
          (Finset.mem_univ i)
        simpa using hslem
      have h3 : 1/2 + |(Bp.mulVec y) i| ≤ C := by
        rw [hCdef]; linarith [h2, h2']
      exact Set.mem_Icc.mpr (abs_le.mp (h1.trans h3))
    · show B.transpose.mulVec (B.mulVec x) = x
      rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  -- measurability of the integrand on the product
  have hmvB : Continuous (fun x : Fin k → ℝ => B.mulVec x) := by
    rw [show (fun x : Fin k → ℝ => B.mulVec x)
        = (⇑(Matrix.toLin' B) : (Fin k → ℝ) → (Fin n → ℝ)) from
          by funext x; rw [Matrix.toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hmvBp : Continuous (fun y : Fin (n-k) → ℝ => Bp.mulVec y) := by
    rw [show (fun y : Fin (n-k) → ℝ => Bp.mulVec y)
        = (⇑(Matrix.toLin' Bp) : (Fin (n-k) → ℝ) → (Fin n → ℝ)) from
          by funext y; rw [Matrix.toLin'_apply]]
    exact LinearMap.continuous_of_finiteDimensional _
  have hK_meas : MeasurableSet {v : Fin n → ℝ | ∀ i, |v i| ≤ 1/2} := by
    have he : {v : Fin n → ℝ | ∀ i, |v i| ≤ 1/2} = ⋂ i, {v : Fin n → ℝ | |v i| ≤ 1/2} := by
      ext v; simp
    rw [he]
    refine MeasurableSet.iInter (fun i => ?_)
    have hi : {v : Fin n → ℝ | |v i| ≤ 1/2}
        = (fun v : Fin n → ℝ => v i) ⁻¹' Set.Icc (-(1/2)) (1/2) := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc]; exact abs_le
    rw [hi]
    exact measurableSet_Icc.preimage (continuous_apply i).measurable
  have hcond : MeasurableSet {p : (Fin k → ℝ) × (Fin (n-k) → ℝ) |
      ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2} := by
    have he : {p : (Fin k → ℝ) × (Fin (n-k) → ℝ) |
          ∀ i, |(B.mulVec p.1 + Bp.mulVec p.2) i| ≤ 1/2}
        = (fun p : (Fin k → ℝ) × (Fin (n-k) → ℝ) => B.mulVec p.1 + Bp.mulVec p.2) ⁻¹'
            {v : Fin n → ℝ | ∀ i, |v i| ≤ 1/2} := rfl
    rw [he]
    exact hK_meas.preimage
      (((hmvB.comp continuous_fst).add (hmvBp.comp continuous_snd)).measurable)
  have hF_meas : Measurable
      (fun p : (Fin k → ℝ) × (Fin (n-k) → ℝ) => tubeIntegrand B Bp p.1 p.2) := by
    simp only [tubeIntegrand]
    exact Measurable.ite hcond measurable_const measurable_const
  -- the product measure with both sides restricted is finite
  haveI : IsFiniteMeasure ((volume.restrict W).prod (volume.restrict s)) := by
    refine ⟨?_⟩
    rw [show (univ : Set ((Fin k → ℝ) × (Fin (n-k) → ℝ))) = univ ×ˢ univ from
      Set.univ_prod_univ.symm]
    rw [Measure.prod_prod]
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hW_fin hs_fin
  -- integrability of the integrand
  have hint : Integrable (Function.uncurry (tubeIntegrand B Bp))
      ((volume.restrict W).prod (volume.restrict s)) := by
    refine Integrable.of_bound ?_ 1 ?_
    · rw [Function.uncurry_def]
      exact hF_meas.aestronglyMeasurable
    · filter_upwards with z
      rw [Function.uncurry_def]
      simp only [tubeIntegrand]
      split_ifs <;> norm_num
  have hfub := integral_integral_swap (f := tubeIntegrand B Bp) hint
  calc (∫ x : Fin k → ℝ, ∫ y in s, tubeIntegrand B Bp x y)
      = ∫ x in W, ∫ y in s, tubeIntegrand B Bp x y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => setIntegral_eq_zero_of_forall_eq_zero
            (fun y hy => hkey x y hy hx))).symm
    _ = ∫ y in s, ∫ x in W, tubeIntegrand B Bp x y := hfub
    _ = ∫ y in s, ∫ x : Fin k → ℝ, tubeIntegrand B Bp x y := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hs_meas] with y hy
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hkey x y hy hx)

end Work.BW

end

/- SOURCE: Submission.Work.BW.vaalerVolumeAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

namespace Work.BW

open MeasureTheory Set Pointwise Filter
open scoped ENNReal Pointwise

private theorem bwLocal159_PLm_volume_real : PLm (volume : Measure ℝ) := by
  intro f g m hf hg hm lam h0 h1 hhyp
  exact prekopaLeindlerOneDim f g m hf.aemeasurable hg.aemeasurable hm.aemeasurable h0 h1
    (fun x y => by simpa [smul_eq_mul] using hhyp x y)

private theorem bwLocal159_PLm_volume_finZero : PLm (volume : Measure (Fin 0 → ℝ)) := by
  intro f g m hf hg hm lam h0 h1 hhyp
  set x₀ : Fin 0 → ℝ := 0 with hx₀
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  have hInt : ∀ u : (Fin 0 → ℝ) → ℝ≥0∞,
      ∫⁻ x, u x ∂(volume : Measure (Fin 0 → ℝ)) = u x₀ := by
    intro u
    calc ∫⁻ x, u x ∂(volume : Measure (Fin 0 → ℝ))
        = ∫⁻ _x : Fin 0 → ℝ, u x₀ ∂(volume : Measure (Fin 0 → ℝ)) :=
          lintegral_congr fun x => congrArg u (Subsingleton.elim x x₀)
      _ = u x₀ * (volume : Measure (Fin 0 → ℝ)) Set.univ := lintegral_const _
      _ = u x₀ := by rw [hvol, mul_one]
  rw [hInt f, hInt g, hInt m]
  have hpt : lam • x₀ + (1 - lam) • x₀ = x₀ := Subsingleton.elim _ _
  have hh := hhyp x₀ x₀
  rwa [hpt] at hh

private theorem bwLocal159_PLm_volume_fin : ∀ n : ℕ, PLm (volume : Measure (Fin n → ℝ))
  | 0 => bwLocal159_PLm_volume_finZero
  | (n+1) => by
      haveI : SFinite (volume : Measure (Fin n → ℝ)) := inferInstance
      have hprod : PLm ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
        PLm.tensor (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure ℝ))
          (bwLocal159_PLm_volume_fin n) bwLocal159_PLm_volume_real
      exact PLm.transport (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
        (piFinSuccAbove_linear n) hprod

private theorem bwLocal159_PL_fin {n : ℕ} (f g m : (Fin n → ℝ) → ℝ≥0∞)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hm : AEMeasurable m volume)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (h : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ m (lam • x + (1 - lam) • y)) :
    (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) ≤ ∫⁻ x, m x :=
  (bwLocal159_PLm_volume_fin n).to_PL f g m hf hg hm h0 h1 h


private lemma bwLocal159_volume_fin_neg {n : ℕ} (S : Set (Fin n → ℝ)) : volume (-S) = volume S := by
  have h : (volume : Measure (Fin n → ℝ)).IsNegInvariant := inferInstance
  exact Measure.measure_neg (volume : Measure (Fin n → ℝ)) S

/-- Non-dependent wrapper for `Fin.insertNth` at a fixed slot. -/
private def bwLocal159_ins {n : ℕ} (k : Fin (n+1)) (s : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) k s x

private lemma bwLocal159_ins_apply_self {n : ℕ} (k : Fin (n+1)) (s : ℝ) (x : Fin n → ℝ) :
    bwLocal159_ins k s x k = s := by
  simp [bwLocal159_ins, Fin.insertNth_apply_same]

private lemma bwLocal159_ins_apply_succAbove {n : ℕ} (k : Fin (n+1)) (s : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    bwLocal159_ins k s x (k.succAbove j) = x j := by
  simp [bwLocal159_ins, Fin.insertNth_apply_succAbove]

private lemma bwLocal159_ins_neg {n : ℕ} (k : Fin (n+1)) (s : ℝ) (x : Fin n → ℝ) :
    bwLocal159_ins k (-s) (-x) = -bwLocal159_ins k s x := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with h | ⟨i, rfl⟩
  · subst h; simp [bwLocal159_ins_apply_self]
  · simp [bwLocal159_ins_apply_succAbove]

private lemma bwLocal159_ins_neg' {n : ℕ} (k : Fin (n+1)) (s : ℝ) (x : Fin n → ℝ) :
    bwLocal159_ins k s (-x) = -(bwLocal159_ins k (-s) x) := by
  have := bwLocal159_ins_neg k (-s) x
  simpa only [neg_neg] using this

private lemma bwLocal159_ins_add_smul {n : ℕ} (k : Fin (n+1)) (s₁ s₂ : ℝ) (x y : Fin n → ℝ) (a b : ℝ) :
    bwLocal159_ins k (a * s₁ + b * s₂) (a • x + b • y) = a • bwLocal159_ins k s₁ x + b • bwLocal159_ins k s₂ y := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with h | ⟨i, rfl⟩
  · subst h; simp [bwLocal159_ins_apply_self]
  · simp [bwLocal159_ins_apply_succAbove]

private lemma bwLocal159_convex_sliceSet {n : ℕ} {D : Set (Fin (n+1) → ℝ)} (hconv : Convex ℝ D)
    (k : Fin (n+1)) (s : ℝ) : Convex ℝ {x : Fin n → ℝ | bwLocal159_ins k s x ∈ D} := by
  intro x hx y hy a b ha hb hab
  have hx' : bwLocal159_ins k s x ∈ D := hx
  have hy' : bwLocal159_ins k s y ∈ D := hy
  show bwLocal159_ins k s (a • x + b • y) ∈ D
  have h1 : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
  rw [← h1, bwLocal159_ins_add_smul]
  exact hconv hx' hy' ha hb hab

private lemma bwLocal159_sliceSet_neg {n : ℕ} (D : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hsym : D = -D) (s : ℝ) :
    {x : Fin n → ℝ | bwLocal159_ins k (-s) x ∈ D} = -{x : Fin n → ℝ | bwLocal159_ins k s x ∈ D} := by
  have hmem : ∀ y : Fin (n+1) → ℝ, y ∈ D ↔ -y ∈ D :=
    fun y => ((Set.ext_iff.mp hsym) y).trans Set.mem_neg
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_neg]
  constructor
  · intro hx
    rw [bwLocal159_ins_neg']
    exact (hmem (bwLocal159_ins k (-s) x)).mp hx
  · intro hx
    refine (hmem (bwLocal159_ins k (-s) x)).mpr ?_
    rw [← bwLocal159_ins_neg']
    exact hx

/-- An even log-concave function `ℝ → ℝ≥0∞` is antitone on `[0, ∞)`. -/
private theorem bwLocal159_evenLogConcaveAntitone (V : ℝ → ℝ≥0∞)
    (heven : ∀ s, V (-s) = V s)
    (hlc : ∀ s₁ s₂ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      V (a * s₁ + b * s₂) ≥ V s₁ ^ a * V s₂ ^ b) :
    AntitoneOn V (Set.Ici 0) := by
  intro s hs s' hs' hss'
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ s' from hs') with h0 | hpos
  · have : s = 0 := le_antisymm (h0 ▸ hss') hs
    simp [this, h0]
  · set a : ℝ := (1 - s/s')/2 with ha_def
    set b : ℝ := (1 + s/s')/2 with hb_def
    have ha : 0 ≤ a := by
      have h1 : s/s' ≤ 1 := (div_le_one hpos).mpr hss'
      simp only [ha_def]; linarith
    have hb : 0 ≤ b := by
      have hsdiv : 0 ≤ s/s' := div_nonneg hs (le_of_lt hpos)
      simp only [hb_def]; linarith
    have hab : a + b = 1 := by simp only [ha_def, hb_def]; ring
    have hkey := hlc (-s') s' a b ha hb hab
    have harg : a * (-s') + b * s' = s := by
      simp only [ha_def, hb_def]; field_simp; ring
    rw [harg] at hkey
    rw [heven s'] at hkey
    have hsp : V s' ^ a * V s' ^ b = V s' := by
      rw [← ENNReal.rpow_add_of_nonneg a b ha hb, hab, ENNReal.rpow_one]
    rw [hsp] at hkey
    exact hkey

/-- The abstract Prékopa–Leindler hypothesis for `ℝⁿ`. -/
private def bwLocal159_PLHyp (n : ℕ) : Prop :=
  ∀ (f g m : (Fin n → ℝ) → ℝ≥0∞),
    AEMeasurable f volume → AEMeasurable g volume → AEMeasurable m volume →
    ∀ {lam : ℝ}, 0 < lam → lam < 1 →
    (∀ x y, m (lam • x + (1 - lam) • y) ≥ f x ^ lam * g y ^ (1 - lam)) →
    ∫⁻ x, m x ≥ (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam)

/-- Log-concavity of the slice-volume function, from Prékopa–Leindler. -/
private lemma bwLocal159_slice_logconcave {n : ℕ} (D : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hconv : Convex ℝ D)
    (s₁ s₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    volume {x : Fin n → ℝ | bwLocal159_ins k (a * s₁ + b * s₂) x ∈ D}
      ≥ (volume {x : Fin n → ℝ | bwLocal159_ins k s₁ x ∈ D}) ^ a
        * (volume {x : Fin n → ℝ | bwLocal159_ins k s₂ x ∈ D}) ^ b := by
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp [ENNReal.rpow_zero, ENNReal.rpow_one]
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp [ENNReal.rpow_zero, ENNReal.rpow_one]
  have ha1' : a < 1 := by linarith
  have h1a : 1 - a = b := by linarith
  set S₁ : Set (Fin n → ℝ) := {x | bwLocal159_ins k s₁ x ∈ D} with hS₁def
  set S₂ : Set (Fin n → ℝ) := {x | bwLocal159_ins k s₂ x ∈ D} with hS₂def
  set S₃ : Set (Fin n → ℝ) := {x | bwLocal159_ins k (a * s₁ + b * s₂) x ∈ D} with hS₃def
  have hc₁ : Convex ℝ S₁ := bwLocal159_convex_sliceSet hconv k s₁
  have hc₂ : Convex ℝ S₂ := bwLocal159_convex_sliceSet hconv k s₂
  have hc₃ : Convex ℝ S₃ := bwLocal159_convex_sliceSet hconv k (a * s₁ + b * s₂)
  have hf₁ : AEMeasurable (S₁.indicator (fun _ => (1:ℝ≥0∞))) volume :=
    aemeasurable_const.indicator₀ (hc₁.nullMeasurableSet volume)
  have hf₂ : AEMeasurable (S₂.indicator (fun _ => (1:ℝ≥0∞))) volume :=
    aemeasurable_const.indicator₀ (hc₂.nullMeasurableSet volume)
  have hf₃ : AEMeasurable (S₃.indicator (fun _ => (1:ℝ≥0∞))) volume :=
    aemeasurable_const.indicator₀ (hc₃.nullMeasurableSet volume)
  have hmain : ∀ x y, (S₃.indicator (fun _ => (1:ℝ≥0∞))) (a • x + (1 - a) • y)
      ≥ (S₁.indicator (fun _ => (1:ℝ≥0∞))) x ^ a * (S₂.indicator (fun _ => (1:ℝ≥0∞))) y ^ (1 - a) := by
    intro x y
    rw [h1a]
    by_cases hx : x ∈ S₁
    · by_cases hy : y ∈ S₂
      · have hx' : bwLocal159_ins k s₁ x ∈ D := by simpa only [hS₁def, Set.mem_setOf_eq] using hx
        have hy' : bwLocal159_ins k s₂ y ∈ D := by simpa only [hS₂def, Set.mem_setOf_eq] using hy
        have hmem : a • x + b • y ∈ S₃ := by
          rw [hS₃def]
          show bwLocal159_ins k (a * s₁ + b * s₂) (a • x + b • y) ∈ D
          rw [bwLocal159_ins_add_smul]
          exact hconv hx' hy' ha hb hab
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
        simp [ENNReal.one_rpow]
      · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hbpos, mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hapos, zero_mul]
      exact zero_le
  have happ := bwLocal159_PL_fin (S₁.indicator (fun _ => (1:ℝ≥0∞))) (S₂.indicator (fun _ => (1:ℝ≥0∞)))
      (S₃.indicator (fun _ => (1:ℝ≥0∞))) hf₁ hf₂ hf₃ hapos ha1' hmain
  have hvol₁ : ∫⁻ x, (S₁.indicator (fun _ => (1:ℝ≥0∞))) x ∂volume = volume S₁ := by
    rw [lintegral_indicator₀ (hc₁.nullMeasurableSet volume), setLIntegral_one]
  have hvol₂ : ∫⁻ x, (S₂.indicator (fun _ => (1:ℝ≥0∞))) x ∂volume = volume S₂ := by
    rw [lintegral_indicator₀ (hc₂.nullMeasurableSet volume), setLIntegral_one]
  have hvol₃ : ∫⁻ x, (S₃.indicator (fun _ => (1:ℝ≥0∞))) x ∂volume = volume S₃ := by
    rw [lintegral_indicator₀ (hc₃.nullMeasurableSet volume), setLIntegral_one]
  rw [hvol₁, hvol₂, hvol₃, h1a] at happ
  simpa only [hS₁def, hS₂def, hS₃def] using happ

/-- The statement of `unweightedSlice` written with the wrapper `bwLocal159_ins`. -/
private theorem bwLocal159_unweightedSlice_ins {n : ℕ} (D : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hconv : Convex ℝ D) (hsym : D = -D) :
    (∀ s, (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k (-s) x ∈ D}
        = (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) ∧
    (AntitoneOn (fun s : ℝ => (volume : Measure (Fin n → ℝ))
        {x | bwLocal159_ins k s x ∈ D}) (Set.Ici 0)) := by
  constructor
  · intro s
    rw [bwLocal159_sliceSet_neg D k hsym s, bwLocal159_volume_fin_neg]
  · have hlc : ∀ s₁ s₂ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (fun s : ℝ => (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) (a * s₁ + b * s₂)
          ≥ (fun s : ℝ => (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) s₁ ^ a
            * (fun s : ℝ => (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) s₂ ^ b :=
      fun s₁ s₂ a b ha hb hab => bwLocal159_slice_logconcave D k hconv s₁ s₂ a b ha hb hab
    have heven : ∀ s : ℝ,
        (fun s : ℝ => (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) (-s)
          = (fun s : ℝ => (volume : Measure (Fin n → ℝ)) {x | bwLocal159_ins k s x ∈ D}) s := by
      intro s
      simp only [bwLocal159_sliceSet_neg D k hsym s, bwLocal159_volume_fin_neg]
    exact bwLocal159_evenLogConcaveAntitone _ heven hlc


private theorem bwLocal159_unweightedSliceAux {n : ℕ} (D : Set (Fin (n+1) → ℝ)) (k : Fin (n+1))
    (hconv : Convex ℝ D) (hsym : D = -D) :
    AntitoneOn (fun s : ℝ => (volume : Measure (Fin n → ℝ))
        {x | Fin.insertNth k s x ∈ D}) (Set.Ici 0) :=
  (bwLocal159_unweightedSlice_ins D k hconv hsym).2

/-! ## Vaaler's peeling lemma -/

/-! ## Vaaler's peeling lemma -/

theorem vaalerPeelAux {m : ℕ} (U : Set (Fin (m+1) → ℝ)) (j : Fin (m+1))
    (hconv : Convex ℝ U) (hsym : U = -U) (hcl : IsClosed U)
    (g : Fin (m+1) → ℝ → ℝ) (hg_even : ∀ k x, g k (-x) = g k x)
    (hg_anti : ∀ k, AntitoneOn (g k) (Set.Ici 0))
    (hg_nn : ∀ k x, 0 ≤ g k x) (hg_meas : ∀ k, Measurable (g k))
    (hg_int : ∀ k, MeasureTheory.Integrable (g k))
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (hψ_int : MeasureTheory.Integrable ψ)
    (hpeak : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, (g j x - ψ x) ≤ 0) :
    ∫ u in U, ∏ k, g k (u k)
      ≤ ∫ u in U, ψ (u j) * ∏ i, g (j.succAbove i) (u (j.succAbove i)) := by
  classical
  have hU : MeasurableSet U := hcl.measurableSet
  -- The remaining weight functions, indexed by `Fin m`.
  set H : Fin m → ℝ → ℝ := fun i => g (j.succAbove i) with hHdef
  have hH_even : ∀ i x, H i (-x) = H i x := fun i x => hg_even (j.succAbove i) x
  have hH_anti : ∀ i, AntitoneOn (H i) (Set.Ici 0) := fun i => hg_anti (j.succAbove i)
  have hH_nn : ∀ i x, 0 ≤ H i x := fun i x => hg_nn (j.succAbove i) x
  have hH_meas : ∀ i, Measurable (H i) := fun i => hg_meas (j.succAbove i)
  have hH_int : ∀ i, MeasureTheory.Integrable (H i) := fun i => hg_int (j.succAbove i)
  -- The peaked slice weight.
  set lam : ℝ → ℝ := fun t =>
    ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i) with hlamdef
  -- Fubini: both sides are integrals against `lam`.
  have hFg := sliceFubiniIntegrable U j hU (g j) (hg_meas j) (hg_int j) H hH_meas hH_int
  have hFp := sliceFubiniIntegrable U j hU ψ hψ_meas hψ_int H hH_meas hH_int
  have hIntG : MeasureTheory.Integrable (fun t : ℝ => g j t * lam t) := by
    change MeasureTheory.Integrable (fun t : ℝ => g j t *
      ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i))
    exact hFg.1
  have hIntP : MeasureTheory.Integrable (fun t : ℝ => ψ t * lam t) := by
    change MeasureTheory.Integrable (fun t : ℝ => ψ t *
      ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i))
    exact hFp.1
  have hLid : (∫ u in U, g j (u j) * ∏ i, H i (u (j.succAbove i))) = ∫ t, g j t * lam t := by
    change (∫ u in U, g j (u j) * ∏ i, H i (u (j.succAbove i)))
      = ∫ t, g j t * ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i)
    exact hFg.2
  have hRid : (∫ u in U, ψ (u j) * ∏ i, H i (u (j.succAbove i))) = ∫ t, ψ t * lam t := by
    change (∫ u in U, ψ (u j) * ∏ i, H i (u (j.succAbove i)))
      = ∫ t, ψ t * ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i)
    exact hFp.2
  -- `lam` is a peaked weight: even, non-negative, measurable and antitone on `[0,∞)`.
  have hlam_even : ∀ t, lam (-t) = lam t := by
    intro t
    change (∫ y in {x : Fin m → ℝ | Fin.insertNth j (-t) x ∈ U}, ∏ i, H i (y i))
      = ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i)
    exact sliceIntegralEven U j hsym hcl H hH_even hH_meas t
  have hlam_anti : AntitoneOn lam (Set.Ici 0) := by
    change AntitoneOn (fun t : ℝ =>
      ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i)) (Set.Ici 0)
    exact layerCakeReduction U j hconv hsym hcl H hH_even hH_anti hH_nn hH_meas hH_int
      (fun D hcv hsy => bwLocal159_unweightedSliceAux D j hcv hsy)
  have hlam_meas : Measurable lam := by
    change Measurable (fun t : ℝ =>
      ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i))
    exact vaalerSliceMeasurable U j hcl H hH_meas
  have hlam_nn : ∀ t, 0 ≤ lam t := by
    intro t
    change 0 ≤ ∫ y in {x : Fin m → ℝ | Fin.insertNth j t x ∈ U}, ∏ i, H i (y i)
    exact MeasureTheory.integral_nonneg (fun y => Finset.prod_nonneg (fun i _ => hH_nn i (y i)))
  -- The one-dimensional Vaaler inequality.
  have hint : MeasureTheory.Integrable (fun t : ℝ => (g j t - ψ t) * lam t) := by
    have heq : (fun t : ℝ => (g j t - ψ t) * lam t)
        = fun t : ℝ => g j t * lam t - ψ t * lam t := by
      funext t; ring
    rw [heq]
    exact hIntG.sub hIntP
  have hOne : ∫ t, (fun t : ℝ => g j t - ψ t) t * lam t ≤ 0 :=
    peakedWeightOneDim (φ := fun t : ℝ => g j t - ψ t) (W := lam)
      ((hg_meas j).sub hψ_meas) hlam_meas hlam_even hlam_anti hlam_nn hint
      (fun a ha => hpeak a ha)
  have hsub : ∫ t, (g j t - ψ t) * lam t = (∫ t, g j t * lam t) - (∫ t, ψ t * lam t) := by
    have h1 : (fun t : ℝ => (g j t - ψ t) * lam t)
        = fun t : ℝ => (fun s : ℝ => g j s * lam s) t - (fun s : ℝ => ψ s * lam s) t := by
      funext t
      ring
    rw [h1, MeasureTheory.integral_sub hIntG hIntP]
  have hLHS : ∫ u in U, ∏ k, g k (u k) = ∫ t, g j t * lam t := by
    rw [← hLid]
    refine MeasureTheory.setIntegral_congr_fun hU (fun u _ => ?_)
    simpa only [hHdef] using Fin.prod_univ_succAbove (fun k => g k (u k)) j
  have hRHS : (∫ u in U, ψ (u j) * ∏ i, g (j.succAbove i) (u (j.succAbove i)))
      = ∫ t, ψ t * lam t := hRid
  rw [hLHS, hRHS]
  calc ∫ t, g j t * lam t
      = (∫ t, ψ t * lam t) + ∫ t, (g j t - ψ t) * lam t := by rw [hsub]; ring
    _ ≤ (∫ t, ψ t * lam t) + 0 :=
        add_le_add le_rfl (by simpa using hOne)
    _ = ∫ t, ψ t * lam t := by ring


private lemma bwLocal159_hpeak_gd_ud : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, gd x ≤ ∫ x in Set.Icc (-a) a, ud x := by
  intro a ha
  have h := vaalerOneDimPeaked a ha
  have e1 : (∫ x in Set.Icc (-a) a, gd x)
      = ∫ x in Set.Icc (-a) a, Real.exp (-(Real.pi * x^2)) :=
    setIntegral_congr_fun measurableSet_Icc (fun x _ => rfl)
  have e2 : (∫ x in Set.Icc (-a) a, ud x)
      = ∫ x in Set.Icc (-a) a, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1 : ℝ)) x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    unfold ud
    rw [show Set.Icc (-1/2 : ℝ) (1/2) = Set.Icc (-(1/2 : ℝ)) (1/2) from by
      rw [show (-1/2 : ℝ) = -(1/2) by norm_num]]
  rw [e1, e2]; exact h

/-- Difference form of the 1-D peakedness. -/
private lemma bwLocal159_hpeak_gd_sub_ud : ∀ a, 0 ≤ a → ∫ x in Set.Icc (-a) a, (gd x - ud x) ≤ 0 := by
  intro a ha
  rw [integral_sub gd_int.integrableOn ud_int.integrableOn]
  linarith [bwLocal159_hpeak_gd_ud a ha]

/-- Real-integral form of the theorem. -/
private theorem bwLocal159_main_ineq {n : ℕ} (U : Set (Fin n → ℝ))
    (hconv : Convex ℝ U) (hsym : U = -U) (hcl : IsClosed U) :
    ∫ u in U, ∏ i, gd (u i) ≤ ∫ u in U, ∏ i, ud (u i) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact le_refl _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have key : ∀ S : Finset (Fin (m+1)),
        ∫ u in U, ∏ i, (if i ∈ S then gd else ud) (u i) ≤ ∫ u in U, ∏ i, ud (u i) := by
      intro S
      induction S using Finset.induction with
      | empty =>
          simp only [Finset.notMem_empty, if_false]
          exact le_refl _
      | insert j S' hj ih =>
          have hpeel := vaalerPeelAux U j hconv hsym hcl
            (fun k : Fin (m+1) => if k ∈ insert j S' then gd else ud)
            (fun k x => by
              by_cases hk : k ∈ insert j S'
              · simp only [hk, if_true]; exact gd_even x
              · simp only [hk, if_false]; exact ud_even x)
            (fun k => by
              by_cases hk : k ∈ insert j S'
              · simp only [hk, if_true]; exact gd_anti
              · simp only [hk, if_false]; exact ud_anti)
            (fun k x => by
              by_cases hk : k ∈ insert j S'
              · simp only [hk, if_true]; exact gd_nn x
              · simp only [hk, if_false]; exact ud_nn x)
            (fun k => by
              by_cases hk : k ∈ insert j S'
              · simp only [hk, if_true]; exact gd_meas
              · simp only [hk, if_false]; exact ud_meas)
            (fun k => by
              by_cases hk : k ∈ insert j S'
              · simp only [hk, if_true]; exact gd_int
              · simp only [hk, if_false]; exact ud_int)
            ud ud_meas ud_int
            (fun a ha => by
              simp only [Finset.mem_insert_self, if_true]
              exact bwLocal159_hpeak_gd_sub_ud a ha)
          calc ∫ u in U, ∏ i, (if i ∈ insert j S' then gd else ud) (u i)
              ≤ ∫ u in U, ud (u j) *
                  ∏ i, (if j.succAbove i ∈ insert j S' then gd else ud) (u (j.succAbove i)) := hpeel
            _ = ∫ u in U, ∏ i, (if i ∈ S' then gd else ud) (u i) := by
                apply setIntegral_congr_fun hcl.measurableSet
                intro u _
                show ud (u j) *
                      ∏ i, (if j.succAbove i ∈ insert j S' then gd else ud) (u (j.succAbove i))
                    = ∏ i, (if i ∈ S' then gd else ud) (u i)
                rw [Fin.prod_univ_succAbove (fun i : Fin (m+1) =>
                  (if i ∈ S' then gd else ud) (u i)) j]
                simp only [hj, if_false]
                congr 1
                apply Finset.prod_congr rfl
                intro i _
                have hmi : (j.succAbove i ∈ insert j S') ↔ (j.succAbove i ∈ S') := by
                  rw [Finset.mem_insert]
                  constructor
                  · rintro (h | h)
                    · exact absurd h (Fin.succAbove_ne j i)
                    · exact h
                  · exact Or.inr
                simp only [hmi]
            _ ≤ ∫ u in U, ∏ i, ud (u i) := ih
    have hU := key Finset.univ
    simpa only [Finset.mem_univ, if_true] using hU

theorem vaalerPeakedDensityAux (n : ℕ) (U : Set (Fin n → ℝ))
    (hconv : Convex ℝ U) (hsym : U = -U) (hcl : IsClosed U) :
    ∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
      ≥ ∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))) := by
  have hUi : Integrable (fun u : Fin n → ℝ => ∏ i, ud (u i)) := by
    have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => ud) (fun _ => ud_int)
    simpa only [volume_pi] using h
  have hGi : Integrable (fun u : Fin n → ℝ => ∏ i, gd (u i)) := by
    have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => gd) (fun _ => gd_int)
    simpa only [volume_pi] using h
  have hL : (∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)))
      = ENNReal.ofReal (∫ u in U, ∏ i, ud (u i)) := by
    have h1 : (∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i)))
        = ∫⁻ u in U, ENNReal.ofReal (∏ i, ud (u i)) := by
      apply lintegral_congr_ae
      filter_upwards with u
      rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun i => ud (u i))
        (fun i _ => ud_nn (u i))]
      apply Finset.prod_congr rfl
      intro i _
      unfold ud
      rw [show Set.Icc (-1/2 : ℝ) (1/2) = Set.Icc (-(1/2 : ℝ)) (1/2) from by
        rw [show (-1/2 : ℝ) = -(1/2) by norm_num]]
      by_cases h : u i ∈ Set.Icc (-(1/2 : ℝ)) (1/2)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hUi.integrableOn
      (ae_of_all _ (fun u => Finset.prod_nonneg (fun i _ => ud_nn (u i))))]
  have hR : (∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))))
      = ENNReal.ofReal (∫ u in U, ∏ i, gd (u i)) := by
    have h1 : (∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))))
        = ∫⁻ u in U, ENNReal.ofReal (∏ i, gd (u i)) := by
      apply lintegral_congr_ae
      filter_upwards with u
      rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun i => gd (u i))
        (fun i _ => gd_nn (u i))]
      apply Finset.prod_congr rfl
      intro i _
      rw [show Real.exp (- Real.pi * (u i)^2) = gd (u i) from by
        unfold gd; rw [neg_mul]]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hGi.integrableOn
      (ae_of_all _ (fun u => Finset.prod_nonneg (fun i _ => gd_nn (u i))))]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal (bwLocal159_main_ineq U hconv hsym hcl)


theorem isometricSectionAux {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : B.transpose * B = 1) (hk : k ≤ n) :
    1 ≤ ∫ x : Fin k → ℝ, (if (∀ i, |(B.mulVec x) i| ≤ 1/2) then (1:ℝ) else 0) := by
  obtain ⟨Bp, hBp, hBo, _hFub⟩ := orthogonalParameterization B hk hB
  have hpeak : ∀ (U : Set (Fin n → ℝ)), Convex ℝ U → U = -U → IsClosed U →
      ∫⁻ u in U, (∏ i, (Set.Icc (-(1/2 : ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) (u i))
        ≥ ∫⁻ u in U, (∏ i, ENNReal.ofReal (Real.exp (- Real.pi * (u i)^2))) :=
    fun U hc hs hcl => vaalerPeakedDensityAux n U hc hs hcl
  have hdelta : ∀ δ : ℝ, 0 < δ →
      (∏ l : Fin (n-k), ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2))
        ≤ ∫ x : Fin k → ℝ,
            ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
              (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) :=
    fun δ hδ => isometricDelta B hB Bp hBp hBo hk hpeak hδ
  have hdelta' : ∀ δ : ℝ, 0 < δ →
      (∏ l : Fin (n-k), ∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2))
        ≤ ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
            ∫ x : Fin k → ℝ,
              (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0) := by
    intro δ hδ
    rw [← tubeSwap B hB Bp hδ]
    exact hdelta δ hδ
  have htube := vaalerTubeLimit B hB Bp hBp hBo hk
  have hprod : ∀ δ : ℝ, δ ≠ 0 →
      (∏ _ : Fin (n-k), (1/δ) * (∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2)))
        = (1/δ^(n-k)) * ∏ l : Fin (n-k), (∫ t in Set.Icc (-(δ/2)) (δ/2),
            Real.exp (- Real.pi * t^2)) := by
    intro δ hδ
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_pow, one_pow]
  have hb : Tendsto (fun δ : ℝ => (1/δ^(n-k)) *
        ∏ l : Fin (n-k), (∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine (gaussCubeRatio (n-k)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hprod δ (ne_of_gt hδ)
  refine le_of_tendsto_of_tendsto (f := fun δ : ℝ => (1/δ^(n-k) *
        ∏ l : Fin (n-k), (∫ t in Set.Icc (-(δ/2)) (δ/2), Real.exp (- Real.pi * t^2))))
      (g := fun δ : ℝ => (1/δ^(n-k)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (n-k) => Set.Icc (-(δ/2)) (δ/2)),
          ∫ x : Fin k → ℝ,
            (if (∀ i, |(B.mulVec x + Bp.mulVec y) i| ≤ 1/2) then (1:ℝ) else 0)) hb htube ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδpos : (0:ℝ) < δ := hδ
  exact mul_le_mul_of_nonneg_left (hdelta' δ hδ) (by positivity)

theorem vaalerSectionAux {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (2 : ℝ) ^ k / Real.sqrt (A.transpose * A).det ≤
      (MeasureTheory.volume {x : Fin k → ℝ | ∀ i, |(A.mulVec x) i| ≤ 1}).toReal := by
  by_cases hA : (A.transpose * A).det = 0
  · rw [hA, Real.sqrt_zero, div_zero]
    exact ENNReal.toReal_nonneg
  · obtain ⟨B, hB, hEq⟩ := sectionReduction A hA
    have hk : k ≤ n := card_le_of_orthonormal B hB
    have hiso : 1 ≤ ∫ z : Fin k → ℝ, (if ∀ i, |(B.mulVec z) i| ≤ 1/2 then (1:ℝ) else 0) :=
      isometricSectionAux B hB hk
    have hvol := volDilate A hA
    rw [hvol, hEq, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (Real.sqrt (A.transpose * A).det)⁻¹
        = (Real.sqrt (A.transpose * A).det)⁻¹ * 1 := by ring
      _ ≤ (Real.sqrt (A.transpose * A).det)⁻¹ *
            ∫ z : Fin k → ℝ, (if ∀ i, |(B.mulVec z) i| ≤ 1/2 then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hiso (by positivity)


end Work.BW

end

/- SOURCE: Submission.Work.BW.vaaler_minkowski_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Vaaler's sharp form of Minkowski's theorem on linear forms

For an `n × k` real matrix `A` of full column rank (`(Aᵀ A).det ≠ 0`) and `r > 0` with
`√det (Aᵀ A) ≤ r^k`, there is a nonzero integer vector `t` with `‖A t‖_∞ ≤ r`.

The proof has two ingredients:

* Vaaler's geometric inequality `Work.BW.vaalerSection`, giving the sharp lower bound for the
  `k`-dimensional volume of the bwLocal160_tube `{x | ‖A x‖_∞ ≤ 1}`;
* Minkowski's convex body theorem for the standard lattice `ℤᵏ ⊆ ℝᵏ`, applied to the bwLocal160_tube.
-/

set_option linter.unusedVariables false

namespace Work.BW

open MeasureTheory Module Matrix
open scoped Pointwise

/-- The closed bwLocal160_tube `{x | ‖A x‖_∞ ≤ r}`. -/
private def bwLocal160_tube {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, |(A.mulVec x) i| ≤ r}

/-- The Gram determinant `det (Aᵀ A)` is nonnegative. -/
private lemma bwLocal160_gram_det_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    0 ≤ (A.transpose * A).det := by
  have h : (A.conjTranspose * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hc : A.conjTranspose = A.transpose := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hc] at h
  exact h.det_nonneg

/-- **Vaaler's inequality.** The volume of the bwLocal160_tube is at least `2^k r^k / √det (Aᵀ A)`. -/
private lemma bwLocal160_volume_tube_ge {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : (A.transpose * A).det ≠ 0) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 ^ k * r ^ k / Real.sqrt (A.transpose * A).det) ≤ volume (bwLocal160_tube A r) := by
  have hscale : volume (bwLocal160_tube A r) = ENNReal.ofReal (r ^ k) * volume (bwLocal160_tube A 1) := by
    have hset : bwLocal160_tube A r = r • bwLocal160_tube A 1 := by
      ext x
      rw [Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨r⁻¹ • x, ?_, ?_⟩
        · intro i
          rw [Matrix.mulVec_smul]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
          calc r⁻¹ * |(A.mulVec x) i| ≤ r⁻¹ * r :=
                mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hr.le)
            _ = 1 := inv_mul_cancel₀ hr.ne'
        · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      · rintro ⟨y, hy, rfl⟩
        intro i
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_of_nonneg hr.le]
        calc r * |(A.mulVec y) i| ≤ r * 1 := mul_le_mul_of_nonneg_left (hy i) hr.le
          _ = r := mul_one r
    rw [hset, MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := volume) hr.le]
    simp [Module.finrank_fintype_fun_eq_card]
  have hV : ENNReal.ofReal (2 ^ k / Real.sqrt (A.transpose * A).det) ≤ volume (bwLocal160_tube A 1) := by
    have hvs : (2 : ℝ) ^ k / Real.sqrt (A.transpose * A).det ≤ (volume (bwLocal160_tube A 1)).toReal := by
      simpa [bwLocal160_tube] using vaalerSectionAux A
    calc ENNReal.ofReal (2 ^ k / Real.sqrt (A.transpose * A).det)
        ≤ ENNReal.ofReal ((volume (bwLocal160_tube A 1)).toReal) := ENNReal.ofReal_le_ofReal hvs
      _ ≤ volume (bwLocal160_tube A 1) := ENNReal.ofReal_toReal_le
  calc ENNReal.ofReal (2 ^ k * r ^ k / Real.sqrt (A.transpose * A).det)
      = ENNReal.ofReal (r ^ k) * ENNReal.ofReal (2 ^ k / Real.sqrt (A.transpose * A).det) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ r ^ k)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (r ^ k) * volume (bwLocal160_tube A 1) := by gcongr
    _ = volume (bwLocal160_tube A r) := hscale.symm

/-- The strict form: `√det (Aᵀ A) < r^k` yields a nonzero integer vector with `‖A t‖_∞ ≤ r`. -/
private theorem bwLocal160_strict_aux {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : (A.transpose * A).det ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : Real.sqrt (A.transpose * A).det < r ^ k) :
    ∃ t : Fin k → ℤ, t ≠ 0 ∧ ∀ i, |∑ j, A i j * (t j : ℝ)| ≤ r := by
  have hdet_pos : 0 < Real.sqrt (A.transpose * A).det := by
    rw [Real.sqrt_pos]
    exact lt_of_le_of_ne' (bwLocal160_gram_det_nonneg A) hA
  have hvol : (2 : ENNReal) ^ k < volume (bwLocal160_tube A r) := by
    have hle := bwLocal160_volume_tube_ge A hA hr
    have hlt : (2 : ℝ) ^ k < 2 ^ k * r ^ k / Real.sqrt (A.transpose * A).det := by
      rw [lt_div_iff₀ hdet_pos]
      exact mul_lt_mul_of_pos_left h (by positivity)
    have hof : (2 : ENNReal) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
      simp
    rw [hof]
    refine lt_of_lt_of_le ?_ hle
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^k)]
    exact hlt
  haveI : Countable ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k)))).toAddSubgroup) :=
    inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k)))))
  have hFvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin k))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  have hsymm : ∀ x ∈ bwLocal160_tube A r, -x ∈ bwLocal160_tube A r := by
    intro x hx i
    have h1 : (A.mulVec (-x)) i = -(A.mulVec x) i := by simp [Matrix.mulVec_neg]
    rw [h1, abs_neg]; exact hx i
  have hconv : Convex ℝ (bwLocal160_tube A r) := by
    have heq : bwLocal160_tube A r = (Matrix.toLin' A) ⁻¹'
        (Set.univ.pi (fun _ : Fin n => Set.Icc (-r) r)) := by
      ext x
      simp only [bwLocal160_tube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi,
        Matrix.toLin'_apply, Set.mem_Icc, abs_le]
    rw [heq]
    exact (convex_pi (fun i _ => convex_Icc (-r) r)).linear_preimage (Matrix.toLin' A)
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin k)))
      * 2 ^ Module.finrank ℝ (Fin k → ℝ) < volume (bwLocal160_tube A r) := by
    rw [hFvol, one_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hvol
  obtain ⟨x0, hx0ne, hx0mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin k)) volume) hsymm hconv hineq
  have hcoord : ∀ i, ∃ z : ℤ, (x0 : Fin k → ℝ) i = (z : ℝ) := by
    intro i
    have hmem : (x0 : Fin k → ℝ)
        ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) := by simpa using x0.2
    have h :=
      (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin k)) (x0 : Fin k → ℝ)).mp hmem i
    obtain ⟨z, hz⟩ := h
    refine ⟨z, ?_⟩
    rw [Pi.basisFun_repr] at hz
    simpa using hz.symm
  choose z hz using hcoord
  refine ⟨z, ?_, ?_⟩
  · intro hz0
    exact hx0ne (Subtype.ext (funext (fun i => by rw [hz i, hz0]; simp)))
  · intro i
    have hmem : ∀ i, |(A.mulVec (x0 : Fin k → ℝ)) i| ≤ r := hx0mem
    have hmv : (A.mulVec (x0 : Fin k → ℝ)) i = ∑ j, A i j * (x0 : Fin k → ℝ) j :=
      Matrix.mulVec_apply_eq_sum A _ i
    calc |∑ j, A i j * (z j : ℝ)|
        = |∑ j, A i j * (x0 : Fin k → ℝ) j| := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => by rw [← hz j])
      _ = |(A.mulVec (x0 : Fin k → ℝ)) i| := by rw [hmv]
      _ ≤ r := hmem i

theorem vaaler_minkowski_int {n k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : (A.transpose * A).det ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : Real.sqrt (A.transpose * A).det ≤ r ^ k) :
    ∃ t : Fin k → ℤ, t ≠ 0 ∧ ∀ i, |∑ j, A i j * (t j : ℝ)| ≤ r := by
  haveI : Nonempty (Fin k) := ⟨0, by omega⟩
  -- `n ≥ 1` because otherwise `Aᵀ A` would be the zero matrix.
  have hn : n ≠ 0 := by
    rintro rfl
    exact hA (by
      have hz : A.transpose * A = 0 := by
        ext i j
        simp [Matrix.mul_apply]
      rw [hz, Matrix.det_zero])
  -- For every natural `m` a solution exists with target `r * (1 + 1/(m+1))`.
  have hstep : ∀ m : ℕ, ∃ t : Fin k → ℤ, t ≠ 0 ∧
      ∀ i, |∑ j, A i j * (t j : ℝ)| ≤ r * (1 + (1:ℝ)/(m+1)) := by
    intro m
    have hdpos : 0 < r * (1 + (1:ℝ)/(m+1)) := by
      have : (0:ℝ) < 1 + (1:ℝ)/(m+1) := by positivity
      exact mul_pos hr this
    have hlt : Real.sqrt (A.transpose * A).det < (r * (1 + (1:ℝ)/(m+1))) ^ k := by
      have h1 : r < r * (1 + (1:ℝ)/(m+1)) := by
        have : (0:ℝ) < (1:ℝ)/(m+1) := by positivity
        nlinarith [hr]
      have h2 : r ^ k < (r * (1 + (1:ℝ)/(m+1))) ^ k :=
        pow_lt_pow_left₀ h1 hr.le (by omega)
      linarith
    exact bwLocal160_strict_aux A hA hdpos hlt
  have hle2 : ∀ m : ℕ, r * (1 + (1:ℝ)/(m+1)) ≤ 2*r := by
    intro m
    have hm1 : (1:ℝ)/(m+1) ≤ 1 := by
      push_cast
      rw [div_le_iff₀ (by positivity : (0:ℝ) < ((m:ℝ)+1)), one_mul]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith [hr]
  -- The finite set of admissible vectors with target `2 r`.
  set W : Set (Fin k → ℤ) := {t | t ≠ 0 ∧ ∀ i, |∑ j, A i j * (t j : ℝ)| ≤ 2*r} with hWdef
  have hWmem : ∀ t : Fin k → ℤ, t ∈ W ↔ t ≠ 0 ∧ ∀ i, |∑ j, A i j * (t j : ℝ)| ≤ 2*r := by
    intro t; simp [hWdef]
  have hWne : W.Nonempty := by
    obtain ⟨t0, ht0ne, ht0le⟩ := hstep 0
    exact ⟨t0, (hWmem t0).mpr ⟨ht0ne, fun i => le_trans (ht0le i) (hle2 0)⟩⟩
  have hWfin : W.Finite := by
    have hφinj : Function.Injective (fun t : Fin k → ℤ => (fun j => (t j : ℝ))) := by
      intro a b hab
      funext j
      have h := congrFun hab j
      change ((a j : ℤ) : ℝ) = ((b j : ℤ) : ℝ) at h
      exact_mod_cast h
    refine Set.Finite.of_finite_image ?_ (fun a _ b _ hab => hφinj hab)
    have hL : Set.Finite ((bwLocal160_tube A (2*r)) ∩
        (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) : Set (Fin k → ℝ))) := by
      have hc : IsCompact (bwLocal160_tube A (2*r)) := by
        have hpre : bwLocal160_tube A (2*r) = (Matrix.toLin' A) ⁻¹'
            (Set.univ.pi (fun _ : Fin n => Set.Icc (-(2*r)) (2*r))) := by
          ext x
          simp only [bwLocal160_tube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi,
            Matrix.toLin'_apply, Set.mem_Icc, abs_le]
        rw [hpre]
        refine (LinearMap.isClosedEmbedding_of_injective ?_).isCompact_preimage
          (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc))
        rw [LinearMap.ker_eq_bot']
        intro x hx
        have hx' : A.mulVec x = 0 := by simpa [Matrix.toLin'_apply] using hx
        have h2 : (A.transpose * A).mulVec x = 0 := by
          have h1 : (A.transpose * A).mulVec x = A.transpose.mulVec (A.mulVec x) :=
            (Matrix.mulVec_mulVec x A.transpose A).symm
          rw [h1, hx', Matrix.mulVec_zero]
        exact Matrix.mulVec_injective_of_det_ne_zero hA (by rw [h2, Matrix.mulVec_zero])
      exact ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin k)) hc.isBounded
    refine Set.Finite.subset hL ?_
    rintro x ⟨t, htW, rfl⟩
    have htW' := (hWmem t).mp htW
    refine ⟨?_, ?_⟩
    · intro i
      have h1 : (A.mulVec (fun j => (t j : ℝ))) i = ∑ j, A i j * (t j : ℝ) :=
        Matrix.mulVec_apply_eq_sum A _ i
      rw [h1]; exact htW'.2 i
    · change (fun j => (t j : ℝ)) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k)))
      rw [Module.Basis.mem_span_iff_repr_mem]
      intro i
      exact ⟨t i, by rw [Pi.basisFun_repr]; simp⟩
  haveI : Nonempty (Fin n) := ⟨0, Nat.pos_of_ne_zero hn⟩
  -- The `ℓ^∞` norm of `A t`.
  let f : (Fin k → ℤ) → ℝ := fun t =>
    (Finset.univ.image (fun i => |∑ j, A i j * (t j : ℝ)|)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hf_lower : ∀ (t : Fin k → ℤ) (i : Fin n), |∑ j, A i j * (t j : ℝ)| ≤ f t := by
    intro t i
    exact Finset.le_max' (Finset.univ.image (fun i => |∑ j, A i j * (t j : ℝ)|))
      (|∑ j, A i j * (t j : ℝ)|)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hf_le : ∀ (t : Fin k → ℤ) (c : ℝ),
      (∀ i, |∑ j, A i j * (t j : ℝ)| ≤ c) → f t ≤ c := by
    intro t c hc
    exact Finset.max'_le _ _ _ (fun y hy => by
      rw [Finset.mem_image] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact hc i)
  obtain ⟨ts, hts_mem, hts_min⟩ :=
    Finset.exists_min_image hWfin.toFinset f (hWfin.toFinset_nonempty.mpr hWne)
  have hts_W : ts ∈ W := (hWfin.mem_toFinset).mp hts_mem
  have hbound : f ts ≤ r := by
    by_contra hc
    push_neg at hc
    have hδpos : 0 < f ts - r := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (r / (f ts - r))
    have hsmall : r * (1 + (1:ℝ)/(M+1)) < f ts := by
      push_cast
      have hps : (0:ℝ) < (M:ℝ)+1 := by positivity
      have hMr : r / (f ts - r) < (M:ℝ)+1 := by linarith [hM]
      rw [div_lt_iff₀ hδpos] at hMr
      have hlt : r / ((M:ℝ)+1) < f ts - r := by
        rw [div_lt_iff₀ hps]
        nlinarith [hMr]
      have heq : r * (1 + (1:ℝ)/((M:ℝ)+1)) = r + r/((M:ℝ)+1) := by ring
      rw [heq]; linarith
    obtain ⟨tm, htmne, htmle⟩ := hstep M
    have htmW : tm ∈ W :=
      (hWmem tm).mpr ⟨htmne, fun i => le_trans (htmle i) (hle2 M)⟩
    have h1 : f ts ≤ f tm := hts_min tm (hWfin.mem_toFinset.mpr htmW)
    have h2 : f tm ≤ r * (1 + (1:ℝ)/(M+1)) := hf_le tm _ htmle
    linarith
  exact ⟨ts, hts_W.1, fun i => le_trans (hf_lower ts i) hbound⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_intTuple_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-- A `finprod` of a family of reals with all values in `[0, 1]` is at most `1`.
(If the support is infinite, the `finprod` is the junk value `1` by definition.) -/
private lemma bwLocal161_finprod_le_one_of_forall_le_one {α : Type*} {f : α → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a, f a ≤ 1 := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [← finprod_mem_mulSupport f, ← finprod_set_coe_eq_finprod_mem]
    have : Fintype {a // a ∈ Function.mulSupport f} := hf.fintype
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_le_one (fun a _ => h0 a) fun a _ => h1 a
  · rw [finprod_of_not_hasFiniteMulSupport hf]

/-- The logarithmic height (in a number field `K`) of a tuple of rational integers bounded in
absolute value by `M` is at most `[K : ℚ] · log M`. -/
theorem logHeight_intTuple_le {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
    (n : ι → ℤ) {M : ℝ} (hM : 1 ≤ M) (hn : ∀ i, |(n i : ℝ)| ≤ M) :
    Height.logHeight (fun i => ((n i : ℤ) : K)) ≤ (Module.finrank ℚ K : ℝ) * Real.log M := by
  set x : ι → K := fun i => ((n i : ℤ) : K)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hMnn : 0 ≤ M := le_of_lt hMpos
  rcases eq_or_ne x 0 with hx0 | hx0
  · rw [hx0, Height.logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hM)
  · obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx0
    haveI : Nonempty ι := ⟨i₀⟩
    have hnn : ∀ (v : NumberField.FinitePlace K), 0 ≤ (⨆ i, v (x i)) :=
      fun v => Real.iSup_nonneg fun i => v.1.nonneg _
    have hnn2 : ∀ (w : NumberField.InfinitePlace K), 0 ≤ (⨆ i, w (x i)) :=
      fun w => Real.iSup_nonneg fun i => w.1.nonneg _
    -- At a finite place, an integer is `≤ 1` in absolute value.
    have hfin : ∀ v : NumberField.FinitePlace K, (⨆ i, v (x i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      have hna : IsNonarchimedean (fun y : K => v y) :=
        fun a b => NumberField.FinitePlace.add_le v a b
      exact hna.apply_intCast_le_one
    -- At an infinite place, the value of `x i` is `|n i| ≤ M`.
    have hinf : ∀ w : NumberField.InfinitePlace K, (⨆ i, w (x i)) ≤ M := by
      intro w
      refine ciSup_le fun i => ?_
      have h1 : w (x i) = ‖((n i : ℤ) : ℂ)‖ := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w]
        congr 1
        exact map_intCast w.embedding (n i)
      rw [h1, Complex.norm_intCast]
      exact hn i
    have hB : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (x i)) ≤ 1 :=
      bwLocal161_finprod_le_one_of_forall_le_one (fun v => hnn v) (fun v => hfin v)
    have hA : (∏ w : NumberField.InfinitePlace K, (⨆ i, w (x i)) ^ w.mult)
        ≤ M ^ (Module.finrank ℚ K) := by
      calc ∏ w : NumberField.InfinitePlace K, (⨆ i, w (x i)) ^ w.mult
          ≤ ∏ w : NumberField.InfinitePlace K, M ^ w.mult :=
            Finset.prod_le_prod (fun w _ => pow_nonneg (hnn2 w) _)
              (fun w _ => pow_le_pow_left₀ (hnn2 w) (hinf w) _)
        _ = M ^ ∑ w : NumberField.InfinitePlace K, w.mult :=
            Finset.prod_pow_eq_pow_sum _ _ _
        _ = M ^ (Module.finrank ℚ K) := by rw [NumberField.InfinitePlace.sum_mult_eq]
    have hmul : Height.mulHeight x ≤ M ^ (Module.finrank ℚ K) := by
      rw [NumberField.mulHeight_eq hx0]
      calc (∏ w : NumberField.InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) *
              (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (x i))
          ≤ (∏ w : NumberField.InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * 1 :=
            mul_le_mul_of_nonneg_left hB (Finset.prod_nonneg fun w _ => pow_nonneg (hnn2 w) _)
        _ = _ := mul_one _
        _ ≤ M ^ (Module.finrank ℚ K) := hA
    rw [Height.logHeight_eq_log_mulHeight]
    calc Real.log (Height.mulHeight x) ≤ Real.log (M ^ (Module.finrank ℚ K)) :=
          Real.log_le_log (Height.mulHeight_pos x) hmul
      _ = (Module.finrank ℚ K : ℝ) * Real.log M := Real.log_pow M _

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegel_heights -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A `finprod` of reals in `[0,1]` is at most `1`.  (If the support is infinite the `finprod`
is the junk value `1` by definition.) -/
private lemma bwLocal162_finprod_le_one_of_forall_le_one {α : Type*} {f : α → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a, f a ≤ 1 := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [← finprod_mem_mulSupport f, ← finprod_set_coe_eq_finprod_mem]
    have : Fintype {a // a ∈ Function.mulSupport f} := hf.fintype
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_le_one (fun a _ => h0 a) fun a _ => h1 a
  · rw [finprod_of_not_hasFiniteMulSupport hf]

/-- **Height bound from a place bound.**  If `x : κ → 𝓞 F` satisfies `w (x j) ≤ r` at every
infinite place `w` (for a real number `r ≥ 1`), then the logarithmic height of the tuple is at
most `[F : ℚ] · log r`.  (The finite places contribute at most `1`, since the entries are
algebraic integers.) -/
theorem logHeight_le_of_place_le {F : Type*} [Field F] [NumberField F] {κ : Type*} [Fintype κ]
    (x : κ → NumberField.RingOfIntegers F) {r : ℝ} (hr : 1 ≤ r)
    (hx : ∀ j (w : NumberField.InfinitePlace F), w (x j : F) ≤ r) :
    Height.logHeight (fun j => (x j : F)) ≤ (Module.finrank ℚ F : ℝ) * Real.log r := by
  classical
  rcases eq_or_ne (fun j => (x j : F)) 0 with h0 | hyne
  · rw [h0, Height.logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr)
  · obtain ⟨j₀, -⟩ := Function.ne_iff.mp hyne
    haveI : Nonempty κ := ⟨j₀⟩
    have hnn : ∀ v : NumberField.FinitePlace F, 0 ≤ (⨆ j, v ((x j : F))) :=
      fun v => Real.iSup_nonneg fun j => v.1.nonneg _
    have hnn2 : ∀ w : NumberField.InfinitePlace F, 0 ≤ (⨆ j, w ((x j : F))) :=
      fun w => Real.iSup_nonneg fun j => w.1.nonneg _
    -- at finite places an algebraic integer has absolute value at most `1`
    have hfin : ∀ v : NumberField.FinitePlace F, (⨆ j, v ((x j : F))) ≤ 1 := by
      intro v
      refine ciSup_le fun j => ?_
      have h1 : v ((x j : F)) = ‖NumberField.FinitePlace.embedding v.maximalIdeal ((x j : F))‖ :=
        (NumberField.FinitePlace.norm_embedding_eq v ((x j : F))).symm
      rw [h1]
      exact NumberField.FinitePlace.norm_le_one (K := F) (v := v.maximalIdeal) (x := x j)
    have hinf : ∀ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ≤ r :=
      fun w => ciSup_le fun j => hx j w
    have hB : (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F))) ≤ 1 :=
      bwLocal162_finprod_le_one_of_forall_le_one hnn hfin
    have hA : (∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult)
        ≤ r ^ (Module.finrank ℚ F) := by
      calc ∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult
          ≤ ∏ w : NumberField.InfinitePlace F, r ^ w.mult :=
            Finset.prod_le_prod (fun w _ => pow_nonneg (hnn2 w) _)
              (fun w _ => pow_le_pow_left₀ (hnn2 w) (hinf w) _)
        _ = r ^ ∑ w : NumberField.InfinitePlace F, w.mult :=
            Finset.prod_pow_eq_pow_sum _ _ r
        _ = r ^ (Module.finrank ℚ F) := by rw [NumberField.InfinitePlace.sum_mult_eq]
    have hmul : Height.mulHeight (fun j => (x j : F)) ≤ r ^ (Module.finrank ℚ F) := by
      rw [NumberField.mulHeight_eq hyne]
      calc (∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult) *
              (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F)))
          ≤ (∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult) * 1 :=
            mul_le_mul_of_nonneg_left hB (Finset.prod_nonneg fun w _ => pow_nonneg (hnn2 w) _)
        _ = _ := mul_one _
        _ ≤ r ^ (Module.finrank ℚ F) := hA
    rw [Height.logHeight_eq_log_mulHeight]
    calc Real.log (Height.mulHeight (fun j => (x j : F))) ≤ Real.log (r ^ (Module.finrank ℚ F)) :=
          Real.log_le_log (Height.mulHeight_pos _) hmul
      _ = (Module.finrank ℚ F : ℝ) * Real.log r := Real.log_pow r _

end Work.BW

namespace Work.BW

/-- **Height bound from place-wise bounds.**  If `x : κ → 𝓞 F` satisfies `w (x j) ≤ f w` at every
infinite place `w`, where `f ≥ 1`, then the logarithmic height of the tuple is at most
`∑_w mult w · log (f w)`.  (At the finite places the entries are algebraic integers, so the
contribution is at most `1`.) -/
theorem logHeight_le_of_place_bound {F : Type*} [Field F] [NumberField F] {κ : Type*} [Fintype κ]
    (x : κ → NumberField.RingOfIntegers F) (f : NumberField.InfinitePlace F → ℝ)
    (hf : ∀ w, 1 ≤ f w) (hx : ∀ j (w : NumberField.InfinitePlace F), w (x j : F) ≤ f w) :
    Height.logHeight (fun j => (x j : F)) ≤
      ∑ w : NumberField.InfinitePlace F, (w.mult : ℝ) * Real.log (f w) := by
  classical
  rcases eq_or_ne (fun j => (x j : F)) 0 with h0 | hyne
  · rw [h0, Height.logHeight_zero]
    refine Finset.sum_nonneg fun w _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hf w))
  · obtain ⟨j₀, -⟩ := Function.ne_iff.mp hyne
    haveI : Nonempty κ := ⟨j₀⟩
    have hnn : ∀ v : NumberField.FinitePlace F, 0 ≤ (⨆ j, v ((x j : F))) :=
      fun v => Real.iSup_nonneg fun j => v.1.nonneg _
    have hnn2 : ∀ w : NumberField.InfinitePlace F, 0 ≤ (⨆ j, w ((x j : F))) :=
      fun w => Real.iSup_nonneg fun j => w.1.nonneg _
    have hfin : ∀ v : NumberField.FinitePlace F, (⨆ j, v ((x j : F))) ≤ 1 := by
      intro v
      refine ciSup_le fun j => ?_
      have h1 : v ((x j : F)) = ‖NumberField.FinitePlace.embedding v.maximalIdeal ((x j : F))‖ :=
        (NumberField.FinitePlace.norm_embedding_eq v ((x j : F))).symm
      rw [h1]
      exact NumberField.FinitePlace.norm_le_one (K := F) (v := v.maximalIdeal) (x := x j)
    have hB : (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F))) ≤ 1 :=
      bwLocal162_finprod_le_one_of_forall_le_one hnn hfin
    have hunit : ∀ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ≤ f w :=
      fun w => ciSup_le fun j => hx j w
    have hprod : (∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace F, (f w) ^ w.mult :=
      Finset.prod_le_prod (fun w _ => pow_nonneg (hnn2 w) _)
        (fun w _ => pow_le_pow_left₀ (hnn2 w) (hunit w) _)
    have hfp : (∏ w : NumberField.InfinitePlace F, (f w) ^ w.mult)
        = ∏ w : NumberField.InfinitePlace F, Real.exp ((w.mult : ℝ) * Real.log (f w)) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith [hf w])]
    have hmul : Height.mulHeight (fun j => (x j : F)) ≤
        ∏ w : NumberField.InfinitePlace F, Real.exp ((w.mult : ℝ) * Real.log (f w)) := by
      rw [NumberField.mulHeight_eq hyne]
      calc (∏ w : NumberField.InfinitePlace F, (⨆ j, w ((x j : F))) ^ w.mult) *
              (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F)))
          ≤ (∏ w : NumberField.InfinitePlace F, (f w) ^ w.mult) * 1 :=
            mul_le_mul hprod hB (finprod_nonneg fun v => hnn v)
              (Finset.prod_nonneg fun w _ => pow_nonneg (by linarith [hf w]) _)
        _ = ∏ w : NumberField.InfinitePlace F, Real.exp ((w.mult : ℝ) * Real.log (f w)) := by
            rw [mul_one, hfp]
    have hexp : ∏ w : NumberField.InfinitePlace F, Real.exp ((w.mult : ℝ) * Real.log (f w))
        = Real.exp (∑ w : NumberField.InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
      rw [← Real.exp_sum]
    rw [Height.logHeight_eq_log_mulHeight]
    calc Real.log (Height.mulHeight (fun j => (x j : F)))
        ≤ Real.log (Real.exp (∑ w : NumberField.InfinitePlace F, (w.mult : ℝ) * Real.log (f w))) :=
          Real.log_le_log (Height.mulHeight_pos _) (hmul.trans_eq hexp)
      _ = ∑ w : NumberField.InfinitePlace F, (w.mult : ℝ) * Real.log (f w) := Real.log_exp _

end Work.BW


end

/- SOURCE: Submission.Work.BW.logHeight_le_of_mixed_coord_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Height bound from a bound on the mixed-embedding coordinates.**

If every `mixedEmbedding.stdBasis` coordinate of `mixedEmbedding F (x j : F)` (`j : κ`) is at
most `r ≥ 1` in absolute value, then
`logHeight x ≤ [F:ℚ] · log r + r₂ · log 2`, where `r₂` is the number of complex places of `F`.

Indeed, at a real place `w` the single coordinate `re` is the real embedding of `x j`, so
`w (x j) = |σ x j| ≤ r`, while at a complex place `w` the two coordinates `re, im` are the real and
imaginary parts of a complex embedding `σ x j`, so `w (x j) = |σ x j| ≤ √2 · r`.  Summing the
place-wise bounds with weights `mult w` gives
`r₁ log r + 2 r₂ log(√2 r) = (r₁ + 2 r₂) log r + r₂ log 2`. -/
theorem logHeight_le_of_mixed_coord_le {F : Type*} [Field F] [NumberField F] {κ : Type*} [Fintype κ]
    (x : κ → NumberField.RingOfIntegers F) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ j (k : NumberField.mixedEmbedding.index F),
      |(NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F (x j : F)) k| ≤ r) :
    Height.logHeight (fun j => (x j : F)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log r +
        (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * Real.log 2 := by
  classical
  -- At a real place the mixed-embedding coordinate is the real embedding itself.
  have hreal : ∀ j (w : {w : NumberField.InfinitePlace F // w.IsReal}), w.1 (x j : F) ≤ r := by
    intro j w
    have hk := h j (Sum.inl w)
    rw [NumberField.mixedEmbedding.stdBasis_apply_isReal] at hk
    rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] at hk
    rw [← Real.norm_eq_abs, NumberField.InfinitePlace.norm_embedding_of_isReal] at hk
    exact hk
  -- At a complex place the two coordinates are the real and imaginary parts of a complex
  -- embedding, whence the bound `√2 · r`.
  have hcomp : ∀ j (w : {w : NumberField.InfinitePlace F // w.IsComplex}),
      w.1 (x j : F) ≤ Real.sqrt 2 * r := by
    intro j w
    have hk0 := h j (Sum.inr (w, 0))
    have hk1 := h j (Sum.inr (w, 1))
    rw [NumberField.mixedEmbedding.stdBasis_apply_isComplex_fst] at hk0
    rw [NumberField.mixedEmbedding.stdBasis_apply_isComplex_snd] at hk1
    rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex] at hk0 hk1
    have hsq : ‖w.1.embedding (x j : F)‖ ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (w.1.embedding (x j : F)).re ^ 2 ≤ r ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hk0 2
        rwa [sq_abs] at this
      have h2 : (w.1.embedding (x j : F)).im ^ 2 ≤ r ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hk1 2
        rwa [sq_abs] at this
      have h3 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith [h1, h2, h3, hr]
    have h4 := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (by linarith))] at h4
    rw [← NumberField.InfinitePlace.norm_embedding_eq w.1 (x j : F)]
    exact h4
  -- The place-wise bound to feed into `logHeight_le_of_place_bound`.
  set f : NumberField.InfinitePlace F → ℝ :=
    fun w => if w.IsReal then r else Real.sqrt 2 * r with hf_def
  have hf : ∀ w, 1 ≤ f w := by
    intro w
    rw [hf_def]
    by_cases hw : w.IsReal
    · simp only [hw, ite_true]; exact hr
    · simp only [hw, ite_false]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [hr]
  have hbound : ∀ j w, w (x j : F) ≤ f w := by
    intro j w
    rw [hf_def]
    by_cases hw : w.IsReal
    · simp only [hw, ite_true]; exact hreal j ⟨w, hw⟩
    · simp only [hw, ite_false]
      exact hcomp j ⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
  have hstep := Work.BW.logHeight_le_of_place_bound x f hf hbound
  refine hstep.trans ?_
  -- Evaluate the weighted sum of the place bounds.
  have hsum : ∑ w : NumberField.InfinitePlace F, (w.mult : ℝ) * Real.log (f w)
      = (NumberField.InfinitePlace.nrRealPlaces F : ℝ) * Real.log r
        + (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * (Real.log 2 + 2 * Real.log r) := by
    rw [NumberField.InfinitePlace.sum_eq_sum_add_sum]
    have hrterm : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
        (w.1.mult : ℝ) * Real.log (f w.1) = Real.log r := by
      intro w
      have hfr : f w.1 = r := by rw [hf_def]; simp [w.2]
      rw [hfr, NumberField.InfinitePlace.mult_isReal w, Nat.cast_one, one_mul]
    have hcterm : ∀ w : {w : NumberField.InfinitePlace F // w.IsComplex},
        (w.1.mult : ℝ) * Real.log (f w.1) = Real.log 2 + 2 * Real.log r := by
      intro w
      have hfr : f w.1 = Real.sqrt 2 * r := by
        rw [hf_def]
        simp [NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2]
      rw [hfr, NumberField.InfinitePlace.mult_isComplex w, Nat.cast_ofNat]
      have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [Real.log_mul (ne_of_gt hs2) (by linarith : r ≠ 0),
        Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [Finset.sum_congr rfl (fun w _ => hrterm w), Finset.sum_congr rfl (fun w _ => hcterm w),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
      Finset.card_univ]
  rw [hsum]
  -- `nrRealPlaces + 2 * nrComplexPlaces = [F : ℚ]`.
  have hrank : (NumberField.InfinitePlace.nrRealPlaces F : ℝ)
      + 2 * (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_add,
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank]
  have key : (NumberField.InfinitePlace.nrRealPlaces F : ℝ) * Real.log r
        + (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * (Real.log 2 + 2 * Real.log r)
      = (Module.finrank ℚ F : ℝ) * Real.log r
        + (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * Real.log 2 := by
    rw [← hrank]; ring
  rw [key]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mixedCoordAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary bound for mixed-embedding coordinates

The per-place bound used when converting a bound on the `mixedEmbedding.stdBasis` coordinates of
an integral tuple into a bound on the (logarithmic) height: at a real place the embedding norm is
bounded by `ρ`, at a complex place by `√2 · ρ` (because the real and imaginary parts are each
bounded by `ρ`).
-/

noncomputable section

open Classical

namespace Work.BW

open NumberField

/-- The per-place bound on the norm of a mixed embedding: `ρ` at a real place, `√2 · ρ` at a
complex place. -/
def placeBound {F : Type*} [Field F] (ρ : ℝ) (v : NumberField.InfinitePlace F) : ℝ :=
  if NumberField.InfinitePlace.IsReal v then ρ else Real.sqrt 2 * ρ

@[simp]
lemma placeBound_of_isReal {F : Type*} [Field F] {ρ : ℝ}
    {v : NumberField.InfinitePlace F} (hv : v.IsReal) : placeBound ρ v = ρ := by
  rw [placeBound, if_pos hv]

@[simp]
lemma placeBound_of_isComplex {F : Type*} [Field F] {ρ : ℝ}
    {v : NumberField.InfinitePlace F} (hv : v.IsComplex) :
    placeBound ρ v = Real.sqrt 2 * ρ := by
  rw [placeBound, if_neg (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hv)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.normAtPlace_le_of_repr_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A per-place bound from a bound on the `stdBasis` coordinates

If every `mixedEmbedding.stdBasis` coordinate of a point `z` of the mixed space is bounded in
absolute value by `ρ`, then the norm of `z` at any infinite place `v` is bounded by `ρ` if `v` is
real and by `√2 · ρ` if `v` is complex (the real and imaginary parts of a complex coordinate are
each bounded by `ρ`).
-/

noncomputable section

open NumberField

namespace Work.BW

lemma normAtPlace_le_of_repr_le {F : Type*} [Field F] [NumberField F]
    (z : NumberField.mixedEmbedding.mixedSpace F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ k : NumberField.mixedEmbedding.index F,
      |(NumberField.mixedEmbedding.stdBasis F).repr z k| ≤ ρ) :
    ∀ v : NumberField.InfinitePlace F,
      NumberField.mixedEmbedding.normAtPlace v z ≤ Work.BW.placeBound ρ v := by
  intro v
  rcases NumberField.InfinitePlace.isReal_or_isComplex v with hv | hv
  · -- real place: the coordinate of `z` is itself one of the `stdBasis` coordinates
    rw [NumberField.mixedEmbedding.normAtPlace_apply_of_isReal hv, Work.BW.placeBound_of_isReal hv]
    have h1 := h (Sum.inl ⟨v, hv⟩)
    rw [NumberField.mixedEmbedding.stdBasis_apply_isReal] at h1
    simpa using h1
  · -- complex place: both parts are `stdBasis` coordinates, and `‖a‖ ≤ √2 · ρ`
    rw [NumberField.mixedEmbedding.normAtPlace_apply_of_isComplex hv,
      Work.BW.placeBound_of_isComplex hv]
    have hre : |(z.2 ⟨v, hv⟩).re| ≤ ρ := by
      have := h (Sum.inr (⟨v, hv⟩, 0))
      rwa [NumberField.mixedEmbedding.stdBasis_apply_isComplex_fst] at this
    have him : |(z.2 ⟨v, hv⟩).im| ≤ ρ := by
      have := h (Sum.inr (⟨v, hv⟩, 1))
      rwa [NumberField.mixedEmbedding.stdBasis_apply_isComplex_snd] at this
    have h1 : (z.2 ⟨v, hv⟩).re ^ 2 ≤ ρ ^ 2 := by
      nlinarith [abs_le.mp hre]
    have h2 : (z.2 ⟨v, hv⟩).im ^ 2 ≤ ρ ^ 2 := by
      nlinarith [abs_le.mp him]
    have hsq : ‖z.2 ⟨v, hv⟩‖ ^ 2 ≤ (Real.sqrt 2 * ρ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith
    calc ‖z.2 ⟨v, hv⟩‖ = Real.sqrt (‖z.2 ⟨v, hv⟩‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt 2 * ρ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * ρ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hρ)

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_place_pow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The product of the per-place bounds, raised to the place multiplicities

At a real infinite place `v` the bound `placeBound ρ v` equals `ρ` and the multiplicity `v.mult`
is `1`; at a complex place it equals `√2 · ρ` and the multiplicity is `2`. Hence

`∏ v, placeBound ρ v ^ v.mult = ρ ^ nrRealPlaces F * (2 * ρ ^ 2) ^ nrComplexPlaces F
  = ρ ^ (finrank ℚ F) * 2 ^ nrComplexPlaces F`,

using `nrRealPlaces F + 2 * nrComplexPlaces F = finrank ℚ F`. In particular the product is bounded
by `ρ ^ (finrank ℚ F) * 2 ^ nrComplexPlaces F`.
-/

namespace Work.BW

open NumberField NumberField.InfinitePlace

lemma prod_place_pow_le {F : Type*} [Field F] [NumberField F] (ρ : ℝ) :
    (∏ v : NumberField.InfinitePlace F, (Work.BW.placeBound (F := F) ρ v) ^ v.mult)
      ≤ ρ ^ (Module.finrank ℚ F) * 2 ^ (NumberField.InfinitePlace.nrComplexPlaces F) := by
  classical
  have h1 : (∏ w : {w : InfinitePlace F // IsReal w}, placeBound ρ w.1 ^ w.1.mult)
      = ρ ^ nrRealPlaces F := by
    rw [show (∏ w : {w : InfinitePlace F // IsReal w}, placeBound ρ w.1 ^ w.1.mult)
          = ∏ _w : {w : InfinitePlace F // IsReal w}, ρ from by
        apply Finset.prod_congr rfl
        intro w _
        rw [placeBound_of_isReal w.2, w.2.mult_eq_one, pow_one]]
    rw [Finset.prod_const, Finset.card_univ]
  have h2 : (∏ w : {w : InfinitePlace F // IsComplex w}, placeBound ρ w.1 ^ w.1.mult)
      = (2 * ρ^2) ^ nrComplexPlaces F := by
    rw [show (∏ w : {w : InfinitePlace F // IsComplex w}, placeBound ρ w.1 ^ w.1.mult)
          = ∏ _w : {w : InfinitePlace F // IsComplex w}, (2 * ρ^2) from by
        apply Finset.prod_congr rfl
        intro w _
        rw [placeBound_of_isComplex w.2, w.2.mult_eq_two, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [Finset.prod_const, Finset.card_univ]
  rw [prod_eq_prod_mul_prod, h1, h2, mul_pow, ← pow_mul, ← card_add_two_mul_card_eq_rank,
    pow_add]
  exact le_of_eq (by ring)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finprod_finitePlace_iSup_le_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The "finite part" of the multiplicative height of a nonzero tuple of algebraic integers
is at most `1`: by the product formula it equals the inverse of the absolute norm of the
ideal generated by the tuple, and that norm is a positive natural number.

This is the key input to the Archimedean/finite-part splitting of the modified height in
the Baker–Wüstholz argument. -/
lemma finprod_finitePlace_iSup_le_one {F : Type*} [Field F] [NumberField F] {ι : Type*} [Finite ι]
    (x : ι → NumberField.RingOfIntegers F) (hx : x ≠ 0) :
    (∏ᶠ v : NumberField.FinitePlace F, ⨆ i, v ((x i : F))) ≤ 1 := by
  -- Product formula for the finite places: `absNorm I * ∏ᶠ v ⨆ i, v (x i) = 1`.
  have hmain := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := F) hx
  -- The ideal generated by a nonzero tuple is nonzero.
  have hne : Ideal.span (Set.range x) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    intro h
    have h1 : Ideal.span ({x i} : Set (NumberField.RingOfIntegers F)) ≤
        Ideal.span (Set.range x) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
    have h2 : Ideal.span ({x i} : Set (NumberField.RingOfIntegers F)) = ⊥ :=
      le_bot_iff.mp (h ▸ h1)
    exact hi (Ideal.span_singleton_eq_bot.mp h2)
  have hpos : (0 : ℝ) < ((Ideal.span (Set.range x)).absNorm : ℝ) := by
    have h' : (Ideal.span (Set.range x)).absNorm ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr hne
    exact_mod_cast Nat.pos_of_ne_zero h'
  have hge1 : (1 : ℝ) ≤ ((Ideal.span (Set.range x)).absNorm : ℝ) := by
    have h' : 1 ≤ (Ideal.span (Set.range x)).absNorm :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hne)
    exact_mod_cast h'
  have hP : (∏ᶠ v : NumberField.FinitePlace F, ⨆ i, v ((x i : F)))
      = 1 / ((Ideal.span (Set.range x)).absNorm : ℝ) := by
    rw [eq_div_iff (ne_of_gt hpos), mul_comm]
    exact hmain
  rw [hP, div_le_one hpos]
  exact hge1

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegelCoordFin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Coordinates for the Siegel step over a number field

This file sets up the vocabulary used by `Submission/Work/BW/siegel_numberField.lean`:

* the orthonormal coordinates of `E^N` (`E` the Euclidean mixed space of `F`), reindexed from
  `Fin N × index F` into a single `Fin (N * d)` — so that matrices, `Matrix.mulVec` and
  `Work.BW.vaaler_minkowski_int` can be applied directly;
* `siegelNormCoord N x`, the coordinate vector of the mixed embedding of `x : Fin N → 𝓞 F`;
* `siegelGramDet v`, the Gram determinant `√det (AᵀA)` of the matrix whose columns are the `v i`;
* `siegelVaalerMinkowskiFin`, the Vaaler + Minkowski theorem in this coordinate form;
* `siegelLogHeightLeOfNormCoord`, bounding the height by a coordinate bound.
-/

open scoped Classical

namespace Work.BW

open NumberField Matrix

noncomputable section

/-- `Fintype.card (index F) = [F : ℚ]` for a number field `F`. -/
lemma siegelCardIndex (F : Type*) [Field F] [NumberField F] :
    Fintype.card (NumberField.mixedEmbedding.index F) = Module.finrank ℚ F := by
  rw [← Module.finrank_eq_card_basis (NumberField.mixedEmbedding.stdBasis F),
    NumberField.mixedEmbedding.finrank]

variable {F : Type*} [Field F] [NumberField F]

/-- The reindexing `Fin N × index F ≃ Fin (N * d)` of the orthonormal coordinates of `E^N`. -/
def siegelCoordIdxEquiv (N : ℕ) :
    (Fin N × NumberField.mixedEmbedding.index F) ≃ Fin (N * Module.finrank ℚ F) :=
  (Equiv.prodCongr (Equiv.refl (Fin N)) (Fintype.equivFinOfCardEq (siegelCardIndex F))).trans
    finProdFinEquiv

/-- The `l`-th orthonormal coordinate of the mixed embedding of a tuple of algebraic integers. -/
def siegelNormCoord (N : ℕ) (x : Fin N → NumberField.RingOfIntegers F)
    (l : Fin (N * Module.finrank ℚ F)) : ℝ :=
  (NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F
        (((x ((siegelCoordIdxEquiv (F := F) N).symm l).1 : NumberField.RingOfIntegers F)) : F))
      ((siegelCoordIdxEquiv (F := F) N).symm l).2

/-- `siegelNormCoord` in the original `(j, w)` indexing. -/
lemma siegelNormCoord_apply (N : ℕ) (x : Fin N → NumberField.RingOfIntegers F) (j : Fin N)
    (w : NumberField.mixedEmbedding.index F) :
    siegelNormCoord (F := F) N x (siegelCoordIdxEquiv (F := F) N (j, w)) =
      (NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F ((x j : NumberField.RingOfIntegers F) : F)) w := by
  simp [siegelNormCoord]

/-- The Gram determinant `√det (AᵀA)` of the matrix whose columns are the `v i`. -/
def siegelGramDet {N k : ℕ} (v : Fin k → (Fin (N * Module.finrank ℚ F) → ℝ)) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of (fun i i' => ∑ l, v i l * v i' l)))

/-- The Gram matrix `Mᵀ * M` of a matrix, as an explicit matrix of inner products of columns. -/
lemma siegelGram_eq {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    Mᵀ * M = Matrix.of (fun i i' => ∑ l, M l i * M l i') := by
  ext i i'
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- The Gram matrix of a family with `ℝ`-independent columns is nonsingular. -/
lemma siegelDetGramNeZero {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (h : LinearIndependent ℝ (fun j => M.col j)) : (Mᵀ * M).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  have h2 : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose (A := Mᵀ) (x := x), Matrix.transpose_transpose]
  have hMx : M *ᵥ x = 0 := dotProduct_self_eq_zero.mp (by rw [← h2]; exact h1)
  have hsum : ∑ j, x j • M.col j = 0 := by
    rw [show (∑ j, x j • M.col j) = M *ᵥ x from by
      ext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.col_apply, mul_comm]]
    exact hMx
  exact hxne (funext fun i => Fintype.linearIndependent_iff.mp h x hsum i)

/-- **Vaaler + Minkowski in orthonormal coordinates.**  If the coordinate vectors
`v i : Fin (N*d) → ℝ` are `ℝ`-linearly independent and `siegelGramDet v ≤ r ^ k`, then there is a
nonzero integer combination whose coordinates are all bounded by `r` in absolute value. -/
theorem siegelVaalerMinkowskiFin {N k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → (Fin (N * Module.finrank ℚ F) → ℝ)) (hli : LinearIndependent ℝ v) {r : ℝ}
    (hr : 0 < r) (h : siegelGramDet v ≤ r ^ k) :
    ∃ t : Fin k → ℤ, t ≠ 0 ∧ ∀ l, |∑ i, (t i : ℝ) * v i l| ≤ r := by
  set M : Matrix (Fin (N * Module.finrank ℚ F)) (Fin k) ℝ := Matrix.of (fun l i => v i l)
  have hcol : (fun j => M.col j) = v := by
    funext j l
    rw [Matrix.col_apply]
    rfl
  have hdet : (Mᵀ * M).det ≠ 0 := siegelDetGramNeZero M (by rw [hcol]; exact hli)
  have hgram : Real.sqrt (Mᵀ * M).det ≤ r ^ k := by
    have h2 : Mᵀ * M = Matrix.of (fun i i' => ∑ l, v i l * v i' l) := by
      rw [siegelGram_eq]
      ext i i'
      simp [M]
    rw [h2]
    exact h
  obtain ⟨t, htne, ht⟩ := vaaler_minkowski_int hk M hdet hr hgram
  refine ⟨t, htne, fun l => ?_⟩
  have hsum : (∑ i, (t i : ℝ) * v i l) = ∑ i, M l i * (t i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, mul_comm]
  rw [hsum]
  exact ht l

/-- **Height bound from an orthonormal coordinate bound.**  If all orthonormal coordinates of the
mixed embedding of `x : Fin N → 𝓞 F` are bounded by `ρ ≥ 1`, then
`logHeight x ≤ d · log ρ + r₂ · log 2`. -/
theorem siegelLogHeightLeOfNormCoord (N : ℕ) (x : Fin N → NumberField.RingOfIntegers F) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (h : ∀ l, |siegelNormCoord (F := F) N x l| ≤ ρ) :
    Height.logHeight (fun j => (x j : F)) ≤ (Module.finrank ℚ F : ℝ) * Real.log ρ +
      (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * Real.log 2 := by
  refine logHeight_le_of_mixed_coord_le (F := F) x hρ fun j w => ?_
  have h' := h (siegelCoordIdxEquiv (F := F) N (j, w))
  rwa [siegelNormCoord_apply] at h'

end

end Work.BW

namespace Work.BW

open NumberField Matrix

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- **Height bound from an orthonormal coordinate bound**, with no lower bound on `ρ`.  If a
nonzero tuple `x : Fin N → 𝓞 F` has all orthonormal coordinates of its mixed embedding bounded by
`ρ > 0` in absolute value, then `logHeight x ≤ d · log ρ + r₂ · log 2`.

Compared with `siegelLogHeightLeOfNormCoord` (which assumes `1 ≤ ρ`), this uses the product formula
rather than `log⁺`: the finite places contribute at most `0` (integrality) and the archimedean
places contribute `log ρ` (real) resp. `log (√2 ρ)` (complex). -/
theorem siegelLogHeightLeOfNormCoordOfPos {N : ℕ} (x : Fin N → NumberField.RingOfIntegers F)
    (hx : x ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ l, |siegelNormCoord (F := F) N x l| ≤ ρ) :
    Height.logHeight (fun j => (x j : F)) ≤ (Module.finrank ℚ F : ℝ) * Real.log ρ +
      (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * Real.log 2 := by
  classical
  have hx' : (fun j => (x j : F)) ≠ 0 := by
    intro h0
    exact hx (funext fun j => by
      have h1 := congrFun h0 j
      simp only [Pi.zero_apply] at h1
      exact Subtype.coe_injective h1)
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd (funext fun j => absurd j.2 (by omega)) hx
    · exact h
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hbound : ∀ v : NumberField.InfinitePlace F,
      (⨆ j, v ((x j : F))) ≤ Work.BW.placeBound (F := F) ρ v := by
    intro v
    refine ciSup_le fun j => ?_
    rw [← NumberField.mixedEmbedding.normAtPlace_apply]
    refine Work.BW.normAtPlace_le_of_repr_le (NumberField.mixedEmbedding F ((x j : F)))
      hρ.le ?_ v
    intro k
    have h1 := h (siegelCoordIdxEquiv (F := F) N (j, k))
    rwa [siegelNormCoord_apply] at h1
  have harch : (∏ v : NumberField.InfinitePlace F, (⨆ j, v ((x j : F))) ^ v.mult) ≤
      ρ ^ (Module.finrank ℚ F) * 2 ^ (NumberField.InfinitePlace.nrComplexPlaces F) := by
    refine (Finset.prod_le_prod ?_ ?_).trans (Work.BW.prod_place_pow_le ρ)
    · intro v _
      exact pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v fun j => (x j : F)) _
    · intro v _
      exact pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass v fun j => (x j : F))
        (hbound v) _
  have hfin : (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F))) ≤ 1 :=
    Work.BW.finprod_finitePlace_iSup_le_one x hx
  have hprod : Height.mulHeight (fun j => (x j : F)) ≤
      ρ ^ (Module.finrank ℚ F) * 2 ^ (NumberField.InfinitePlace.nrComplexPlaces F) := by
    rw [NumberField.mulHeight_eq hx']
    calc (∏ v : NumberField.InfinitePlace F, (⨆ j, v ((x j : F))) ^ v.mult) *
          (∏ᶠ v : NumberField.FinitePlace F, ⨆ j, v ((x j : F)))
        ≤ (∏ v : NumberField.InfinitePlace F, (⨆ j, v ((x j : F))) ^ v.mult) * 1 :=
          mul_le_mul_of_nonneg_left hfin
            (Finset.prod_nonneg fun v _ =>
              pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v fun j => (x j : F)) _)
      _ = (∏ v : NumberField.InfinitePlace F, (⨆ j, v ((x j : F))) ^ v.mult) := mul_one _
      _ ≤ ρ ^ (Module.finrank ℚ F) * 2 ^ (NumberField.InfinitePlace.nrComplexPlaces F) := harch
  have hlog := Real.log_le_log (Height.mulHeight_pos _) hprod
  have heq : Real.log (ρ ^ (Module.finrank ℚ F) *
        2 ^ (NumberField.InfinitePlace.nrComplexPlaces F))
      = (Module.finrank ℚ F : ℝ) * Real.log ρ +
        (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [Height.logHeight_eq_log_mulHeight]
  exact hlog.trans heq.le

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_independent_rows -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Every finite family `a : Fin M → Fin N → F` of vectors contains a linearly independent
subfamily (indexed by `Fin M'`) with the same span: the standard fact that a finite spanning
set contains a basis of its span, in the indexed form needed below. -/
theorem exists_independent_rows {F : Type*} [Field F] {M N : ℕ} (a : Fin M → Fin N → F) :
    ∃ (M' : ℕ) (σ : Fin M' → Fin M), Function.Injective σ ∧
      LinearIndependent F (fun i : Fin M' => a (σ i)) ∧
      Submodule.span F (Set.range (fun i : Fin M' => a (σ i))) = Submodule.span F (Set.range a) := by
  classical
  -- Extract a basis `b ⊆ Set.range a` of the span of `a`, with `b` finite.
  obtain ⟨b, hb_sub, hspan, hli⟩ := exists_linearIndependent F (Set.range a)
  have hbfin : b.Finite := Set.Finite.subset (Set.finite_range a) hb_sub
  letI : Fintype b := hbfin.fintype
  -- Reindex `b` by `Fin (Fintype.card b)` and choose preimages under `a`.
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let σ : Fin (Fintype.card b) → Fin M := fun i => Classical.choose (hb_sub (e i).property)
  have hσ : ∀ i, a (σ i) = (e i).val := fun i => Classical.choose_spec (hb_sub (e i).property)
  have hfun : (fun i : Fin (Fintype.card b) => a (σ i)) = ((↑) : b → (Fin N → F)) ∘ e :=
    funext hσ
  refine ⟨Fintype.card b, σ, ?_, ?_, ?_⟩
  · -- `σ` is injective, since it factors through the injective map `e` via `a`.
    intro i j hij
    have h2 : (e i).val = (e j).val := by rw [← hσ i, ← hσ j, hij]
    exact e.injective (Subtype.ext h2)
  · -- Linear independence transports along the injective reindexing `e`.
    rw [hfun]
    exact hli.comp e e.injective
  · -- The ranges agree, so the spans do.
    rw [hfun, Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    exact hspan

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2Defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the sharp Siegel/Bombieri–Vaaler step (`siegel_short_vector2`)

This file fixes the vocabulary used by `Submission.Work.BW.siegel_short_vector2` and by the
lemmas it delegates.  Everything lives in the *mixed coordinates* of `F^N`: the mixed space
`E = mixedSpace F` is `ℝ^{r₁} × ℂ^{r₂}`, and `mixedEmbedding.stdBasis F` is the orthonormal
basis of `E` whose coordinates are (real part) / (real part, imaginary part).  Hence
`SiegCoord F N = ℝ^{d·N}` isometrically, with `d = [F : ℚ]`, and the standard inner product
is implemented below by the explicit `Finset` sums `siegInner` (avoids needing a `Fintype`
instance on `mixedEmbedding.index F`).
-/

open NumberField
open scoped Classical

namespace Work.BW

/-- The mixed coordinates of a tuple of `N` elements of `F`: an element of `ℝ^{d N}`. -/
abbrev SiegCoord (F : Type*) [Field F] (N : ℕ) :=
  Fin N → (NumberField.mixedEmbedding.index F → ℝ)

/-- The mixed coordinates of a tuple `x : Fin N → 𝓞 F`. -/
noncomputable def siegCoord {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x : Fin N → 𝓞 F) : SiegCoord F N :=
  fun j k => (NumberField.mixedEmbedding.stdBasis F).repr
    (NumberField.mixedEmbedding F ((x j : 𝓞 F) : F)) k

/-- The mixed coordinates of the tuple with entries `x j : F` (not necessarily integral). -/
noncomputable def siegCoordF {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x : Fin N → F) : SiegCoord F N :=
  fun j k => (NumberField.mixedEmbedding.stdBasis F).repr
    (NumberField.mixedEmbedding F (x j)) k

/-- The standard Euclidean inner product on `ℝ^{d N}` in mixed coordinates, written as a sum
over the *infinite places* (each contributing once: the product in the real coordinate for a
real place, and the real form `Re(z̄w)` in the pair of real coordinates for a complex place). -/
noncomputable def siegInner {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x y : SiegCoord F N) : ℝ :=
  ∑ j : Fin N, ∑ w : NumberField.InfinitePlace F,
    if hw : NumberField.InfinitePlace.IsReal w then
      x j (Sum.inl ⟨w, hw⟩) * y j (Sum.inl ⟨w, hw⟩)
    else
      x j (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 0)) *
        y j (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 0))
      + x j (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 1)) *
        y j (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 1))

/-- The Gram determinant of a family of tuples of algebraic integers, in mixed coordinates. -/
noncomputable def siegGramDet {F : Type*} [Field F] [NumberField F] {N k : ℕ}
    (v : Fin k → (Fin N → 𝓞 F)) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of (fun i i' : Fin k =>
    siegInner (siegCoord (v i)) (siegCoord (v i')))))

end Work.BW

namespace Work.BW

/-- The Gram determinant of a family of vectors *already in mixed coordinates*. -/
noncomputable def siegGramDetC {F : Type*} [Field F] [NumberField F] {N k : ℕ}
    (v : Fin k → SiegCoord F N) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of (fun i i' : Fin k =>
    siegInner (v i) (v i'))))

end Work.BW

end

/- SOURCE: Submission.Work.BW.schurPosSemidef -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix

/-!
# The Schur complement of a positive semidefinite block matrix

If the block matrix `[A₁₁ A₁₂; A₂₁ A₂₂]` is positive semidefinite and the top-left block `A₁₁`
is invertible, then the Schur complement `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` is positive semidefinite.

The proof is the standard one: a positive semidefinite matrix is Hermitian, so `A₂₁ = A₁₂ᴴ`;
the top-left block is a principal submatrix, hence positive semidefinite, and being invertible
as well it is positive definite; finally Mathlib's Schur complement criterion
`Matrix.PosDef.fromBlocks₁₁` applies.
-/

namespace Work.BW

/-- The principal submatrix of a block matrix `[A B; C D]` on the `inl` indices is the top-left
block `A`. -/
private lemma bwLocal171_fromBlocks_submatrix_inl_inl {m n : Type*} {α : Type*}
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α) :
    (Matrix.fromBlocks A B C D).submatrix (Sum.inl : m → m ⊕ n) Sum.inl = A := by
  ext i j
  simp [Matrix.submatrix_apply]

lemma schurPosSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A₁₁ : Matrix m m ℝ} {A₁₂ : Matrix m n ℝ} {A₂₁ : Matrix n m ℝ} {A₂₂ : Matrix n n ℝ}
    [Invertible A₁₁]
    (h : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).PosSemidef) :
    (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂).PosSemidef := by
  -- The block matrix is Hermitian, which yields `A₁₂ᴴ = A₂₁`.
  obtain ⟨-, hBC, -, -⟩ := Matrix.isHermitian_fromBlocks_iff.mp h.isHermitian
  -- `A₁₁` is positive semidefinite as a principal submatrix of `h`, and invertible by
  -- hypothesis, hence positive definite.
  have hA₁₁psd : A₁₁.PosSemidef := by
    have hh := h.submatrix (Sum.inl : m → m ⊕ n)
    rwa [bwLocal171_fromBlocks_submatrix_inl_inl A₁₁ A₁₂ A₂₁ A₂₂] at hh
  have hA₁₁pd : A₁₁.PosDef := (hA₁₁psd.posDef_iff_isUnit).mpr (isUnit_of_invertible A₁₁)
  -- Rewrite the off-diagonal block as `A₁₂ᴴ` and apply Mathlib's Schur complement criterion.
  have h' : (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂).PosSemidef := by
    rw [← hBC] at h
    exact h
  have key : (A₂₂ - A₁₂ᴴ * A₁₁⁻¹ * A₁₂).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ A₁₂ A₂₂ hA₁₁pd).mp h'
  rw [Matrix.invOf_eq_nonsing_inv]
  exact hBC.symm ▸ key

end Work.BW

end

/- SOURCE: Submission.Work.BW.psdDiagZero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Matrix

lemma psdDiagZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) {i : ι} (hi : A i i = 0) :
    ∀ j, A i j = 0 := by
  -- A positive semidefinite matrix `M` with `M i i = 0` has vanishing `i`-th column.
  have hcol : ∀ (M : Matrix ι ι ℝ), M.PosSemidef → M i i = 0 →
      M *ᵥ Pi.single i (1 : ℝ) = 0 := by
    intro M hM hMii
    rw [← hM.dotProduct_mulVec_zero_iff]
    simp [hMii]
  intro j
  -- Apply the column statement to the transpose, whose `i`-th column is the `i`-th row of `A`.
  have h0 := congrFun (hcol Aᵀ hA.transpose (by simpa using hi)) j
  simpa using h0

end Work.BW

end

/- SOURCE: Submission.Work.BW.gramHadamard -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Hadamard's inequality for Gram matrices

`gramHadamard`: for a real `m × n` matrix `B`, the determinant of the Gram matrix `B * Bᵀ` of
its rows is at most the product of the squared Euclidean norms of the rows.

This is Hadamard's determinant inequality applied to the positive semidefinite matrix `B * Bᵀ`,
whose diagonal entries are the squared row norms.  We prove the general statement
`gramHadamard_posSemidef` (the determinant of a positive semidefinite real matrix is at most the
product of its diagonal entries) by strong induction on the dimension, peeling off one index with
the Schur complement.
-/

namespace Work.BW

open Matrix

/-- A square matrix reindexed along `Equiv.sumCompl p` coincides with the `fromBlocks` matrix
built from its four blocks. -/
lemma gramHadamard_submatrix_sumCompl_toBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p] :
    A.submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      Matrix.fromBlocks (A.toBlock p p) (A.toBlock p (fun i => ¬p i))
        (A.toBlock (fun i => ¬p i) p) (A.toBlock (fun i => ¬p i) (fun i => ¬p i)) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.toBlock_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
          Matrix.submatrix_apply]

/-- The product of the diagonal entries splits along a single distinguished index `i₀`, the
complement being described by the corresponding `toBlock`. -/
lemma gramHadamard_prod_diag_split {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (P : ι → Prop) [DecidablePred P] (i₀ : ι) (hP : P i₀) (hPu : ∀ i, P i → i = i₀) :
    ∏ i, A i i = A i₀ i₀ *
      ∏ i : {i // ¬P i}, (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) i i := by
  classical
  rw [Fintype.prod_equiv (Equiv.sumCompl P).symm (fun i => A i i)
        (fun x => A ((Equiv.sumCompl P) x) ((Equiv.sumCompl P) x)) (fun i => by simp)]
  rw [Fintype.prod_sum_type]
  haveI : Unique {i // P i} := ⟨⟨⟨i₀, hP⟩⟩, fun a => Subtype.ext (hPu a.val a.property)⟩
  have h1 : ∏ x : {i // P i}, A ((Equiv.sumCompl P) (Sum.inl x))
        ((Equiv.sumCompl P) (Sum.inl x)) = A i₀ i₀ := by
    rw [Fintype.prod_unique, Equiv.sumCompl_apply_inl,
        show (default : {i // P i}).val = i₀ from hPu _ (default : {i // P i}).property]
  have h2 : ∏ x : {i // ¬P i}, A ((Equiv.sumCompl P) (Sum.inr x))
        ((Equiv.sumCompl P) (Sum.inr x))
      = ∏ i : {i // ¬P i}, (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) i i := by
    apply Finset.prod_congr rfl
    intro x _
    rw [Equiv.sumCompl_apply_inr, Matrix.toBlock_apply]
  rw [h1, h2]

/-- **Hadamard's inequality for positive semidefinite matrices** (strong induction on the
dimension). The determinant of a positive semidefinite real matrix is at most the product of its
diagonal entries. -/
theorem gramHadamard_posSemidef_aux (n : ℕ) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (A : Matrix ι ι ℝ), A.PosSemidef → A.det ≤ ∏ i, A i i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι _ _ hcard A hA
    rcases isEmpty_or_nonempty ι with hι | hi₀
    · haveI := hι
      simp [Matrix.det_isEmpty]
    · obtain ⟨i₀⟩ := hi₀
      classical
      by_cases ha : A i₀ i₀ = 0
      · -- the `i₀`-th row vanishes, so the determinant is `0`
        have hrow := psdDiagZero A hA ha
        rw [Matrix.det_eq_zero_of_row_eq_zero i₀ hrow]
        exact Finset.prod_nonneg (fun i _ => hA.diag_nonneg)
      · have hapos : 0 < A i₀ i₀ := lt_of_le_of_ne hA.diag_nonneg (Ne.symm ha)
        let P : ι → Prop := fun i => i = i₀
        -- the `(i₀,i₀)` principal block and its determinant
        have hA11psd : (A.toBlock P P).PosSemidef :=
          hA.submatrix (fun x : {i // P i} => x.val)
        have hA11det : (A.toBlock P P).det = A i₀ i₀ := by
          rw [Matrix.det_unique, Matrix.toBlock_apply]
          congr 2
        have hunit : IsUnit (A.toBlock P P).det := by
          rw [hA11det]; exact isUnit_iff_ne_zero.mpr ha
        haveI : Invertible (A.toBlock P P) := Matrix.invertibleOfIsUnitDet _ hunit
        -- the Schur complement
        let Schur : Matrix {i // ¬P i} {i // ¬P i} ℝ :=
          (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) - (A.toBlock (fun i => ¬P i) P)
            * ⅟(A.toBlock P P) * (A.toBlock P (fun i => ¬P i))
        have hM : (Matrix.fromBlocks (A.toBlock P P) (A.toBlock P (fun i => ¬P i))
              (A.toBlock (fun i => ¬P i) P)
              (A.toBlock (fun i => ¬P i) (fun i => ¬P i))).PosSemidef := by
          rw [← gramHadamard_submatrix_sumCompl_toBlock A P]
          exact hA.submatrix (Equiv.sumCompl P)
        have hSchurPSD : Schur.PosSemidef := schurPosSemidef hM
        have hcard' : Fintype.card {i // ¬P i} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (p := fun i => ¬P i) (x := i₀) (by simp [P])
        have ihSchur : Schur.det ≤ ∏ i, Schur i i :=
          ih (Fintype.card {i // ¬P i}) hcard' rfl Schur hSchurPSD
        -- diagonal entries of the Schur complement are bounded by those of the block
        have hle : ∀ i : {i // ¬P i},
            Schur i i ≤ (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) i i := by
          intro i
          have hX : 0 ≤ ((A.toBlock (fun i => ¬P i) P) * ⅟(A.toBlock P P)
                * (A.toBlock P (fun i => ¬P i))) i i := by
            have hinv : (⅟(A.toBlock P P)).PosSemidef := by
              rw [Matrix.invOf_eq_nonsing_inv]; exact hA11psd.inv
            have hconj :=
              Matrix.PosSemidef.mul_mul_conjTranspose_same hinv (A.toBlock (fun i => ¬P i) P)
            have hCT : (A.toBlock (fun i => ¬P i) P).conjTranspose
                = A.toBlock P (fun i => ¬P i) := by
              ext a b
              simp only [Matrix.conjTranspose_apply, Matrix.toBlock_apply]
              simpa using hA.isHermitian.apply a.val b.val
            rw [hCT] at hconj
            exact hconj.diag_nonneg
          simp only [Schur, Matrix.sub_apply]
          linarith
        have hprod : ∏ i, Schur i i
            ≤ ∏ i, (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) i i :=
          Finset.prod_le_prod (fun i _ => hSchurPSD.diag_nonneg) (fun i _ => hle i)
        have hdetA : A.det = (A.toBlock P P).det * Schur.det := by
          rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl P) A,
              gramHadamard_submatrix_sumCompl_toBlock A P, Matrix.det_fromBlocks₁₁]
        calc A.det = (A.toBlock P P).det * Schur.det := hdetA
          _ ≤ (A.toBlock P P).det
                * ∏ i, (A.toBlock (fun i => ¬P i) (fun i => ¬P i)) i i := by
              rw [hA11det]
              exact mul_le_mul_of_nonneg_left (le_trans ihSchur hprod) (le_of_lt hapos)
          _ = ∏ i, A i i := by
              rw [hA11det, gramHadamard_prod_diag_split A P i₀ rfl (fun i hi => hi)]

/-- **Hadamard's inequality for positive semidefinite matrices.** -/
theorem gramHadamard_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosSemidef) : A.det ≤ ∏ i, A i i :=
  gramHadamard_posSemidef_aux _ rfl A hA

/-- **Hadamard's inequality for the Gram matrix of the rows of a real matrix.** -/
theorem gramHadamard {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (B * B.transpose).det ≤ ∏ i, ∑ j, (B i j) ^ 2 := by
  have hpsd : (B * B.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hdiag : ∀ i, (B * B.transpose) i i = ∑ j, (B i j) ^ 2 := by
    intro i
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc (B * B.transpose).det ≤ ∏ i, (B * B.transpose) i i := gramHadamard_posSemidef _ hpsd
    _ = ∏ i, ∑ j, (B i j) ^ 2 := by
        apply Finset.prod_congr rfl
        intro i _
        exact hdiag i

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2KernelDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Objects for the sharp Bombieri–Vaaler kernel-lattice bound

This file fixes the vocabulary used by `Work.BW.sieg2_kernel_family` (the sharp
kernel-lattice covolume bound) and by the lemmas it delegates.

* `KE F` is the Euclidean mixed space `ℝ^{r₁} × ℂ^{r₂}` of `F` (as an inner product space),
  and `meK a` is the image of `a : F`;
* `mulK a` is the `ℝ`-linear "multiplication by `meK a`";
* `Phi a : (Fin N → KE F) →ₗ[ℝ] (Fin M → KE F)` is the linear map
  `y ↦ (∑_j meK (a i j) * y j)_i` (the `ℝ`-linear extension of the `F`-linear map given by the
  rows `a i`); `PhiL a` is its continuous version;
* `intLat F N` is the integral lattice `(meK '' 𝓞 F)^N ⊆ (KE F)^N`.
-/

open scoped Classical
open NumberField

namespace Work.BW

noncomputable section

/-- The Euclidean mixed space of `F` (an inner product space of dimension `[F : ℚ]`). -/
abbrev KE (F : Type*) [Field F] [NumberField F] :=
  NumberField.mixedEmbedding.euclidean.mixedSpace F

/-- The image of `a : F` in the Euclidean mixed space. -/
def meK {F : Type*} [Field F] [NumberField F] (a : F) : KE F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm (NumberField.mixedEmbedding F a)

/-- Multiplication by `meK a` as an `ℝ`-linear map of the Euclidean mixed space. -/
def mulK {F : Type*} [Field F] [NumberField F] (a : F) : KE F →ₗ[ℝ] KE F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap.comp
    ((LinearMap.mulLeft ℝ (NumberField.mixedEmbedding F a)).comp
      (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap)

@[simp]
theorem mulK_apply {F : Type*} [Field F] [NumberField F] (a : F) (y : KE F) :
    mulK a y = (NumberField.mixedEmbedding.euclidean.toMixed F).symm
      (NumberField.mixedEmbedding F a *
        (NumberField.mixedEmbedding.euclidean.toMixed F) y) := rfl

@[simp]
theorem mulK_one {F : Type*} [Field F] [NumberField F] : mulK (F := F) 1 = LinearMap.id := by
  ext y
  simp [mulK]

/-- The map `y ↦ (∑_j meK (a i j) * y j)_i`. -/
def Phi {F : Type*} [Field F] [NumberField F] {M N : ℕ} (a : Fin M → Fin N → F) :
    (Fin N → KE F) →ₗ[ℝ] (Fin M → KE F) where
  toFun y := fun i => ∑ j, mulK (a i j) (y j)
  map_add' y z := by
    ext i
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c y := by
    ext i
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem Phi_apply {F : Type*} [Field F] [NumberField F] {M N : ℕ} (a : Fin M → Fin N → F)
    (y : Fin N → KE F) (i : Fin M) :
    Phi a y i = ∑ j, mulK (a i j) (y j) := rfl

/-- The continuous version of `Phi a`. -/
def PhiL {F : Type*} [Field F] [NumberField F] {M N : ℕ} (a : Fin M → Fin N → F) :
    (Fin N → KE F) →L[ℝ] (Fin M → KE F) :=
  (Phi a).toContinuousLinearMap

@[simp]
theorem PhiL_apply {F : Type*} [Field F] [NumberField F] {M N : ℕ} (a : Fin M → Fin N → F)
    (y : Fin N → KE F) :
    PhiL a y = Phi a y := rfl

/-- The integral lattice `(meK '' 𝓞 F)^N ⊆ (KE F)^N`. -/
def intLat (F : Type*) [Field F] [NumberField F] (N : ℕ) : Submodule ℤ (Fin N → KE F) :=
  Submodule.pi Set.univ (fun _ : Fin N => NumberField.mixedEmbedding.euclidean.integerLattice F)

@[simp]
theorem mem_intLat {F : Type*} [Field F] [NumberField F] {N : ℕ} (y : Fin N → KE F) :
    y ∈ intLat F N ↔ ∀ j, y j ∈ NumberField.mixedEmbedding.euclidean.integerLattice F := by
  simp [intLat, Submodule.mem_pi]

/-- The covolume of the integral lattice of `F` in the Euclidean mixed space. -/
theorem covolume_integerLattice {F : Type*} [Field F] [NumberField F] :
    ZLattice.covolume (NumberField.mixedEmbedding.euclidean.integerLattice F) =
      (1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)| := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice]
  rw [ZLattice.covolume_comap (L := NumberField.mixedEmbedding.integerLattice F)
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (NumberField.mixedEmbedding.mixedSpace F)))
    (ν := (MeasureTheory.volume :
      MeasureTheory.Measure (NumberField.mixedEmbedding.euclidean.mixedSpace F)))
    (e := NumberField.mixedEmbedding.euclidean.toMixed F)
    (NumberField.mixedEmbedding.euclidean.volumePreserving_toMixed F)]
  simpa only [one_div] using NumberField.mixedEmbedding.covolume_integerLattice F

end

end Work.BW

/-! ## The coordinate model of `(KE F)^N`

The lists above live on `(Fin N → KE F)`, which carries no inner-product-space structure (the
product norm is the sup norm).  For the covolume arguments we use instead the isometric model
`EuclideanSpace ℝ (Fin N × index F)`, together with the matrix of `Phi a` in the orthonormal
basis and the integral lattice in these coordinates. -/

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The matrix of `Phi a` in the orthonormal basis of `(KE F)^N`. -/
noncomputable def PhiMat {M N : ℕ} (a : Fin M → Fin N → F) :
    Matrix (Fin M × NumberField.mixedEmbedding.index F)
      (Fin N × NumberField.mixedEmbedding.index F) ℝ :=
  fun p q => inner ℝ (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F p.2)
    (((Phi a) (Pi.single q.1
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F q.2))) p.1)

/-- The `ℝ`-linear map on the coordinate Euclidean spaces corresponding to `Phi a`. -/
noncomputable def PhiE {M N : ℕ} (a : Fin M → Fin N → F) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) :=
  Matrix.toEuclideanLin (PhiMat a)

/-- `PhiE a` as a continuous linear map.  Its underlying linear map is definitionally `PhiE a`,
so that the kernel `LinearMap.ker (PhiE a)` and the kernel appearing in the covolume
transference coincide. -/
noncomputable def PhiEL {M N : ℕ} (a : Fin M → Fin N → F) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →L[ℝ]
      EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) :=
  { toLinearMap := PhiE a
    cont := (PhiE a).continuous_of_finiteDimensional }

/-- The integral lattice `(meK '' 𝓞 F)^N`, in the orthonormal coordinates of `(KE F)^N`. -/
noncomputable def intLatE (F : Type*) [Field F] [NumberField F] (N : ℕ) : Submodule ℤ
    (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :=
  Submodule.span ℤ (Set.range (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
    WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
      if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F ((NumberField.integralBasis F) q.2))) p.2
      else 0)))

end

end Work.BW

/-! ## Decidability of the real/complex place predicates

The index type `mixedEmbedding.index F = {w : InfinitePlace F // IsReal w} ⊕
({w // IsComplex w} × Fin 2)` and hence the Euclidean coordinate spaces carry `Fintype` and
`MeasureSpace` instances only through decidability of `IsReal`/`IsComplex`.  These are registered
globally here so that statements about the coordinate spaces elaborate without a local
`open scoped Classical`. -/

namespace Work.BW

noncomputable instance instDecidableIsReal {F : Type*} [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) : Decidable w.IsReal := Classical.propDecidable _

noncomputable instance instDecidableIsComplex {F : Type*} [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) : Decidable w.IsComplex := Classical.propDecidable _

end Work.BW

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The kernel lattice of `a`: the integral lattice intersected with the kernel of `PhiE a`. -/
noncomputable def kerLatE {M N : ℕ} (a : Fin M → Fin N → F) :
    Submodule ℤ (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :=
  intLatE F N ⊓ ((PhiE a).ker).restrictScalars ℤ

end

end Work.BW

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The kernel lattice, viewed as a `ℤ`-submodule of the kernel of `PhiE a`. -/
noncomputable def kerLatK {M N : ℕ} (a : Fin M → Fin N → F) : Submodule ℤ
    ↥(LinearMap.ker (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) :=
  Submodule.comap (((LinearMap.ker (PhiE a)).subtype).restrictScalars ℤ) (kerLatE a)

/-- The image lattice `PhiE a '' (𝓞 F)^N`. -/
noncomputable def imgLatE {M N : ℕ} (a : Fin M → Fin N → F) :
    Submodule ℤ (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) :=
  Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N)

end

end Work.BW

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The ambient vector of a point of the kernel lattice. -/
noncomputable def kerLatEval {M N : ℕ} (a : Fin M → Fin N → F)
    (x : ↥(kerLatK (F := F) a)) : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) :=
  ((x : ↥(LinearMap.ker (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F))

end

end Work.BW

end
