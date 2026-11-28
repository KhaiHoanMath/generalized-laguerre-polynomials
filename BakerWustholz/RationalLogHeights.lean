/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
Elementary rational-height bookkeeping for a fixed-rank
Baker–Wüstholz specialization. This file imports no transcendence theorem. Its logarithmic lower-bound
conclusions explicitly take the literal degree-one theorem as a premise.
-/

noncomputable section
namespace LaguerreBWRational
open Finset Real
open scoped BigOperators

theorem logHeight_rat_div_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : ℝ} (haA : Real.log a ≤ A) (hbA : Real.log b ≤ A) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ 2 * A := by
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  have h := Height.logHeight₁_mul_le (a : ℚ) (b : ℚ)⁻¹
  rw [Height.logHeight₁_inv, Rat.logHeight₁_natCast, Rat.logHeight₁_natCast] at h
  simpa only [div_eq_mul_inv] using h.trans (by linarith : Real.log a + Real.log b ≤ 2*A)

theorem complex_log_rat_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Complex.log (((a : ℚ) / b : ℚ) : ℂ) =
      ((Real.log a - Real.log b : ℝ) : ℂ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := Complex.ofReal_log (div_pos haR hbR).le
  rw [Real.log_div haR.ne' hbR.ne'] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Rat.cast_div,
    Rat.cast_natCast] using h.symm

theorem norm_complex_log_rat_div_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : ℝ} (haA : Real.log a ≤ A) (hbA : Real.log b ≤ A) :
    ‖Complex.log (((a : ℚ) / b : ℚ) : ℂ)‖ ≤ A := by
  rw [complex_log_rat_div ha hb, Complex.norm_real, Real.norm_eq_abs]
  have ha0 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem modified_height_rat_div_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : ℝ} (haA : Real.log a ≤ A) (hbA : Real.log b ≤ A) (hA : 1 ≤ A) :
    max (Height.logHeight₁ ((a : ℚ) / b))
      (max ‖Complex.log (((a : ℚ) / b : ℚ) : ℂ)‖ 1) ≤ 2 * A := by
  apply max_le (logHeight_rat_div_le ha hb haA hbA)
  exact max_le ((norm_complex_log_rat_div_le ha hb haA hbA).trans (by linarith))
    (by linarith)

/-- A natural coefficient bound costs only a factor two before taking
the logarithm, including the range `1 ≤ B < 2`. -/
theorem coefficient_bound_rounding {B : ℝ} (hB : 1 ≤ B) :
    let N := max 2 ⌈B⌉₊
    2 ≤ N ∧ B ≤ (N : ℝ) ∧
      max (Real.log N) 1 ≤ 1 + Real.log B := by
  let N := max 2 ⌈B⌉₊
  have hB0 : 0 < B := by linarith
  have hN2 : 2 ≤ N := le_max_left ..
  have hNB : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 2 ⌈B⌉₊)
  have hNu : (N : ℝ) ≤ 2*B := by
    simp only [N, Nat.cast_max, Nat.cast_ofNat]
    apply max_le (by linarith)
    have hh := Nat.ceil_lt_add_one hB0.le
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_le_log hN0 hNu
  rw [Real.log_mul (by norm_num) hB0.ne'] at hlog
  have hlog2 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
  exact ⟨hN2,hNB,max_le (by linarith) (by linarith [Real.log_nonneg hB])⟩

/-- The published degree-one Baker–Wüstholz coefficient, before a
fixed-rank maximum is taken. -/
def rationalBWConstant (n : ℕ) : ℝ :=
  18 * (n+1).factorial * (n:ℝ)^(n+1) * (32:ℝ)^(n+2) * Real.log (2*n)

def rationalModifiedHeight (a : ℚ) : ℝ :=
  max (Height.logHeight₁ a) (max ‖Complex.log (a:ℂ)‖ 1)

def fixedEightConstant : ℝ :=
  (2:ℝ)^8 * (1+∑k∈Finset.range 9,|rationalBWConstant k|)

theorem fixedEightConstant_pos : 0 < fixedEightConstant := by
  unfold fixedEightConstant
  positivity

private theorem rationalBWConstant_abs_le {n : ℕ} (hn : n≤8) :
    |rationalBWConstant n| ≤ 18*((Nat.factorial 9):ℝ)*8^9*32^10*16 := by
  have hnR : (n:ℝ)≤8 := by exact_mod_cast hn
  have hfact : ((n+1).factorial:ℝ)≤(Nat.factorial 9) := by
    exact_mod_cast Nat.factorial_le (by omega : n+1≤9)
  have hpow : (n:ℝ)^(n+1)≤(8:ℝ)^9 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hnR _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h32pow : (32:ℝ)^(n+2)≤(32:ℝ)^10 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog : |Real.log (2*(n:ℝ))|≤16 := by
    by_cases hn0 : n=0
    · simp [hn0]
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ)≤2*n))]
    have h := Real.log_le_sub_one_of_pos (x:=2*(n:ℝ)) (by positivity)
    linarith
  let F : ℝ := 18*(n+1).factorial*(n:ℝ)^(n+1)*32^(n+2)
  have hF : 0≤F := by dsimp [F]; positivity
  have hFc : F≤18*((Nat.factorial 9):ℝ)*8^9*32^10 := by
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hfact (by norm_num)) hpow
        (by positivity) (by positivity)) h32pow (by positivity) (by positivity)
  change |F*Real.log (2*(n:ℝ))|≤_
  rw [abs_mul,abs_of_nonneg hF]
  exact mul_le_mul hFc hlog (abs_nonneg _) (by positivity)

/-- A convenient integer power-of-two coefficient dominates the finite
maximum, so downstream degree thresholds need not involve logarithms. -/
theorem fixedEightConstant_le_two_pow : fixedEightConstant≤(2:ℝ)^128 := by
  have hsum : (∑k∈Finset.range 9,|rationalBWConstant k|)≤
      9*(18*((Nat.factorial 9):ℝ)*8^9*32^10*16) := by
    calc
      _ ≤ ∑_k∈Finset.range 9,18*((Nat.factorial 9):ℝ)*8^9*32^10*16 :=
        Finset.sum_le_sum (fun k hk=>rationalBWConstant_abs_le (by
          have := Finset.mem_range.mp hk
          omega))
      _ = _ := by simp
  unfold fixedEightConstant
  calc
    _ ≤ (2:ℝ)^8*(1+9*(18*((Nat.factorial 9):ℝ)*8^9*32^10*16)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (2:ℝ)^128 := by norm_num [Nat.factorial]

/-- This is an elementary specialization implication. The premise is
the literal degree-one Baker–Wüstholz statement; it is not claimed or
postulated here. A separate checked endpoint must supply it. -/
theorem fixed_eight_of_baker_wustholz
    (hBW : ∀ {n : ℕ}, 0 < n → ∀ α : Fin n → ℚ, (∀i,α i≠0) →
      ∀ c : Fin n → ℤ, ∀ N : ℕ, 2≤N → (∀i,(c i).natAbs≤N) →
      (∑i,(c i:ℂ)*Complex.log (α i:ℂ))≠0 →
      -(rationalBWConstant n * max (Real.log N) 1 *
        ∏i,rationalModifiedHeight (α i)) ≤
        Real.log ‖∑i,(c i:ℂ)*Complex.log (α i:ℂ)‖)
    {n : ℕ} (hn8 : n≤8) (a b : Fin n → ℕ) (c : Fin n → ℤ)
    (A : Fin n → ℝ) (B : ℝ)
    (ha : ∀i,0<a i) (hb : ∀i,0<b i)
    (hA : ∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i)
    (hB : 1≤B) (hc : ∀i,|(c i:ℝ)|≤B)
    (hne : (∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)))≠0) :
    -(fixedEightConstant * (∏i,A i) * (1+Real.log B)) <
      Real.log |∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))| := by
  have hn : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    subst n
    simp at hne
  let α : Fin n → ℚ := fun i=>(a i:ℚ)/b i
  let N := max 2 ⌈B⌉₊
  obtain ⟨hN2,hNB,hlogN⟩ := coefficient_bound_rounding hB
  have hα (i) : α i≠0 := div_ne_zero
    (by exact_mod_cast (ha i).ne') (by exact_mod_cast (hb i).ne')
  have hNc (i) : (c i).natAbs≤N := by
    have hh : ((c i).natAbs:ℝ)≤(N:ℝ) := by
      have he : ((c i).natAbs:ℝ)=|(c i:ℝ)| := by
        simpa only [Int.cast_natCast,Int.cast_abs] using
          congrArg (fun z : ℤ=>(z:ℝ)) (Int.natCast_natAbs (c i))
      rw [he]
      exact (hc i).trans hNB
    exact_mod_cast hh
  have hΛ : (∑i,(c i:ℂ)*Complex.log (α i:ℂ))=
      ((∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)):ℝ):ℂ) := by
    simp only [α,complex_log_rat_div (ha _) (hb _)]
    push_cast
    rfl
  have hΛne : (∑i,(c i:ℂ)*Complex.log (α i:ℂ))≠0 := by
    rw [hΛ]
    exact Complex.ofReal_ne_zero.mpr hne
  have hform := hBW hn α hα c N hN2 hNc hΛne
  rw [hΛ,Complex.norm_real,Real.norm_eq_abs] at hform
  have hmod0 (i) : 0≤rationalModifiedHeight (α i) := by
    exact (by norm_num : (0:ℝ)≤1).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hmod (i) : rationalModifiedHeight (α i)≤2*A i :=
    modified_height_rat_div_le (ha i) (hb i) (hA i).1 (hA i).2.1 (hA i).2.2
  have hprod : (∏i,rationalModifiedHeight (α i))≤(2:ℝ)^8*(∏i,A i) := by
    calc
      _ ≤ ∏i,2*A i := Finset.prod_le_prod (fun i _=>hmod0 i) (fun i _=>hmod i)
      _ = (2:ℝ)^n*(∏i,A i) := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ (2:ℝ)^8*(∏i,A i) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn8)
        (Finset.prod_nonneg (fun i _=>by linarith [(hA i).2.2]))
  let S : ℝ := ∑k∈Finset.range 9,|rationalBWConstant k|
  have hS0 : 0≤S := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hC : rationalBWConstant n≤S := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _=>abs_nonneg (rationalBWConstant i))
      (Finset.mem_range.mpr (by omega)))
  have hA0 : 0 < ∏i,A i := Finset.prod_pos (fun i _=>by linarith [(hA i).2.2])
  have hlogB : 0 < 1+Real.log B := by linarith [Real.log_nonneg hB]
  have hlogN0 : 0≤max (Real.log N) 1 := (by norm_num : (0:ℝ)≤1).trans (le_max_right ..)
  have hprod0 : 0≤∏i,rationalModifiedHeight (α i) := Finset.prod_nonneg (fun i _=>hmod0 i)
  have hbound : rationalBWConstant n * max (Real.log N) 1 *
      (∏i,rationalModifiedHeight (α i)) ≤
      S*(1+Real.log B)*((2:ℝ)^8*(∏i,A i)) := by
    exact mul_le_mul
      (mul_le_mul hC hlogN hlogN0 hS0) hprod hprod0
      (mul_nonneg hS0 hlogB.le)
  have hstrict : S*(1+Real.log B)*((2:ℝ)^8*(∏i,A i)) <
      fixedEightConstant*(∏i,A i)*(1+Real.log B) := by
    unfold fixedEightConstant
    change S*(1+Real.log B)*((2:ℝ)^8*(∏i,A i)) <
      (2:ℝ)^8*(1+S)*(∏i,A i)*(1+Real.log B)
    nlinarith only [mul_pos (show (0:ℝ)<2^8 by norm_num) (mul_pos hA0 hlogB)]
  exact (neg_lt_neg (hbound.trans_lt hstrict)).trans_le hform

theorem fixed_eight_of_baker_wustholz_fintype
    (hBW : ∀ {n : ℕ}, 0 < n → ∀ α : Fin n → ℚ, (∀i,α i≠0) →
      ∀ c : Fin n → ℤ, ∀ N : ℕ, 2≤N → (∀i,(c i).natAbs≤N) →
      (∑i,(c i:ℂ)*Complex.log (α i:ℂ))≠0 →
      -(rationalBWConstant n * max (Real.log N) 1 *
        ∏i,rationalModifiedHeight (α i)) ≤
        Real.log ‖∑i,(c i:ℂ)*Complex.log (α i:ℂ)‖)
    {ι : Type} [Fintype ι] (ht : Fintype.card ι≤8)
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀i,0<a i) (hb : ∀i,0<b i)
    (hA : ∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i)
    (hB : 1≤B) (hc : ∀i,|(c i:ℝ)|≤B)
    (hne : (∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)))≠0) :
    -(fixedEightConstant * (∏i,A i) * (1+Real.log B)) <
      Real.log |∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))| := by
  let e := (Fintype.equivFin ι).symm
  have hsum : (∑i,(c (e i):ℝ)*(Real.log (a (e i))-Real.log (b (e i))))=
      ∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)) :=
    e.sum_comp (fun i=>(c i:ℝ)*(Real.log (a i)-Real.log (b i)))
  have hprod : (∏i,A (e i))=∏i,A i := e.prod_comp A
  have h := fixed_eight_of_baker_wustholz hBW ht
    (fun i=>a (e i)) (fun i=>b (e i)) (fun i=>c (e i)) (fun i=>A (e i)) B
    (fun i=>ha (e i)) (fun i=>hb (e i)) (fun i=>hA (e i)) hB (fun i=>hc (e i))
    (by rw [hsum]; exact hne)
  rwa [hsum,hprod] at h

end LaguerreBWRational
