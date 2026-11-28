import Laguerre.PrimorialTotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Many widths coprime to all small exponents

Complete periods of the coprimality predicate have cardinality given by
Euler's totient.  The primorial density estimate therefore supplies many
widths in the middle quarter of the degree interval.
-/

noncomputable section
namespace Laguerre
open Finset Nat
open scoped Classical

/-- Exact counting in an integral number of coprimality periods. -/
theorem card_coprime_Ico_mul (a k t : ℕ) :
    ((Ico k (k+a*t)).filter (a.Coprime ·)).card = a.totient*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have hU : Ico k (k+a*t) ∪ Ico (k+a*t) (k+a*t+a) = Ico k (k+a*t+a) :=
      Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    rw [← hU, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    simp [Nat.mul_succ]

/-- Every interval contains all of its complete coprimality periods. -/
theorem totient_mul_div_le_card_coprime_Ico (a k len : ℕ) :
    a.totient*(len/a) ≤ ((Ico k (k+len)).filter (a.Coprime ·)).card := by
  rw [← card_coprime_Ico_mul a k (len/a)]
  apply card_le_card
  apply filter_subset_filter
  apply Ico_subset_Ico le_rfl
  exact Nat.add_le_add_left (by simpa [Nat.mul_comm] using Nat.div_mul_le_self len a) k

/-- A division-free real version of the periodic lower count. -/
theorem length_mul_totient_le_coprime_count {a : ℕ} (ha : 0 < a) (k len : ℕ) :
    (len : ℝ)*a.totient ≤
      (a : ℝ)*((((Ico k (k+len)).filter (a.Coprime ·)).card : ℝ)+a.totient) := by
  have hc := totient_mul_div_le_card_coprime_Ico a k len
  have hlen : len ≤ a*(len/a+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hd := Nat.mod_add_div len a
    have hm := Nat.mod_lt len ha
    omega
  have h₁ := Nat.mul_le_mul_right a.totient hlen
  have h₂ := Nat.mul_le_mul_left a hc
  have h₁' : (len : ℝ)*a.totient ≤
      (a : ℝ)*((len/a : ℕ)+1)*a.totient := by exact_mod_cast h₁
  have h₂' : (a : ℝ)*((a.totient : ℝ)*(len/a : ℕ)) ≤
      (a : ℝ)*((((Ico k (k+len)).filter (a.Coprime ·)).card : ℝ)) := by exact_mod_cast h₂
  nlinarith

/-- Avoiding the primorial avoids every positive exponent up to its cutoff. -/
theorem coprime_small_of_coprime_primorial {E w e : ℕ}
    (hw : (primorial E).Coprime w) (he : 0 < e) (heE : e ≤ E) : w.Coprime e := by
  apply Nat.coprime_of_dvd
  intro p hp hpw hpe
  have hpm : p ∣ primorial E :=
    hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd he hpe).trans heE)
  exact (hp.coprime_iff_not_dvd.mp (hw.of_dvd_left hpm)) hpw

/-- A finite quantitative width supply.  Its only size condition is
`32 sqrt(E) primorial(E) ≤ n`, which follows uniformly from
`E ≤ log(n)/100` once `n` is large. -/
theorem exists_many_coprime_widths_of_primorial_bound {n E : ℕ}
    (hn : 8 ≤ n) (hE : 1 ≤ E)
    (hsmall : 32*Real.sqrt E*(primorial E : ℝ) ≤ n) :
    ∃ W : Finset ℕ,
      (∀ w ∈ W, 2 ≤ w ∧ w ≤ n/2) ∧
      (∀ w ∈ W, ∀ e : ℕ, 0 < e → e ≤ E → w.Coprime e) ∧
      (n : ℝ) ≤ 32*Real.sqrt E*(W.card : ℝ) := by
  let W := (Ico (n/4) (n/4+n/4)).filter ((primorial E).Coprime ·)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hw, _⟩ := mem_filter.mp hw
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hw
    omega
  · intro w hw e he heE
    exact coprime_small_of_coprime_primorial (mem_filter.mp hw).2 he heE
  · have ht : (0 : ℝ) < (primorial E).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (primorial_pos E))
    have hs := primorial_le_two_sqrt_mul_totient hE
    have hc := length_mul_totient_le_coprime_count (primorial_pos E) (n/4) (n/4)
    change (n/4 : ℕ)*((primorial E).totient : ℝ) ≤
      (primorial E : ℝ)*((W.card : ℝ)+(primorial E).totient) at hc
    have hcount0 : 0 ≤ (W.card : ℝ)+(primorial E).totient := by positivity
    have hscale := mul_le_mul_of_nonneg_right hs hcount0
    have hlen : (n/4 : ℕ) ≤
        2*Real.sqrt E*((W.card : ℝ)+(primorial E).totient) := by
      apply (mul_le_mul_iff_right₀ ht).mp
      nlinarith only [hc, hscale]
    have htot : ((primorial E).totient : ℝ) ≤ primorial E := by
      exact_mod_cast Nat.totient_le (primorial E)
    have htotScaled := mul_le_mul_of_nonneg_left htot
      (show 0 ≤ 2*Real.sqrt E by positivity)
    have hnlen : (n : ℝ) ≤ 8*(n/4 : ℕ) := by
      exact_mod_cast (show n ≤ 8*(n/4) by omega)
    nlinarith only [hlen, htotScaled, hnlen, hsmall]

/-- The primorial-period error is uniformly small in the logarithmic
exponent range, with completely explicit numerical margins. -/
theorem primorial_width_error_le_of_log_bound {n E : ℕ}
    (hn : 0 < n) (hE : 1 ≤ E)
    (hElog : (E : ℝ) ≤ Real.log n/100) :
    32*Real.sqrt E*(primorial E : ℝ) ≤ n := by
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hsqrt : Real.sqrt E ≤ Real.exp (E : ℝ) :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hE')).trans (by
      linarith [Real.add_one_le_exp (E : ℝ)])
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      Real.exp_one_gt_two.le 2
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hQ : (primorial E : ℝ) ≤ Real.exp (2*(E : ℝ)) := by
    calc
      _ ≤ (4 : ℝ)^E := by exact_mod_cast primorial_le_four_pow E
      _ ≤ (Real.exp 2)^E := pow_le_pow_left₀ (by norm_num) hfour E
      _ = Real.exp (2*(E : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h32 : (32 : ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      Real.exp_one_gt_two.le 6
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  calc
    _ ≤ (Real.exp 6*Real.exp (E : ℝ))*Real.exp (2*(E : ℝ)) :=
      mul_le_mul (mul_le_mul h32 hsqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        hQ (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (6+3*(E : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = n := Real.exp_log (by exact_mod_cast hn)

/-- Uniformly many widths are coprime to every exponent up to `E` in
the range `E ≤ log(n)/100`. -/
theorem exists_many_coprime_widths_of_log_bound {n E : ℕ}
    (hn : 8 ≤ n) (hE : 1 ≤ E)
    (hElog : (E : ℝ) ≤ Real.log n/100) :
    ∃ W : Finset ℕ,
      (∀ w ∈ W, 2 ≤ w ∧ w ≤ n/2) ∧
      (∀ w ∈ W, ∀ e : ℕ, 0 < e → e ≤ E → w.Coprime e) ∧
      (n : ℝ) ≤ 32*Real.sqrt E*(W.card : ℝ) :=
  exists_many_coprime_widths_of_primorial_bound hn hE
    (primorial_width_error_le_of_log_bound (by omega) hE hElog)

end Laguerre
