import Laguerre.Traces
import Laguerre.EnergyTaylor
import Mathlib.Algebra.BigOperators.Intervals

/-! # Complex separation of Laguerre roots in the range s ≥ n -/

noncomputable section
namespace Laguerre.Energy

open Polynomial Finset

private theorem jet_growth {n : ℕ} {s α : ℂ} {t : ℝ} (ht : 0 < t)
    (hα : (H n s).IsRoot α) (hα₀ : α ≠ 0)
    (hA : ∀ k : ℕ, k+2 ≤ n → ‖α + (n:ℂ) + s - 1 - (k:ℂ)‖ ≤ ‖α‖*(4*t))
    (hB : ∀ k : ℕ, k+2 ≤ n → ‖(n:ℂ)-(k:ℂ)‖ ≤ ‖α‖*t^2) :
    ∀ k : ℕ, k ≤ n → ‖rootJet n s α k‖ * (5*t) ≤ (5*t)^k := by
  let D := rootJet n s α
  have step (k : ℕ) (hk : k+2 ≤ n) :
      ‖D (k+2)‖ ≤ 4*t*‖D (k+1)‖ + t^2*‖D k‖ := by
    apply le_of_mul_le_mul_left (a := ‖α‖) _ (norm_pos_iff.mpr hα₀)
    calc
      ‖α‖ * ‖D (k+2)‖ = ‖α * D (k+2)‖ := (norm_mul ..).symm
      _ = ‖(α + (n:ℂ) + s - 1 - (k:ℂ))*D (k+1) - ((n:ℂ)-(k:ℂ))*D k‖ :=
        congrArg norm (rootJet_recurrence n s α k)
      _ ≤ _ := (norm_sub_le ..).trans (by
        rw [norm_mul, norm_mul]
        calc
          _ ≤ (‖α‖*(4*t)) * ‖D (k+1)‖ + (‖α‖*t^2) * ‖D k‖ := by
            gcongr <;> first | exact hA k hk | exact hB k hk
          _ = _ := by ring)
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [rootJet_zero hα]
  | one => simp [rootJet_one hα₀ hα]
  | more k ih ih' =>
    intro hk
    change ‖D (k+2)‖ * (5*t) ≤ _
    calc
      _ ≤ (4*t*‖D (k+1)‖ + t^2*‖D k‖) * (5*t) := by gcongr; exact step k hk
      _ = 4*t*(‖D (k+1)‖*(5*t)) + t^2*(‖D k‖*(5*t)) := by ring
      _ ≤ 4*t*(5*t)^(k+1) + t^2*(5*t)^k := by
        gcongr <;> first | exact ih' (by omega) | exact ih (by omega)
      _ ≤ (5*t)^(k+2) := by
        rw [pow_add (5*t) k 2, pow_succ (5*t) k]
        nlinarith [mul_nonneg (sq_nonneg t) (pow_nonneg (show 0 ≤ 5*t by positivity) k)]

private theorem geometric_tail (n : ℕ) : ∑ k ∈ Icc 2 n, (1/2 : ℝ)^(k-1) < 1 := by
  have h (m : ℕ) : (∑ k ∈ range m, (1/2 : ℝ)^(k+1)) + (1/2)^m = 1 := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ (1/2:ℝ) k]; linarith
  rw [show Icc 2 n = Ico 2 (n+1) by ext; simp, sum_Ico_eq_sum_range]
  simp only [show ∀ k : ℕ, 2+k-1=k+1 by omega]
  linarith [h (n+1-2), show 0 < (1/2 : ℝ)^(n+1-2) by positivity]

private theorem jet_separation {n : ℕ} {s α β : ℂ} (hα : (H n s).IsRoot α)
    (hβ : (H n s).IsRoot β) (hα₀ : α ≠ 0) (hne : β ≠ α) {M : ℝ} (hM : 0 < M)
    (hjet : ∀ k : ℕ, k ≤ n → ‖rootJet n s α k‖ * M ≤ M^k) :
    1 / (2*M) < ‖β-α‖ := by
  by_contra! hc
  have hsmall : M * ‖β-α‖ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*M)).mp hc
    linarith
  let term (k : ℕ) := rootJet n s α k / (k.factorial:ℂ) * (β-α)^(k-1)
  have hterm (k : ℕ) (hk : k ∈ Icc 2 n) : ‖term k‖ ≤ (1/2:ℝ)^(k-1) := by
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    have h := hjet k hk₂
    have he : k-1+1=k := by omega
    have hpow : M^(k-1)*M=M^k := by rw [← pow_succ, he]
    have h' : ‖rootJet n s α k‖ ≤ M^(k-1) := by
      exact (le_of_mul_le_mul_right (h.trans_eq hpow.symm) hM)
    have hfac : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    simp only [term, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    calc
      _ ≤ M^(k-1) * ‖β-α‖^(k-1) := by
        gcongr
        exact (div_le_self (norm_nonneg _) hfac).trans h'
      _ = (M*‖β-α‖)^(k-1) := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _
  have hzero := second_root_taylor hα hβ hα₀ hne
  have he : (∑ k ∈ Icc 2 n, term k) = -1 := eq_neg_of_add_eq_zero_right hzero
  have hbound := (norm_sum_le (Icc 2 n) term).trans
    (Finset.sum_le_sum (s := Icc 2 n) hterm)
  rw [he, norm_neg, norm_one] at hbound
  exact (geometric_tail n).not_ge hbound

/-- A strengthened form of the complex bound in Lemma 3.3. It holds also for
real parameters s ≥ n and yields separation strictly greater than √(s/n)/10. -/
theorem complex_root_separation {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : n ≤ s)
    {α β : ℂ} (hα : (H n (s:ℂ)).IsRoot α) (hβ : (H n (s:ℂ)).IsRoot β)
    (hne : β ≠ α) : Real.sqrt (s/n) / 10 < ‖β-α‖ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 0 < s := by linarith
  have hnpos : 0 < (n:ℝ) := by linarith
  let t := Real.sqrt ((n:ℝ)/s)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hnpos hs')
  have ht₂ : s*t^2 = n := by
    dsimp only [t]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have ht1 : t ≤ 1 := by
    dsimp only [t]; apply (Real.sqrt_le_one).mpr
    exact (div_le_one hs').mpr hs
  have hnt : (n:ℝ) ≤ s*t := by
    nlinarith [mul_nonneg (mul_nonneg hs'.le ht.le) (sub_nonneg.mpr ht1)]
  have hR := (root_annulus n hn s hs' hα).1
  have hα₀ : α ≠ 0 := norm_pos_iff.mp (hs'.trans hR)
  have hr := centered_radius_sq_lt n hn s hs' hα
  have hrad : ‖α+(s:ℂ)‖ ≤ 3*(s*t) := by
    have h₁ : ((n:ℝ)-1)^2 ≤ s*n := by nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hs)]
    have h₂ : s*n = (s*t)^2 := by linear_combination -s*ht₂
    nlinarith [sq_nonneg (3*(s*t) - ‖α+(s:ℂ)‖), norm_nonneg (α+(s:ℂ)),
      mul_nonneg hs'.le ht.le, sq_nonneg (s*t)]
  have hA (k : ℕ) (hk : k+2 ≤ n) :
      ‖α + (n:ℂ) + (s:ℂ) - 1 - (k:ℂ)‖ ≤ ‖α‖*(4*t) := by
    have hkn : (k:ℝ)+2 ≤ n := by exact_mod_cast hk
    calc
      _ = ‖(α+(s:ℂ)) + (((n:ℝ)-1-k:ℝ):ℂ)‖ := by push_cast; ring_nf
      _ ≤ ‖α+(s:ℂ)‖ + ‖((((n:ℝ)-1-k):ℝ):ℂ)‖ := norm_add_le .. 
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
                  nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) ht.le]
  have hB (k : ℕ) (hk : k+2 ≤ n) : ‖(n:ℂ)-(k:ℂ)‖ ≤ ‖α‖*t^2 := by
    have hkn : (k:ℝ)+2 ≤ n := by exact_mod_cast hk
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) (sq_nonneg t)]
  have h := jet_separation hα hβ hα₀ hne (M:=5*t) (by positivity) (jet_growth ht hα hα₀ hA hB)
  have hinv : Real.sqrt (s/n) = t⁻¹ := by
    dsimp [t]
    rw [← Real.sqrt_inv, inv_div]
  rw [hinv]
  convert h using 1
  ring

end Laguerre.Energy
