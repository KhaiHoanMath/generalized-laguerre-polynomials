import Laguerre.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformity and the final degree comparison

The uniform statements below refer to the actual action of the Galois group
on the complex roots. The final comparison is conditional on named estimates
from the manuscript. Those inputs are parameters of the theorems in this file.
-/

namespace Laguerre

open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The alternating group on the complex roots, with the natural splitting-field action. -/
noncomputable def ContainsAlternating (f : ℚ[X]) : Prop := by
  classical
  exact alternatingGroup (f.rootSet ℂ) ≤ (Gal.galActionHom f ℂ).range

/-- Arithmetic conclusion of Theorem 1.1 at a given degree threshold. -/
def UniformFrom (N : ℕ) : Prop :=
  ∀ n s : ℕ, N ≤ n → 0 < s →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))

/-- A monic proper divisor on the smaller side of a factorization. -/
def SmallFactor (n s d : ℕ) : Prop :=
  0 < d ∧ 2*d ≤ n ∧ ∃ f : ℚ[X], f.Monic ∧ f.natDegree = d ∧ f ∣ H n (s : ℚ)

theorem exists_smallFactor (n s : ℕ) (hn : 0 < n) (h : ¬ Irreducible (H n (s : ℚ))) :
    ∃ d, SmallFactor n s d := by
  have hne : H n (s : ℚ) ≠ 1 := fun he => by
    have hd := congrArg Polynomial.natDegree he
    simp at hd
    omega
  rw [(monic_H n (s : ℚ)).irreducible_iff_lt_natDegree_lt hne] at h
  push Not at h
  obtain ⟨f, hm, hd, hf⟩ := h
  simp only [Finset.mem_Ioc, natDegree_H] at hd
  exact ⟨_, hd.1, by omega, f, hm, rfl, hf⟩

private theorem eighth_root_bounds {n : ℝ} (hn : 0 < n) (hu : 10000 ≤ Real.log n) :
    Real.log n < n ^ (1/8 : ℝ) ∧ 100 ≤ n ^ (1/8 : ℝ) := by
  have he := Real.pow_div_factorial_le_exp (x := Real.log n / 8) (by linarith) 2
  rw [Real.rpow_def_of_pos hn]
  norm_num at he
  have hsq : 0 ≤ (Real.log n) * (Real.log n-10000) :=
    mul_nonneg (by linarith) (by linarith)
  have h : Real.log n < Real.exp (Real.log n / 8) := by nlinarith
  rw [show Real.log n * (1/8) = Real.log n / 8 by ring]
  exact ⟨h, by linarith⟩

/-- Explicit comparisons used at the last step of Proposition 3.21.
The height bound alone makes each alternative of the Farey dichotomy
incompatible with the lower bound for the degree. -/
theorem factor_degree_comparisons {n s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log n) (hh : Real.log s < n^(1/8 : ℝ)) :
    let A := Real.log (s+n) / Real.log n
    A < (n/4800)^(1/4 : ℝ) ∧ 4800 < n/(16*A) := by
  let t := n^(1/8 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hn _
  obtain ⟨hlog, ht100⟩ := eighth_root_bounds hn hu
  change Real.log n < t at hlog
  change 100 ≤ t at ht100
  have ht8 : t^8 = n := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hmax : Real.log (s+n) < 2*t := by
    have h₁ : s < Real.exp t := (Real.log_lt_iff_lt_exp hs).mp hh
    have h₂ : n < Real.exp t := (Real.log_lt_iff_lt_exp hn).mp hlog
    have hexp : 2 < Real.exp t := by linarith [Real.add_one_le_exp t]
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    rw [two_mul, Real.exp_add]
    nlinarith [mul_pos (show 0 < Real.exp t-2 by linarith) (Real.exp_pos t)]
  let A := Real.log (s+n) / Real.log n
  change A < _ ∧ _ < n/(16*A)
  have hn1 : 1 < n := (Real.log_pos_iff hn.le).mp (by linarith)
  have hA : 0 < A := div_pos (Real.log_pos (by linarith)) (by linarith)
  have hat : A < 2*t := by
    apply (div_lt_iff₀ (by linarith : 0 < Real.log n)).mpr
    nlinarith [mul_nonneg ht.le (show 0 ≤ Real.log n-1 by linarith)]
  have ht4 : (100 : ℝ)^4 ≤ t^4 := by gcongr
  have ht7 : (100 : ℝ)^7 ≤ t^7 := by gcongr
  have h4 : (2*t)^4 < n/4800 := by
    rw [← ht8]
    nlinarith [mul_pos (pow_pos ht 4) (show 0 < t^4-76800 by nlinarith only [ht4])]
  have hh4 : ((n/4800)^(1/4 : ℝ))^4 = n/4800 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  constructor
  · apply hat.trans
    by_contra! h
    have w := pow_le_pow_left₀ (Real.rpow_nonneg (show 0 ≤ n/4800 by positivity) _) h 4
    linarith
  · apply (lt_div_iff₀ (by positivity : 0 < 16*A)).mpr
    rw [← ht8]
    nlinarith [mul_pos ht (show 0 < t^7-153600 by nlinarith only [ht7])]


/-- The end of the proof of Proposition 3.21, with the four inputs exposed.
The small-parameter, height, tangent and Farey inputs correspond respectively
to Proposition 3.14, Corollary 2.16, Lemma 3.15 and Lemma 3.20.
The first input is used only below the cutoff `s = n^(5/2)`. -/
theorem irreducible_of_four_estimates (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hsmall : (s : ℝ) < (n : ℝ)^(5/2 : ℝ) → Irreducible (H n (s : ℚ)))
    (hheight : ¬ Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ))
    (htangent : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
      (n : ℝ) / (16*(Real.log ((s : ℝ)+n) / Real.log n)) < d)
    (hfarey : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
      d < 4800 ∨ ((n : ℝ)/4800)^(1/4 : ℝ) < Real.log ((s : ℝ)+n) / Real.log n) :
    Irreducible (H n (s : ℚ)) := by
  by_contra hr
  have hbig := le_of_not_gt (fun hlt => hr (hsmall hlt))
  obtain ⟨d, hd⟩ := exists_smallFactor n s hn hr
  obtain ⟨hA, hB⟩ := factor_degree_comparisons (by exact_mod_cast hn)
    (by exact_mod_cast hs) hu (hheight hr)
  rcases hfarey hbig d hd with hdsmall | hAlarge
  · have hdlarge := hB.trans (htangent hbig d hd)
    exact (not_lt_of_ge (by exact_mod_cast hdsmall.le)) hdlarge
  · exact (not_lt_of_ge hA.le) hAlarge

/-- The threshold combination in Theorem 1.1. Parameters name the two
separate mathematical inputs; the returned threshold is their maximum. -/
theorem uniformFrom_max (Nirr Ngal : ℕ)
    (hirr : ∀ n s : ℕ, Nirr ≤ n → 0 < s → Irreducible (H n (s : ℚ)))
    (hgal : ∀ n s : ℕ, Ngal ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ))) :
    UniformFrom (max Nirr Ngal) := by
  intro n s hn hs
  have h := hirr n s ((le_max_left ..).trans hn) hs
  exact ⟨h, hgal n s ((le_max_right ..).trans hn) hs h⟩

end Laguerre
