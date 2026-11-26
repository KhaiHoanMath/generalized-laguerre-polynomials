import Laguerre.Annulus
import Laguerre.FourFibers
import Laguerre.RootRepContinuation

/-!
# Positive simple roots in the residual negative fibers

For a real parameter at most minus the degree, the off-axis annulus is
empty. All roots therefore lie on the positive real axis, and the regular
parameter criterion proves their simplicity. Applied after the index-swap
factorization, this gives the full nonzero-root geometry at every negative
integral singular fiber.
-/

namespace Laguerre
open Polynomial Complex

/-- The half-line at or to the left of minus the degree avoids every
constant-term and discriminant crossing parameter. -/
theorem isRegularRootParameter_of_le_neg_degree {n : ℕ} {s : ℝ}
    (hs : s ≤ -(n : ℝ)) : IsRegularRootParameter n (s : ℂ) := by
  intro j hj he
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have he' : s+(j : ℝ) = 0 := by simpa using congrArg Complex.re he
  linarith

/-- Every root is positive real for a real parameter at most minus the degree. -/
theorem root_positive_of_parameter_le_neg_degree {n : ℕ} {s : ℝ}
    (hs : s ≤ -(n : ℝ)) {z : ℂ} (hz : (H n (s : ℂ)).IsRoot z) :
    z.im = 0 ∧ 0 < z.re := by
  have hreg := isRegularRootParameter_of_le_neg_degree hs
  have hz0 := root_ne_zero_of_regular_parameter hreg hz
  by_cases hn : 2 ≤ n
  · have hex : ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) := by
      by_contra h
      push Not at h
      have hoff : ∀ t : ℝ, 0 ≤ t → z ≠ (t : ℂ) := h
      have hbound := (annulus_off_nonnegative_axis n hn s hoff hz).2
      linarith [norm_nonneg z]
    obtain ⟨t, ht, rfl⟩ := hex
    have ht0 : t ≠ 0 := by simpa using hz0
    exact ⟨by simp, by simpa using (lt_of_le_of_ne ht (Ne.symm ht0))⟩
  · have hcases : n=0 ∨ n=1 := by omega
    rcases hcases with rfl | rfl
    · simp [Polynomial.IsRoot.def] at hz
    · have he : z+(s : ℂ) = 0 := by simpa [Polynomial.IsRoot.def] using hz
      have he' : z = -(s : ℂ) := eq_neg_of_add_eq_zero_left he
      rw [he']
      constructor
      · simp
      · simp only [neg_re, ofReal_re]
        norm_num at hs
        linarith

/-- The positive residual polynomial at a negative integral fiber has
simple roots, including the constant-polynomial edge case. -/
theorem negative_fiber_residual_separable (n m : ℕ) (hm : m ≤ n) :
    (H m (-(n : ℂ))).Separable := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h := separable_H_of_regular_parameter
    (isRegularRootParameter_of_le_neg_degree (n := m) (s := -(n : ℝ)) (by linarith))
  simpa using h

/-- Every root of the residual `H_m,-n` is strictly positive and real. -/
theorem negative_fiber_residual_root_positive {n m : ℕ} (hm : m ≤ n)
    {z : ℂ} (hz : (H m (-(n : ℂ))).IsRoot z) : z.im=0 ∧ 0<z.re := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  apply root_positive_of_parameter_le_neg_degree (n := m) (s := -(n : ℝ)) (by linarith)
  simpa using hz

/-- The residual has exactly `m` distinct positive real roots. -/
theorem negative_fiber_residual_roots (n m : ℕ) (hm : m ≤ n) :
    (H m (-(n : ℂ))).roots.Nodup ∧
    (H m (-(n : ℂ))).roots.card = m ∧
    ∀ z ∈ (H m (-(n : ℂ))).roots, z.im=0 ∧ 0<z.re := by
  refine ⟨Polynomial.nodup_roots (negative_fiber_residual_separable n m hm), ?_, ?_⟩
  · simpa using (IsAlgClosed.splits (H m (-(n : ℂ)))).natDegree_eq_card_roots.symm
  · intro z hz
    exact negative_fiber_residual_root_positive hm
      ((Polynomial.mem_roots (monic_H m (-(n : ℂ))).ne_zero).mp hz)

/-- At `s=-m`, the zero cluster has exact size `n-m`, and all residual
roots are simple and strictly positive. -/
theorem negative_fiber_geometry (n m : ℕ) (hm : m ≤ n) :
    H n (-(m : ℂ)) = X^(n-m)*H m (-(n : ℂ)) ∧
    (H n (-(m : ℂ))).rootMultiplicity 0 = n-m ∧
    (H m (-(n : ℂ))).Separable ∧
    ∀ z : ℂ, (H m (-(n : ℂ))).IsRoot z → z.im=0 ∧ 0<z.re := by
  exact ⟨H_negative_fiber n m hm, rootMultiplicity_zero_H_neg n m hm,
    negative_fiber_residual_separable n m hm,
    fun _ hz => negative_fiber_residual_root_positive hm hz⟩

end Laguerre
