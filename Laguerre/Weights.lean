import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict bound for a weighted diagonal trace

For the diagonal entries `2j+1−n`, the extremal weight vectors of integer
mass `d` fill either the first or the last `d` positions. Positive weights
at the opposite endpoints give the strict inequalities needed for root traces.
-/

namespace Laguerre

open Finset

private theorem initial_sum {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if j.val < d then f j.val else 0) = ∑ j ∈ range d, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < d then f j else 0), ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem sum_first_odds (d : ℕ) : (∑ i ∈ range d, (2*(i : ℝ)+1)) = (d : ℝ)^2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem trace_lower {n d : ℕ} (hdn : d < n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = d)
    (hlast : 0 < w ⟨n-1, by omega⟩) :
    -((d : ℝ)*(n-d)) < ∑ i : Fin n, (2*(i.val : ℝ)+1-n)*w i := by
  let b (i : Fin n) : ℝ := if i.val < d then 1 else 0
  let c (i : Fin n) : ℝ := 2*(i.val : ℝ)+1
  have hb : ∑ i, b i = d := by simpa [b] using initial_sum hdn.le (fun _ => 1)
  have hcb : ∑ i, c i*b i = (d : ℝ)^2 := by
    simpa [b, c, mul_ite] using (initial_sum hdn.le (fun i => 2*(i : ℝ)+1)).trans
      (sum_first_odds d)
  have hterm (i : Fin n) : 0 ≤ (c i-2*d)*(w i-b i) := by
    by_cases h : i.val < d
    · have hcast : (i.val : ℝ)+1 ≤ d := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos
      · dsimp [c]; linarith
      · simpa [b, h] using hw1 i
    · have hcast : (d : ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_gt h)
      apply mul_nonneg
      · dsimp [c]; linarith
      · simpa [b, h] using hw0 i
  let z : Fin n := ⟨n-1, by omega⟩
  have hz : d ≤ z.val := by dsimp [z]; omega
  have hstrict : 0 < (c z-2*d)*(w z-b z) := by
    apply mul_pos
    · have hcast : (d : ℝ) ≤ z.val := by exact_mod_cast hz
      dsimp [c]; linarith
    · simpa [b, Nat.not_lt.mpr hz] using hlast
  have hpos := sum_pos' (s := (univ : Finset (Fin n))) (fun i _ => hterm i)
    ⟨z, mem_univ z, hstrict⟩
  have hexp (i : Fin n) : (c i-2*d)*(w i-b i) =
      c i*w i - c i*b i - (2*d)*w i + (2*d)*b i := by ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hb, hcb] at hpos
  change _ < ∑ i, (c i-n)*w i
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum]
  linarith

/-- Strict trace estimate from Proposition `geo:trace`, in the diagonal basis
of the Hermitian part of the tridiagonal matrix. -/
theorem strict_trace_weight_bound {n d : ℕ} (hd : 0 < d) (hdn : d < n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = d)
    (hfirst : 0 < w ⟨0, by omega⟩) (hlast : 0 < w ⟨n-1, by omega⟩) :
    |∑ i : Fin n, (2*(i.val : ℝ)+1-n)*w i| < (d : ℝ)*(n-d) := by
  refine abs_lt.mpr ⟨trace_lower hdn w hw0 hw1 hsum hlast, ?_⟩
  have hmass : ∑ i : Fin n, w i.rev = d := (Equiv.sum_comp Fin.revPerm w).trans hsum
  have hz : (⟨n-1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.rev]; omega)
  have hreverse := trace_lower hdn (fun i => w i.rev) (fun i => hw0 _) (fun i => hw1 _)
    hmass (hz ▸ hfirst)
  have hflip (i : Fin n) : 2*((i.rev.val : ℕ) : ℝ)+1-n = -(2*(i.val : ℝ)+1-n) := by
    have hidx : (i.rev.val : ℝ) + i.val + 1 = n := by
      exact_mod_cast (show i.rev.val + i.val + 1 = n by simp [Fin.rev]; omega)
    linarith
  have hr : (∑ i : Fin n, (2*(i.val : ℝ)+1-n)*w i.rev) =
      -(∑ i : Fin n, (2*(i.val : ℝ)+1-n)*w i) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => (2*(i.val : ℝ)+1-n)*w i.rev)]
    simp only [Fin.revPerm_apply, Fin.rev_rev, hflip, neg_mul, sum_neg_distrib]
  linarith

end Laguerre
