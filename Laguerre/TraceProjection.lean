import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Real parts of partial eigenvalue sums

For a matrix with Hermitian part diagonal, project orthogonally onto a space
spanned by a chosen family of eigenvectors. The diagonal of the projection
gives a vector of weights in `[0,1]`; its sum is the dimension of that space.
-/

namespace Laguerre

open Complex Finset Matrix
open scoped ComplexOrder ComplexConjugate

/-- A finite-dimensional form of the trace argument in Proposition 2.2.
The strictly positive weights are exactly the nonzero rows of the eigenvector
matrix, in the direction needed for the two strict endpoint inequalities. -/
theorem projection_trace_weights {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℝ) (mu : Fin d → ℂ)
    (hinj : Function.Injective V.mulVec)
    (heigen : (diagonal (fun i => (D i : ℂ)) + (S-Sᴴ))*V = V*diagonal mu) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∑ i, w i) = d ∧
      (∀ i, (∃ j, V i j ≠ 0) → 0 < w i) ∧ (∑ j, mu j).re = ∑ i, D i * w i := by
  classical
  let G := Vᴴ*V
  have hG : IsUnit G.det := (isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self V hinj).isUnit
  have hHerm : Gᴴ = G := by simp [G]
  let L := G⁻¹ * Vᴴ
  let P := V * L
  have hleft : L*V = 1 := by simpa [L, Matrix.mul_assoc, ← show Vᴴ*V = G from rfl] using G.nonsing_inv_mul hG
  have hPV : P*V = V := by simp [P, Matrix.mul_assoc, hleft]
  have hHP : Pᴴ = P := by simp [P, L, conjTranspose_nonsing_inv, hHerm, Matrix.mul_assoc]
  have hPP : P * Pᴴ = P := by rw [hHP]; change P * (V*L) = P; rw [← Matrix.mul_assoc, hPV]
  let w (i : Fin n) := (P i i).re
  have hdiag (i : Fin n) : ∑ j, normSq (P i j) = w i := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hPP
    simpa [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, mul_conj, w] using hh
  have hnonneg (i) : 0 ≤ w i := (hdiag i) ▸ sum_nonneg fun _ _ => normSq_nonneg _
  have hub (i) : w i ≤ 1 := by
    have hsingle : normSq (P i i) ≤ w i := (single_le_sum (f := fun j => normSq (P i j))
      (fun _ _ => normSq_nonneg _) (mem_univ i)).trans_eq (hdiag i)
    rw [normSq_apply] at hsingle
    dsimp [w] at hsingle ⊢
    nlinarith [sq_nonneg (P i i).im, sq_nonneg ((P i i).re-1)]
  have htr : P.trace = (d:ℂ) := by
    rw [show P.trace = (L*V).trace from trace_mul_comm _ _, hleft]
    simp
  have hsum : ∑ i, w i = d := by
    simpa [trace, Matrix.diag, w] using congrArg Complex.re htr
  have hpos (i) (hi : ∃ j, V i j ≠ 0) : 0 < w i := by
    by_contra! he
    have hz := (hnonneg i).antisymm' he
    have hzi := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => normSq_nonneg (P i j)).mp
      ((hdiag i).trans hz)
    have hrow (k) : P i k = 0 := normSq_eq_zero.mp (hzi k (mem_univ _))
    obtain ⟨j,hj⟩ := hi
    exact hj (by rw [← hPV]; simp [Matrix.mul_apply, hrow])
  refine ⟨w, hnonneg, hub, hsum, hpos, ?_⟩
  let A := diagonal (fun i => (D i : ℂ)) + (S-Sᴴ)
  have htrace : (A*P).trace = ∑ j, mu j := by
    calc
      _ = ((A*V)*L).trace := by rw [Matrix.mul_assoc]
      _ = (V*(diagonal mu*L)).trace := by rw [show A*V = _ from heigen, Matrix.mul_assoc]
      _ = ((diagonal mu*L)*V).trace := trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one, trace_diagonal]
  have hskew : ((Sᴴ*P).trace).re = ((S*P).trace).re := by
    calc
      _ = ((P*S)ᴴ.trace).re := by rw [conjTranspose_mul, hHP]
      _ = ((S*P).trace).re := by rw [trace_conjTranspose, Complex.star_def, Complex.conj_re, trace_mul_comm]
  rw [← htrace]
  simp only [A, Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub, add_re, sub_re, hskew,
    sub_self, add_zero]
  simp [trace, Matrix.diag, diagonal_mul, w, mul_re]

end Laguerre
