import Laguerre.AppellResultants
import Mathlib.Tactic.ComputeDegree

/-!
# Parameter degrees for the Appell residual and its resultants

The coefficient of `X^k` in the residual has parameter degree at most
`2*m-k`.  A separate determinant argument bounds a Sylvester resultant
from bounds on the parameter degrees of its input coefficients.

The latter gives the paper's numerical bound `1736` once the proper
trace coefficient bounds `14` and `62` are supplied.  The subsequent
module `Laguerre.AppellReciprocity` proves these trace bounds and the
actual obstruction degree bound by a reciprocal scaling identity.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Matrix Finset

/-- Every residual coefficient has parameter degree at most its root
weight.  The size parameter may lie in any commutative coefficient ring. -/
theorem residual_coefficient_parameter_degree {R : Type*} [CommRing R]
    (N : R) (m k : ℕ) :
    ((residualFamily (C N) m X).coeff k).natDegree ≤ 2 * m - k := by
  classical
  unfold residualFamily
  rw [Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjk : j ≤ 2 * m - k := by omega
    refine le_trans ?_ hjk
    rw [← map_falling (Polynomial.C : R →+* R[X]) N (i + j)]
    compute_degree
  · simp

/-- Column bounds add in a polynomial determinant. -/
theorem natDegree_det_le_column_sum {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (d : ι → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i _ => h (σ i) i))

/-- The fixed-size Sylvester determinant has degree at most `m*dg+n*df`
in a coefficient parameter.  No assumption on either polynomial's
actual degree is needed, so the bound permits specialization degree drops. -/
theorem natDegree_resultant_le_parameter_bound {R : Type*} [CommRing R]
    (f g : R[X][X]) (m n df dg : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ df)
    (hg : ∀ i, (g.coeff i).natDegree ≤ dg) :
    (f.resultant g m n).natDegree ≤ m * dg + n * df := by
  let d : Fin (m + n) → ℕ := Fin.addCases (fun _ => dg) (fun _ => df)
  have h : ∀ i j, ((f.sylvester g m n) i j).natDegree ≤ d j := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, d]
      split_ifs
      · exact hg _
      · simp
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, d]
      split_ifs
      · exact hf _
      · simp
  have hd := natDegree_det_le_column_sum (f.sylvester g m n) d h
  simpa [Polynomial.resultant, d, Fin.sum_univ_add] using hd

/-- The Appell sizes `14` and `62` give the numerical bound `1736`
when the two required coefficient degree bounds hold. -/
theorem natDegree_resultant_le_1736 {R : Type*} [CommRing R] (f g : R[X][X])
    (hf : ∀ i, (f.coeff i).natDegree ≤ 14)
    (hg : ∀ i, (g.coeff i).natDegree ≤ 62) :
    (f.resultant g 14 62).natDegree ≤ 1736 :=
  natDegree_resultant_le_parameter_bound f g 14 62 14 62 hf hg

end Laguerre.Appell
