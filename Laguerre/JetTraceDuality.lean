import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-!
# Elementary finite coefficient duality

A full coefficient map has a triangular block of polynomial columns.
Its annihilator can be recovered from any orthogonal family whose
complementary block is invertible. This is a finite matrix statement;
it uses neither residues nor Riemann--Roch. The polynomial identity at
the end is the elementary Euler trace formula from Lagrange interpolation.
-/

noncomputable section
namespace Laguerre.JetDuality
open Matrix Finset Polynomial
open scoped Classical

/-- A unit triangular matrix is injective. A natural-number rank is
allowed to have ties, provided distinct entries on a tied diagonal
block vanish. -/
theorem mulVec_injective_of_rank_triangular {K ι : Type*} [Field K] [Fintype ι]
    (M : Matrix ι ι K) (rank : ι → ℕ)
    (hdiag : ∀ i, M i i = 1)
    (htri : ∀ i j, i ≠ j → rank i ≤ rank j → M i j = 0) :
    Function.Injective M.mulVec := by
  have hker : ∀ x : ι → K, M.mulVec x = 0 → x = 0 := by
    intro x hx
    have hzero : ∀ r : ℕ, ∀ i, rank i = r → x i = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro i hi
        have he := congrFun hx i
        change (∑ j, M i j*x j) = 0 at he
        rw [Finset.sum_eq_single i] at he
        · simpa [hdiag i] using he
        · intro j hj hji
          by_cases hlt : rank j < r
          · rw [ih (rank j) hlt j rfl, mul_zero]
          · rw [htri i j hji.symm (by omega), zero_mul]
        · simp
    funext i
    exact hzero (rank i) i rfl
  intro x y hxy
  have hsub : M.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x-y) hsub)

/-- The same triangular block is surjective over a field. -/
theorem mulVec_surjective_of_rank_triangular {K ι : Type*} [Field K] [Fintype ι]
    (M : Matrix ι ι K) (rank : ι → ℕ)
    (hdiag : ∀ i, M i i = 1)
    (htri : ∀ i j, i ≠ j → rank i ≤ rank j → M i j = 0) :
    Function.Surjective M.mulVec := by
  exact Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp
      (mulVec_injective_of_rank_triangular M rank hdiag htri))

/-- Exact finite duality with complementary coordinate blocks. The
orthogonality and the two invertible triangular blocks imply that every
annihilating functional is supplied by the indicated dual family. -/
theorem exists_dual_coordinates {K ι : Type*} [Field K] [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι {i // p i} K) (B : Matrix ι {i // ¬p i} K)
    (hA : Function.Injective (A.submatrix (fun i : {i // p i} => i.val) id).transpose.mulVec)
    (hB : Function.Surjective (B.submatrix (fun i : {i // ¬p i} => i.val) id).mulVec)
    (horth : A.transpose*B = 0)
    (ell : ι → K) (hell : A.transpose.mulVec ell = 0) :
    ∃ y : {i // ¬p i} → K, B.mulVec y = ell := by
  obtain ⟨y,hy⟩ := hB (fun i => ell i)
  let v : ι → K := ell-B.mulVec y
  have hvbad (i : ι) (hi : ¬p i) : v i = 0 := by
    have h := congrFun hy (⟨i,hi⟩ : {i // ¬p i})
    change B.mulVec y i = ell i at h
    simp [v,h]
  have hvorth : A.transpose.mulVec v = 0 := by
    dsimp [v]
    rw [Matrix.mulVec_sub, hell, Matrix.mulVec_mulVec, horth]
    simp
  have hvgood : (A.submatrix (fun i : {i // p i} => i.val) id).transpose.mulVec (fun i => v i) = 0 := by
    funext i
    have h := congrFun hvorth i
    change (∑ j, A j i*v j) = 0 at h
    change (∑ j : {j // p j}, A j i*v j) = 0
    rw [←h]
    symm
    apply Finset.sum_congr_set {j | p j}
    · intro j hj
      rfl
    · intro j hj
      rw [hvbad j hj,mul_zero]
  have hvzero : v = 0 := by
    have hgood := hA (hvgood.trans (Matrix.mulVec_zero _).symm)
    funext i
    by_cases hi : p i
    · exact congrFun hgood (⟨i,hi⟩ : {i // p i})
    · exact hvbad i hi
  exact ⟨y,(sub_eq_zero.mp hvzero).symm⟩

/-- A nonzero annihilator has a nonzero reconstructed dual vector. -/
theorem exists_nonzero_dual_coordinates {K ι : Type*} [Field K] [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι {i // p i} K) (B : Matrix ι {i // ¬p i} K)
    (hA : Function.Injective (A.submatrix (fun i : {i // p i} => i.val) id).transpose.mulVec)
    (hB : Function.Surjective (B.submatrix (fun i : {i // ¬p i} => i.val) id).mulVec)
    (horth : A.transpose*B = 0)
    (ell : ι → K) (hell : A.transpose.mulVec ell = 0) (hell₀ : ell ≠ 0) :
    ∃ y : {i // ¬p i} → K, y ≠ 0 ∧ B.mulVec y = ell := by
  obtain ⟨y,hy⟩ := exists_dual_coordinates p A B hA hB horth ell hell
  refine ⟨y,?_,hy⟩
  intro h
  subst y
  exact hell₀ (by simpa using hy.symm)

/-- The coefficient of degree `n-1` is the sum of the values divided by
the derivatives of the nodal polynomial. This version includes the zero
polynomial and does not assume a minimal polynomial or a field extension. -/
theorem sum_eval_div_nodal_derivative {K : Type*} [Field K] {n : ℕ}
    (_hn : 0<n) (z : Fin n → K) (hz : Function.Injective z)
    (Q : K[X]) (hQ : Q.natDegree<n) :
    ∑ i, Q.eval (z i) / (Lagrange.nodal univ z).derivative.eval (z i) =
      Q.coeff (n-1) := by
  have hdegree : Q.degree<(univ : Finset (Fin n)).card := by
    simpa only [Finset.card_univ,Fintype.card_fin] using!
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hQ))
  have he := congrArg (fun R : K[X] => R.coeff (n-1))
    (Lagrange.eq_interpolate hz.injOn hdegree)
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at he
  symm
  calc
    Q.coeff (n-1) = ∑ i, (Polynomial.C (Q.eval (z i))*Lagrange.basis univ z i).coeff (n-1) := by
      simpa using he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.coeff_C_mul]
      have hdeg : (Lagrange.basis univ z i).natDegree = n-1 := by
        simpa using Lagrange.natDegree_basis hz.injOn (mem_univ i)
      rw [←hdeg, Polynomial.coeff_natDegree, Lagrange.leadingCoeff_basis hz.injOn (mem_univ i)]
      rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
      simp only [Lagrange.nodal, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

end Laguerre.JetDuality
