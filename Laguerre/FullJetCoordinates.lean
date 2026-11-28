import Laguerre.FullJetTracePairing

/-!
# Polynomial coordinates for the full finite jet map

Actual Taylor coefficient representatives give a full coefficient array.
Its admissible monomial columns have a unit triangular leading block.
The complete coefficient reconstruction includes both parities; the
odd matrix used by the imaginary-height argument is a row restriction.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial Finset Matrix
open scoped Classical PowerSeries

variable {K : Type*} [Field K] {b D : ℕ}

/-- Reconstruct a polynomial from its coefficients of one specified
parity. The other coefficients vanish by hypothesis. -/
theorem polynomial_eq_sum_parity_coeff (Q : K[X]) {ε : ℕ} (hε : ε<2)
    (hdeg : Q.natDegree<2*b)
    (hparity : ∀a,a%2≠ε→Q.coeff a=0) :
    Q=∑j : Fin b,Polynomial.C (Q.coeff (2*j.val+ε))*Polynomial.X^(2*j.val+ε) := by
  ext a
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  by_cases ha : a<2*b
  · by_cases hp : a%2=ε
    · have hindex : 2*(a/2)+ε=a := by omega
      have hlt : a/2<b := by omega
      rw [Finset.sum_eq_single (⟨a/2,hlt⟩ : Fin b)]
      · simp [hindex]
      · intro j hj hji
        rw [if_neg]
        intro he
        have hv : j.val=a/2 := by omega
        exact hji (Fin.ext hv)
      · simp
    · rw [hparity a hp]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    have := j.isLt
    omega

/-- The full array formed from the common polynomial representatives
of the powers of the formal roots. -/
def fullPolynomialJetMatrix
    (Q : Fin (2*b)→Fin (D+2)→K[X]) :
    Matrix (FullRow b D) {r : FullRow b D // GoodRow r} K :=
  fun r c=>if h : c.val.1.val≤r.1.val then
    (Q ⟨rowPower c.val,rowPower_lt _⟩
      ⟨r.1.val-c.val.1.val,by have := r.1.isLt; omega⟩).coeff (rowPower r)
    else 0

theorem fullPolynomialJetMatrix_good_injective
    (Q : Fin (2*b)→Fin (D+2)→K[X])
    (hzero : ∀i,Q i ⟨0,by omega⟩=Polynomial.X^i.val) :
    Function.Injective ((fullPolynomialJetMatrix Q).submatrix
      (fun i : {r : FullRow b D // GoodRow r}=>i.val) id).transpose.mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  rw [isUnit_transpose]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply mulVec_injective_of_rank_triangular _ (fun i=>i.val.1.val)
  · intro r
    change fullPolynomialJetMatrix Q r.val r=1
    unfold fullPolynomialJetMatrix
    rw [dif_pos le_rfl]
    simp only [Nat.sub_self]
    change (Q ⟨rowPower r.val,rowPower_lt _⟩ ⟨0,by omega⟩).coeff (rowPower r.val)=1
    rw [hzero,Polynomial.coeff_X_pow,if_pos rfl]
  · intro r s hrs hle
    change fullPolynomialJetMatrix Q r.val s=0
    unfold fullPolynomialJetMatrix
    split_ifs with h
    · have ht : r.val.1.val=s.val.1.val := by omega
      have hp : rowPower r.val≠rowPower s.val := by
        intro hp
        exact hrs (Subtype.ext (row_eq_of_time_power ht hp))
      have hk : r.val.1.val-s.val.1.val=0 := by omega
      have hi : (⟨r.val.1.val-s.val.1.val,by have := r.val.1.isLt; omega⟩ :
          Fin (D+2))=⟨0,by omega⟩ := Fin.ext hk
      rw [hi,hzero,Polynomial.coeff_X_pow,if_neg hp]
    · rfl

/-- The full finite matrix is exactly the parity-coordinate array of
the actual cleared root powers. -/
theorem fullPolynomialJetMatrix_coordinates
    (Q : Fin (2*b)→Fin (D+2)→K[X])
    (z : Fin (2*b)→K) (t : Fin (2*b)→K⟦X⟧)
    (hdeg : ∀i k,(Q i k).natDegree<2*b)
    (heval : ∀j k i,(Q j k).eval (z i)=PowerSeries.coeff k.val (t i^j.val))
    (hparity : ∀i k a,a%2≠(i.val+k.val)%2→(Q i k).coeff a=0)
    (c : {r : FullRow b D // GoodRow r}) (k : Fin (D+2)) (i : Fin (2*b)) :
    PowerSeries.coeff k.val (PowerSeries.X^c.val.1.val*t i^rowPower c.val)=
      ∑j : Fin b,fullPolynomialJetMatrix Q (k,j) c*z i^rowPower (k,j) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hk : c.val.1.val≤k.val
  · rw [if_pos hk]
    let a : Fin (2*b) := ⟨rowPower c.val,rowPower_lt _⟩
    let d : Fin (D+2) := ⟨k.val-c.val.1.val,by have := k.isLt; omega⟩
    have hp : (a.val+d.val)%2=k.val%2 := by
      have hh := time_add_rowPower_even c.val
      rcases hh with ⟨q,hq⟩
      dsimp [a,d]
      omega
    rw [←heval a d i,
      polynomial_eq_sum_parity_coeff (Q a d) (Nat.mod_lt _ (by decide))
        (hdeg a d) (fun m hm=>hparity a d m (by simpa only [hp] using hm))]
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j hj
    simp [fullPolynomialJetMatrix,hk,a,d,rowPower]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp [fullPolynomialJetMatrix,hk]

/-- A complete node family identifies the order-zero representative
with the corresponding monomial. -/
theorem coefficient_representative_at_zero
    (_hb : 0<b) (Q : Fin (2*b)→Fin (D+2)→K[X])
    (z : Fin (2*b)→K) (hz : Function.Injective z)
    (t : Fin (2*b)→K⟦X⟧) (ht : ∀i,PowerSeries.constantCoeff (t i)=z i)
    (hdeg : ∀i k,(Q i k).natDegree<2*b)
    (heval : ∀j k i,(Q j k).eval (z i)=PowerSeries.coeff k.val (t i^j.val))
    (j : Fin (2*b)) : Q j ⟨0,by omega⟩=Polynomial.X^j.val := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hz.injOn
  · simpa only [Finset.card_univ,Fintype.card_fin] using!
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hdeg j _)))
  · simp only [Polynomial.degree_X_pow,Finset.card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr j.isLt
  · intro i hi
    rw [heval]
    simp [ht]

end Laguerre.JetDuality
