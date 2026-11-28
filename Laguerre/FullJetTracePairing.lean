import Laguerre.HermiteJetRowGeometry
import Laguerre.FormalRootMoments

/-!
# The full coefficient pairing and its complementary dual block

The pairing takes the coefficient of order `D+1` of a sum over the
formal roots. The bad rows of the full jet array give explicit
reciprocal-derivative columns. Euler interpolation makes their
complementary block triangular, while the bounded moment recurrence
makes them orthogonal to every admissible polynomial column.
-/

noncomputable section
namespace Laguerre.JetDuality
open Finset Matrix
open scoped Classical PowerSeries

variable {K : Type*} [Field K] {b D : ℕ}

/-- Coefficient convolution with a finite ordinal index. -/
theorem coeff_mul_eq_sum_fin (F G : K⟦X⟧) (d : ℕ) :
    PowerSeries.coeff d (F*G)=
      ∑k : Fin (d+1),PowerSeries.coeff k.val F*PowerSeries.coeff (d-k.val) G := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- Coordinates of the full coefficient pairing. -/
def fullJetPairing (z : Fin (2*b)→K) (G : Fin (2*b)→K⟦X⟧)
    (r : FullRow b D) : K :=
  ∑i,z i^rowPower r*PowerSeries.coeff (D+1-r.1.val) (G i)

/-- Reconstructing a coefficient in the parity-appropriate Hermite
basis turns the full row pairing into an actual product coefficient. -/
theorem fullJetPairing_eq_coefficient
    (z : Fin (2*b)→K) (F G : Fin (2*b)→K⟦X⟧)
    (a : FullRow b D→K)
    (ha : ∀k : Fin (D+2),∀i,
      PowerSeries.coeff k.val (F i)=∑j : Fin b,a (k,j)*z i^rowPower (k,j)) :
    (∑r,a r*fullJetPairing z G r)=
      PowerSeries.coeff (D+1) (∑i,F i*G i) := by
  rw [map_sum]
  simp_rw [coeff_mul_eq_sum_fin]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type,fullJetPairing]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [ha k,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Explicit low-weight trace-dual columns. -/
def fullJetDualColumn (t u : Fin (2*b)→K⟦X⟧)
    (c : {r : FullRow b D // ¬GoodRow r}) (i : Fin (2*b)) : K⟦X⟧ :=
  PowerSeries.X^dualClearingPower c*(t i^dualRootPower c*u i)

def fullJetDualMatrix (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧) :
    Matrix (FullRow b D) {r : FullRow b D // ¬GoodRow r} K :=
  fun r c=>fullJetPairing z (fullJetDualColumn t u c) r

theorem fullJetDualMatrix_eq_zero_of_time_lt
    (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧)
    (r : FullRow b D) (c : {r : FullRow b D // ¬GoodRow r})
    (h : c.val.1.val<r.1.val) : fullJetDualMatrix z t u r c=0 := by
  unfold fullJetDualMatrix fullJetPairing fullJetDualColumn
  apply Finset.sum_eq_zero
  intro i hi
  rw [PowerSeries.coeff_X_pow_mul',if_neg (by
    have := dualClearingPower_add_time c
    have := r.1.isLt
    omega),mul_zero]

theorem fullJetDualMatrix_same_time
    (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧)
    (ht : ∀i,PowerSeries.constantCoeff (t i)=z i)
    (r : FullRow b D) (c : {r : FullRow b D // ¬GoodRow r})
    (h : r.1.val=c.val.1.val) :
    fullJetDualMatrix z t u r c=
      ∑i,z i^(rowPower r+dualRootPower c)*PowerSeries.constantCoeff (u i) := by
  unfold fullJetDualMatrix fullJetPairing fullJetDualColumn
  apply Finset.sum_congr rfl
  intro i hi
  have he : D+1-r.1.val=dualClearingPower c := by
    have := dualClearingPower_add_time c
    omega
  rw [he,PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,ht,pow_add]
  ring

/-- The complementary dual block is invertible by Euler interpolation.
Only the first `n` reciprocal-derivative moments of the special fiber
are used here. -/
theorem fullJetDualMatrix_bad_surjective
    (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧)
    (ht : ∀i,PowerSeries.constantCoeff (t i)=z i)
    (heuler : ∀m<2*b,∑i,z i^m*PowerSeries.constantCoeff (u i)=
      if m=2*b-1 then 1 else 0) :
    Function.Surjective ((fullJetDualMatrix z t u).submatrix
      (fun i : {r : FullRow b D // ¬GoodRow r}=>i.val) id).mulVec := by
  apply mulVec_surjective_of_rank_triangular _ (fun i=>dualRank i.val)
  · intro r
    change fullJetDualMatrix z t u r.val r=1
    rw [fullJetDualMatrix_same_time z t u ht _ _ rfl]
    have hp := dualRootPower_add_rowPower r
    have hb := r.val.2.isLt
    rw [show rowPower r.val+dualRootPower r=2*b-1 by omega,
      heuler (2*b-1) (by omega),if_pos rfl]
  · intro r s hrs hle
    change fullJetDualMatrix z t u r.val s=0
    rcases dualRank_le_cases hle with htime | ⟨htime,hpower⟩
    · exact fullJetDualMatrix_eq_zero_of_time_lt z t u _ _ htime
    · have hne : rowPower r.val≠rowPower s.val := by
        intro he
        exact hrs (Subtype.ext (row_eq_of_time_power htime.symm he))
      have hp := dualRootPower_add_rowPower s
      have hm : rowPower r.val+dualRootPower s<2*b-1 := by omega
      rw [fullJetDualMatrix_same_time z t u ht _ _ htime.symm,
        heuler _ (by omega),if_neg (by omega)]

/-- Actual polynomial columns are orthogonal to the explicit dual
columns. The strict support inequality follows from good versus bad
row weights, and the moment bound supplies the coefficient vanishing. -/
theorem fullJetDualMatrix_orthogonal (_hD : Even D)
    (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧)
    (A : Matrix (FullRow b D) {r : FullRow b D // GoodRow r} K)
    (hA : ∀c (k : Fin (D+2)) i,
      PowerSeries.coeff k.val (PowerSeries.X^c.val.1.val*t i^rowPower c.val)=
        ∑j : Fin b,A (k,j) c*z i^rowPower (k,j))
    (hmoment : ∀m k,m+1<2*b+k→PowerSeries.coeff k (∑i,t i^m*u i)=0) :
    A.transpose*fullJetDualMatrix (D:=D) z t u=0 := by
  ext c r
  change (∑s,A s c*fullJetPairing z (fullJetDualColumn t u r) s)=0
  rw [fullJetPairing_eq_coefficient z
    (fun i=>PowerSeries.X^c.val.1.val*t i^rowPower c.val)
    (fullJetDualColumn t u r) (fun s=>A s c) (hA c)]
  have hprod : (∑i,(PowerSeries.X^c.val.1.val*t i^rowPower c.val)*
      fullJetDualColumn t u r i)=
      PowerSeries.X^(c.val.1.val+dualClearingPower r)*
        (∑i,t i^(rowPower c.val+dualRootPower r)*u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [fullJetDualColumn,pow_add]
    ring
  rw [hprod,PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · apply hmoment
    have hg := c.property
    have hb := r.property
    have hp := dualRootPower_add_rowPower r
    have he := dualClearingPower_add_time r
    have hn := r.val.2.isLt
    dsimp [GoodRow] at hg hb
    omega
  · rfl

end Laguerre.JetDuality
