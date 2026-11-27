import Laguerre.HermiteFiniteJetFormula
import Laguerre.QuadraticHeightJets

/-!
# The concrete full odd Hermite jet matrix

Columns are the weighted polynomial monomials. Rows are an odd Laurent
order and an odd Hermite quotient-basis coordinate. Entries are defined
from the proved common integral representatives of actual Taylor
coefficients. This file verifies the finite polynomial combination,
the exact analytic evaluation identity, the matrix multiplication
identity, and inheritance of the coefficient bound.

Surjectivity of this concrete matrix is not asserted here. Its proof
requires the global finite-jet duality argument.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Complex Finset Matrix

variable {n D : ℕ}

/-- The integral representative of one monomial's cleared coefficient.
Unsupported weighted monomials contribute a zero column. -/
def fullJetColumnPolynomial (P : Fin n→Fin (D+2)→ℤ[X])
    (i : Fin n) (j : Fin (D+1)) (ℓ : Fin (D+2)) : ℤ[X] :=
  if i.val+2*j.val≤D ∧ D-(i.val+2*j.val)≤ℓ.val then
    P i ⟨ℓ.val-(D-(i.val+2*j.val)),by omega⟩ else 0

def fullJetCombination (P : Fin n→Fin (D+2)→ℤ[X])
    (W : WeightedJetPolynomial n D) (ℓ : Fin (D+2)) : ℤ[X] :=
  ∑ i,∑ j,Polynomial.C (W.coefficient i j)*fullJetColumnPolynomial P i j ℓ

/-- The coefficient-array calculation represents the actual analytic
odd jet after multiplication by the common denominator. -/
theorem fullJetCombination_eval (P : Fin n→Fin (D+2)→ℤ[X])
    (W : WeightedJetPolynomial n D) {z : ℂ} (f : HermiteDiskBranch n z) (q : ℂ)
    (hP : ∀i k,aeval z (P i k)=q*f.powerCoefficient i.val k.val)
    (ℓ : Fin (D+2)) (hℓ : Odd ℓ.val) :
    aeval z (fullJetCombination P W ℓ)=
      q*AnalyticTaylor.coefficient (W.clearedOdd f.value) ℓ.val := by
  rw [W.coefficient_clearedOdd_formula f hℓ]
  simp only [fullJetCombination,map_sum,map_mul,Polynomial.aeval_C,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hw : i.val+2*j.val≤D
  · by_cases he : D-(i.val+2*j.val)≤ℓ.val
    · have hc : i.val+2*j.val≤D ∧ D-(i.val+2*j.val)≤ℓ.val := ⟨hw,he⟩
      simp only [fullJetColumnPolynomial,if_pos hc,hP,if_pos he]
      change (W.coefficient i j:ℂ)*(q*f.powerCoefficient i.val _)=_
      ring
    · simp [fullJetColumnPolynomial,hw,he]
  · have hz := W.weight i j (lt_of_not_ge hw)
    simp [hz]

def fullOddJetIndex (n : ℕ) (r : Fin (n^2+1)) : Fin (2*n^2+2) :=
  ⟨2*r.val+1,by omega⟩

def fullOddJetIntegerMatrix (n b : ℕ)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) :
    Matrix (Fin (n^2+1)×Fin b) (Fin n×Fin (2*n^2+1)) ℤ :=
  fun row col => (fullJetColumnPolynomial P col.1 col.2 (fullOddJetIndex n row.1)).coeff
    (2*row.2.val+1)

def fullOddJetRationalMatrix (n b : ℕ)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) :
    Matrix (Fin (n^2+1)×Fin b) (Fin n×Fin (2*n^2+1)) ℚ :=
  fun row col => (fullOddJetIntegerMatrix n b P row col:ℚ)/(hermiteJetDenominator n:ℚ)

/-- Exact denominator relation for the concrete rational jet map. -/
theorem fullOddJetRationalMatrix_scale (n b : ℕ)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (row col) :
    (hermiteJetDenominator n:ℚ)*fullOddJetRationalMatrix n b P row col=
      (fullOddJetIntegerMatrix n b P row col:ℚ) := by
  unfold fullOddJetRationalMatrix
  have hq : (hermiteJetDenominator n:ℚ)≠0 := by
    exact_mod_cast (hermiteJetDenominator_pos n).ne'
  field_simp

/-- The integer matrix is precisely the odd coefficient array of the
integral representative of a polynomial's actual cleared jets. -/
theorem fullOddJetIntegerMatrix_mulVec (n b : ℕ)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (W : WeightedJetPolynomial n (2*n^2))
    (row : Fin (n^2+1)×Fin b) :
    (fullOddJetIntegerMatrix n b P).mulVec (fun col => W.coefficient col.1 col.2) row=
      (fullJetCombination P W (fullOddJetIndex n row.1)).coeff (2*row.2.val+1) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,fullJetCombination,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,fullOddJetIntegerMatrix]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact mul_comm _ _

/-- The concrete full matrix inherits the already proved bound for its
integral Taylor representatives, without a new analytic assumption. -/
theorem fullOddJetIntegerMatrix_bound (n b : ℕ)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) {H : ℝ} (hH : 0≤H)
    (hP : ∀i k ℓ,|((P i k).coeff ℓ:ℝ)|≤H) (row col) :
    |(fullOddJetIntegerMatrix n b P row col:ℝ)|≤H := by
  unfold fullOddJetIntegerMatrix fullJetColumnPolynomial
  split_ifs
  · exact hP _ _ _
  · simpa using hH

/-- An odd cleared order has an odd polynomial representative. This is
proved from the actual reflected branches, and justifies keeping only
the odd quotient-basis coordinates in the matrix rows. -/
theorem fullJetColumnPolynomial_even_coeff_zero (hn : 0<n) (hD : Even D)
    (z : Fin n→ℂ) (hi : Function.Injective z) (hpair : ∀i,∃r,z r= -z i)
    (f : ∀i,HermiteDiskBranch n (z i))
    (P : Fin n→Fin (D+2)→ℤ[X]) (hdeg : ∀i k,(P i k).natDegree<n)
    (q : ℂ) (hP : ∀j k i,aeval (z i) (P j k)=q*(f i).powerCoefficient j.val k.val)
    (i : Fin n) (j : Fin (D+1)) (ℓ : Fin (D+2)) (hℓ : Odd ℓ.val)
    {a : ℕ} (ha : Even a) : (fullJetColumnPolynomial P i j ℓ).coeff a=0 := by
  unfold fullJetColumnPolynomial
  split_ifs with hh
  · let k : Fin (D+2) := ⟨ℓ.val-(D-(i.val+2*j.val)),by omega⟩
    have hodd : Odd (i.val+k.val) := by
      rw [Nat.odd_iff]
      rcases hD with ⟨d,hd⟩
      rcases hℓ with ⟨r,hr⟩
      dsimp [k]
      omega
    have hQ : ((P i k).map (Int.castRingHom ℂ)).natDegree<n :=
      (Polynomial.natDegree_map_le).trans_lt (hdeg i k)
    have hval (r : Fin n) : ((P i k).map (Int.castRingHom ℂ)).eval (z r)=
        q*(f r).powerCoefficient i.val k.val := by
      simpa only [Polynomial.eval_map,←algebraMap_int_eq,←Polynomial.aeval_def] using hP i k r
    have hz := hermite_coefficient_representative_coeff_zero hn z hi hpair f
      ((P i k).map (Int.castRingHom ℂ)) hQ i.val k.val q hval
      (ℓ := a) (by rw [ha.neg_one_pow,hodd.neg_one_pow]; norm_num)
    have hz' : ((P i k).coeff a:ℂ)=0 := by simpa using hz
    exact_mod_cast hz'
  · simp

/-- Every coefficient beyond the Hermite degree vanishes in each
column representative, including the unsupported zero columns. -/
theorem fullJetColumnPolynomial_coeff_eq_zero (P : Fin n→Fin (D+2)→ℤ[X])
    (hdeg : ∀i k,(P i k).natDegree<n) (i : Fin n) (j : Fin (D+1))
    (ℓ : Fin (D+2)) {a : ℕ} (ha : n≤a) :
    (fullJetColumnPolynomial P i j ℓ).coeff a=0 := by
  unfold fullJetColumnPolynomial
  split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg _ _).trans_le ha)
  · simp

/-- The row count of the full odd map is still cubic in the degree,
which is sufficient for the coarse sixth-power height argument. -/
theorem fullOddJet_row_count {n b : ℕ} (hn : 0<n) (hn₂ : n=2*b) :
    Fintype.card (Fin (n^2+1)×Fin b)≤n^3 := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  have hb : 0<b := by omega
  subst n
  nlinarith [Nat.mul_le_mul_left b (show 1≤b^2 by nlinarith)]

end Laguerre.Interpolation
