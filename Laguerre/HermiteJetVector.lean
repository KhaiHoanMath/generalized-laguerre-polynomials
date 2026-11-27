import Laguerre.HermiteOddJetMatrix

/-!
# Weighted polynomials from full jet column vectors

Zeroing unsupported columns turns every integer column vector into a
genuine weighted polynomial. Those columns are already zero in the
concrete jet matrix, so the matrix product is preserved exactly.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Finset Matrix
open scoped Classical

/-- Retain precisely the monomials of admissible weighted degree. -/
def weightedJetPolynomialOfVector {n D : ℕ}
    (x : (Fin n × Fin (D+1)) → ℤ) : WeightedJetPolynomial n D where
  coefficient i j := if i.val+2*j.val≤D then x (i,j) else 0
  weight i j h := by simp [not_le.mpr h]

theorem weightedJetPolynomialOfVector_bound {n D : ℕ}
    (x : (Fin n × Fin (D+1)) → ℤ) {H : ℝ} (hH : 0≤H)
    (hx : ∀a,|(x a:ℝ)|≤H) (i : Fin n) (j : Fin (D+1)) :
    |((weightedJetPolynomialOfVector x).coefficient i j:ℝ)|≤H := by
  simp only [weightedJetPolynomialOfVector]
  split_ifs
  · exact hx (i,j)
  · simpa using hH

/-- Unsupported monomials have zero columns in the actual matrix, so
discarding their vector entries leaves every row unchanged. -/
theorem fullOddJetIntegerMatrix_mulVec_weighted {n b : ℕ}
    (P : Fin n→Fin (2*n^2+2)→ℤ[X])
    (x : (Fin n×Fin (2*n^2+1))→ℤ) :
    (fullOddJetIntegerMatrix n b P).mulVec
      (fun a => (weightedJetPolynomialOfVector x).coefficient a.1 a.2) =
      (fullOddJetIntegerMatrix n b P).mulVec x := by
  funext row
  simp only [Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro a ha
  by_cases hw : a.1.val+2*a.2.val≤2*n^2
  · simp [weightedJetPolynomialOfVector,hw]
  · have hzero : fullOddJetIntegerMatrix n b P row a=0 := by
      simp [fullOddJetIntegerMatrix,fullJetColumnPolynomial,hw]
    simp [hzero]

/-- Each odd coefficient of the reconstructed polynomial is the
corresponding original integer matrix row. -/
theorem fullJetCombination_vector_odd_coeff {n b : ℕ}
    (P : Fin n→Fin (2*n^2+2)→ℤ[X])
    (x : (Fin n×Fin (2*n^2+1))→ℤ)
    (row : Fin (n^2+1)×Fin b) :
    (fullJetCombination P (weightedJetPolynomialOfVector x)
      (fullOddJetIndex n row.1)).coeff (2*row.2.val+1)=
      (fullOddJetIntegerMatrix n b P).mulVec x row := by
  rw [←fullOddJetIntegerMatrix_mulVec,
    fullOddJetIntegerMatrix_mulVec_weighted]

/-- Reconstruct an odd polynomial below degree `2*b` from its odd
coefficient coordinates. -/
theorem polynomial_eq_sum_odd_coeff {b : ℕ} (Q : ℤ[X])
    (hhigh : ∀a,2*b≤a→Q.coeff a=0)
    (heven : ∀a,Even a→Q.coeff a=0) :
    Q=∑k : Fin b,Polynomial.C (Q.coeff (2*k.val+1))*Polynomial.X^(2*k.val+1) := by
  ext a
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  by_cases ha : a<2*b
  · by_cases he : Even a
    · rw [heven a he]
      symm
      apply sum_eq_zero
      intro k hk
      rw [if_neg]
      rcases he with ⟨t,ht⟩
      omega
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k,hk⟩
      have hkb : k<b := by omega
      rw [sum_eq_single (⟨k,hkb⟩ : Fin b)]
      · simp [show 2*k+1=a by omega]
      · intro j hj hjk
        rw [if_neg]
        intro heq
        have hval : j.val=k := by omega
        exact hjk (Fin.ext hval)
      · simp
  · rw [hhigh a (by omega)]
    symm
    apply sum_eq_zero
    intro k hk
    rw [if_neg]
    have := k.isLt
    omega

/-- Reconstruct the complete integral coefficient polynomial from the
actual matrix rows. Even coefficients and coefficients above the degree
are supplied by the independently proved representative identities. -/
theorem fullJetCombination_vector_eq {n b : ℕ} (hn₂ : n=2*b)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (hdeg : ∀i k,(P i k).natDegree<n)
    (x : (Fin n×Fin (2*n^2+1))→ℤ) (r : Fin (n^2+1))
    (heven : ∀i j a,Even a→
      (fullJetColumnPolynomial P i j (fullOddJetIndex n r)).coeff a=0) :
    fullJetCombination P (weightedJetPolynomialOfVector x) (fullOddJetIndex n r)=
      ∑k : Fin b,Polynomial.C ((fullOddJetIntegerMatrix n b P).mulVec x (r,k))*
        Polynomial.X^(2*k.val+1) := by
  rw [polynomial_eq_sum_odd_coeff
    (fullJetCombination P (weightedJetPolynomialOfVector x) (fullOddJetIndex n r))
    (b:=b) ?_ ?_]
  · apply sum_congr rfl
    intro k hk
    rw [fullJetCombination_vector_odd_coeff P x (r,k)]
  · intro a ha
    simp only [fullJetCombination,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [fullJetColumnPolynomial_coeff_eq_zero P hdeg i j _ (hn₂ ▸ ha),mul_zero]
  · intro a ha
    simp only [fullJetCombination,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [heven i j a ha,mul_zero]

/-- Exact conversion from the integer matrix rows to normalized Taylor
coefficients of the genuine weighted polynomial. -/
theorem fullJet_vector_actual_coefficient {n b : ℕ} (hn₂ : n=2*b)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (hdeg : ∀i k,(P i k).natDegree<n)
    (x : (Fin n×Fin (2*n^2+1))→ℤ) (r : Fin (n^2+1))
    (heven : ∀i j a,Even a→
      (fullJetColumnPolynomial P i j (fullOddJetIndex n r)).coeff a=0)
    {z : ℂ} (f : HermiteDiskBranch n z) (q : ℂ)
    (hP : ∀i k,aeval z (P i k)=q*f.powerCoefficient i.val k.val) :
    q*AnalyticTaylor.coefficient ((weightedJetPolynomialOfVector x).clearedOdd f.value)
      (2*r.val+1)=
      ∑k : Fin b,((fullOddJetIntegerMatrix n b P).mulVec x (r,k):ℂ)*z^(2*k.val+1) := by
  have ho : Odd (fullOddJetIndex n r).val := ⟨r.val,by simp [fullOddJetIndex]⟩
  have heval := fullJetCombination_eval P (weightedJetPolynomialOfVector x) f q hP
    (fullOddJetIndex n r) ho
  change aeval z (fullJetCombination P (weightedJetPolynomialOfVector x)
    (fullOddJetIndex n r))=q*AnalyticTaylor.coefficient
      ((weightedJetPolynomialOfVector x).clearedOdd f.value) (2*r.val+1) at heval
  rw [←heval,
    fullJetCombination_vector_eq hn₂ P hdeg x r heven]
  simp only [map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    algebraMap_int_eq]
  rfl

/-- A single prescribed matrix row becomes exactly the prescribed
normalized analytic jet; the common denominator cancels. -/
theorem fullJet_vector_actual_coefficient_of_unit {n b : ℕ} (hn₂ : n=2*b)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (hdeg : ∀i k,(P i k).natDegree<n)
    (x : (Fin n×Fin (2*n^2+1))→ℤ) (r t : Fin (n^2+1)) (k : Fin b)
    (heven : ∀i j a,Even a→
      (fullJetColumnPolynomial P i j (fullOddJetIndex n r)).coeff a=0)
    {z : ℂ} (f : HermiteDiskBranch n z) (q c : ℤ) (hq : q≠0)
    (hP : ∀i a,aeval z (P i a)=(q:ℂ)*f.powerCoefficient i.val a.val)
    (hrow : ∀a,(fullOddJetIntegerMatrix n b P).mulVec x a=
      if a=(t,k) then q*c else 0) :
    AnalyticTaylor.coefficient ((weightedJetPolynomialOfVector x).clearedOdd f.value)
      (2*r.val+1)=if r=t then (c:ℂ)*z^(2*k.val+1) else 0 := by
  have he := fullJet_vector_actual_coefficient hn₂ P hdeg x r heven f (q:ℂ) hP
  have hs : (∑j : Fin b,((fullOddJetIntegerMatrix n b P).mulVec x (r,j):ℂ)*
      z^(2*j.val+1))=(q:ℂ)*(if r=t then (c:ℂ)*z^(2*k.val+1) else 0) := by
    simp only [hrow,Prod.mk.injEq]
    by_cases hr : r=t
    · subst r
      simp
      ring
    · simp [hr]
  exact mul_left_cancel₀ (by exact_mod_cast hq : (q:ℂ)≠0) (he.trans hs)

/-- The last-order unit vector gives precisely the finite cancellation
and normalized target equations used by the imaginary-height theorem. -/
theorem fullJet_vector_jet_conditions {n b : ℕ} (hn₂ : n=2*b)
    (P : Fin n→Fin (2*n^2+2)→ℤ[X]) (hdeg : ∀i a,(P i a).natDegree<n)
    (x : (Fin n×Fin (2*n^2+1))→ℤ) (k : Fin b)
    (heven : ∀r i j a,Even a→
      (fullJetColumnPolynomial P i j (fullOddJetIndex n r)).coeff a=0)
    {z : ℂ} (f : HermiteDiskBranch n z) (q c : ℤ) (hq : q≠0)
    (hP : ∀i a,aeval z (P i a)=(q:ℂ)*f.powerCoefficient i.val a.val)
    (hrow : ∀a,(fullOddJetIntegerMatrix n b P).mulVec x a=
      if a=(⟨n^2,by omega⟩,k) then q*c else 0) :
    (∀ℓ,ℓ<2*n^2→Odd ℓ→
      iteratedDeriv ℓ ((weightedJetPolynomialOfVector x).clearedOdd f.value) 0=0) ∧
    iteratedDeriv (2*n^2+1) ((weightedJetPolynomialOfVector x).clearedOdd f.value) 0 /
      ((2*n^2+1).factorial:ℂ)=(c:ℂ)*z^(2*k.val+1) := by
  let t : Fin (n^2+1) := ⟨n^2,by omega⟩
  constructor
  · intro ℓ hℓ ho
    obtain ⟨r,hr⟩ := ho
    have hrn : r<n^2 := by omega
    let a : Fin (n^2+1) := ⟨r,by omega⟩
    have hat : a≠t := by intro hh; have := congrArg Fin.val hh; dsimp [a,t] at this; omega
    have hh := fullJet_vector_actual_coefficient_of_unit hn₂ P hdeg x a t k
      (heven a) f q c hq hP hrow
    rw [if_neg hat] at hh
    have hindex : 2*a.val+1=ℓ := by dsimp [a]; omega
    rw [hindex] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (by exact_mod_cast Nat.factorial_ne_zero ℓ)
  · have hh := fullJet_vector_actual_coefficient_of_unit hn₂ P hdeg x t t k
      (heven t) f q c hq hP hrow
    simpa [AnalyticTaylor.coefficient,t] using hh

end Laguerre.Interpolation
