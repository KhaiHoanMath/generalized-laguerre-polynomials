import Laguerre.OddLaurentRegularization

/-!
# Integral weighted polynomials and their actual odd Laurent parts

The coefficient array here is an integer polynomial in the centered root
coordinate and the parameter, with the manuscript's weights one and two.
Clearing the weighted degree produces an analytic function on the common
Hermite disk. Finite odd-jet cancellation then gives a holomorphic odd part,
and specializing the parameter gives an actual integer polynomial in the
original Laguerre root. No interpolation-rank assertion is assumed in these
definitions or in the evaluation identities.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Finset Set Complex Filter
open scoped Topology

/-- Integer coefficients of `Z`-degree below `n` and weighted degree at
most `D`, with `wt(Z)=1` and `wt(S)=2`. -/
structure WeightedJetPolynomial (n D : ℕ) where
  coefficient : Fin n → Fin (D+1) → ℤ
  weight : ∀ i j, D < i.val+2*j.val → coefficient i j=0

namespace WeightedJetPolynomial
variable {n D : ℕ} (P : WeightedJetPolynomial n D)

def evaluation (Z S : ℂ) : ℂ :=
  ∑ i, ∑ j, (P.coefficient i j:ℂ)*Z^i.val*S^j.val

/-- Specialize the parameter and substitute `Z=X+s`, so evaluation is
at the original, uncentered Laguerre root. -/
def specialize (s : ℤ) : ℤ[X] :=
  ∑ i, ∑ j, C (P.coefficient i j*s^j.val)*(X+C s)^i.val

theorem aeval_specialize (s : ℤ) (z : ℂ) :
    aeval z (P.specialize s)=P.evaluation (z+(s:ℂ)) (s:ℂ) := by
  simp only [specialize, evaluation, map_sum, map_mul, map_pow,
    map_add, aeval_C, aeval_X, algebraMap_int_eq]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  change (P.coefficient i j:ℂ)*(s:ℂ)^j.val*(z+(s:ℂ))^i.val =
    (P.coefficient i j:ℂ)*(z+(s:ℂ))^i.val*(s:ℂ)^j.val
  ring

/-- Multiply the branch evaluation by `v^D`; every remaining exponent is
nonnegative because the coefficient array has the stated weighted degree. -/
def cleared (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  ∑ i, ∑ j, (P.coefficient i j:ℂ)*(f v)^i.val*v^(D-(i.val+2*j.val))

private theorem monomial_cleared {v t c : ℂ} (hv : v≠0) {i j : ℕ}
    (hij : i+2*j≤D) :
    c*t^i*v^(D-(i+2*j)) = v^D*(c*(t/v)^i*((v⁻¹)^2)^j) := by
  rw [div_pow, ←pow_mul, inv_pow]
  have hpow : v^D=v^(D-(i+2*j))*v^i*v^(2*j) := by
    rw [←pow_add, ←pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp

theorem cleared_eq (f : ℂ → ℂ) {v : ℂ} (hv : v≠0) :
    P.cleared f v = v^D*P.evaluation (f v/v) ((v⁻¹)^2) := by
  simp only [cleared, evaluation, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i.val+2*j.val≤D
  · exact monomial_cleared hv hij
  · simp [P.weight i j (lt_of_not_ge hij)]

theorem analyticAt_cleared {f : ℂ → ℂ} {v : ℂ} (hf : AnalyticAt ℂ f v) :
    AnalyticAt ℂ (P.cleared f) v := by
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact (analyticAt_const.mul (hf.pow _)).mul (analyticAt_id.pow _)

def clearedOdd (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  (P.cleared f v-P.cleared f (-v))/2

theorem clearedOdd_odd (f : ℂ → ℂ) (v : ℂ) :
    P.clearedOdd f (-v)=-P.clearedOdd f v := by
  simp only [clearedOdd, neg_neg]
  ring

theorem analyticOnNhd_clearedOdd {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (hermiteBranchDisk n)) :
    AnalyticOnNhd ℂ (P.clearedOdd f) (hermiteBranchDisk n) := by
  intro v hv
  exact ((P.analyticAt_cleared (hf v hv)).sub
    ((P.analyticAt_cleared (hf (-v) (neg_mem_hermiteBranchDisk hv))).comp
      analyticAt_id.neg)).div_const

def oddPart (f : ℂ → ℂ) : ℂ → ℂ := regularizedOddQuotient (P.clearedOdd f) D

theorem oddPart_zero (f : ℂ → ℂ) : P.oddPart f 0=0 := by
  simp [oddPart]

theorem oddPart_odd (hD : Even D) (f : ℂ → ℂ) (v : ℂ) :
    P.oddPart f (-v)=-P.oddPart f v :=
  regularizedOddQuotient_odd hD (P.clearedOdd_odd f) v

/-- The regularization agrees with the actual difference of evaluations
at the reflected branches at every nonzero scale. -/
theorem twice_oddPart_eq (hD : Even D) (f : ℂ → ℂ) {v : ℂ} (hv : v≠0) :
    2*P.oddPart f v = P.evaluation (f v/v) ((v⁻¹)^2)-
      P.evaluation (f (-v)/(-v)) ((v⁻¹)^2) := by
  rw [oddPart, regularizedOddQuotient_of_ne _ _ hv, clearedOdd,
    P.cleared_eq f hv, P.cleared_eq f (neg_ne_zero.mpr hv), hD.neg_pow]
  simp only [inv_neg, neg_sq]
  field_simp

/-- Holomorphy and the exact first derivative follow from the finite
negative-odd cancellation conditions for the cleared integer polynomial. -/
theorem oddPart_analytic_derivative (hD : Even D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (hermiteBranchDisk n))
    (hvan : ∀ k<D, Odd k → iteratedDeriv k (P.clearedOdd f) 0=0) :
    AnalyticOnNhd ℂ (P.oddPart f) (hermiteBranchDisk n) ∧
      HasDerivAt (P.oddPart f)
        (iteratedDeriv (D+1) (P.clearedOdd f) 0/((D+1).factorial:ℂ)) 0 := by
  have hA := P.analyticOnNhd_clearedOdd hf
  have hzeros := odd_jet_vanishes_of_negative_coefficients hD (P.clearedOdd_odd f) hvan
  exact ⟨regularizedOddQuotient_analyticOnNhd hA hzeros,
    (regularizedOddQuotient_analytic_derivative (hA 0 (zero_mem_hermiteBranchDisk n)) hzeros).2⟩

/-- Cancellation gives the precise boundary regularity required by the
Cauchy estimate on the smaller numerical circle. -/
theorem oddPart_diffContOnCl (hn : 2≤n) (hD : Even D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (hermiteBranchDisk n))
    (hvan : ∀ k<D, Odd k → iteratedDeriv k (P.clearedOdd f) 0=0) :
    DiffContOnCl ℂ (P.oddPart f) (Metric.ball 0 (oddPartRadius n)) := by
  apply (P.oddPart_analytic_derivative hD hf hvan).1.differentiableOn.diffContOnCl_ball
  intro v hv
  apply mem_hermiteBranchDisk_iff.mpr
  have hnorm : ‖v‖≤oddPartRadius n := by simpa using hv
  exact hnorm.trans_lt (oddPartRadius_lt_hermite_disk hn)

/-- Specialization gives an actual integer-polynomial difference whenever
`v⁻²=s`; this is the input used by the block-trace norm theorem. -/
theorem twice_oddPart_eq_specialize (hD : Even D) (f : ℂ → ℂ) {v : ℂ}
    (hv : v≠0) {s : ℤ} (hs : (v⁻¹)^2=(s:ℂ)) :
    2*P.oddPart f v =
      aeval (hermiteUncentered f v) (P.specialize s)-
        aeval (hermiteUncentered f (-v)) (P.specialize s) := by
  rw [P.twice_oddPart_eq hD f hv, P.aeval_specialize, P.aeval_specialize]
  simp only [hermiteUncentered, inv_neg, neg_sq, hs, sub_add_cancel]

end WeightedJetPolynomial
end Laguerre.Interpolation
