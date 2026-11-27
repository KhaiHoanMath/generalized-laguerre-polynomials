import Laguerre.PowerSeriesIntegralRoot

/-!
# A coarse explicit implicit-root denominator

Rescaling the parameter by `δ²` and the root displacement by `δ` makes
the linear coefficient one. When `δ/h'(0)` belongs to the coefficient
ring, the resulting formal root is integral coefficient by coefficient.
Thus the original coefficient of order `k>0` has denominator dividing
`δ^(2*k-1)`. The estimate uses ordinary coefficients and no factorial
partition assumption.
-/

noncomputable section
namespace Laguerre.FormalImplicit
open Polynomial PowerSeries Finset
open scoped PowerSeries

variable {K : Type*} [CommRing K]

def bivariateValue (a : ℕ→ℕ→K) (N M : ℕ) (y v : K⟦X⟧) : K⟦X⟧ :=
  ∑ i ∈ range N, ∑ j ∈ range M, PowerSeries.C (a i j)*y^i*v^j

def normalizedCoefficient (a : ℕ→ℕ→K) (δ e : K) (i j : ℕ) : K :=
  if i=1 ∧ j=0 then 1 else e*a i j*δ^(i+2*j-2)

theorem normalizedCoefficient_mul {a : ℕ→ℕ→K} {δ e : K}
    (hzero : a 0 0=0) (hlinear : e*a 1 0=δ) (i j : ℕ) :
    δ^2*normalizedCoefficient a δ e i j=e*a i j*δ^(i+2*j) := by
  by_cases hij : i=1 ∧ j=0
  · rcases hij with ⟨rfl,rfl⟩
    simp [normalizedCoefficient,hlinear,pow_two]
  · rw [normalizedCoefficient,if_neg hij]
    by_cases h : i+2*j<2
    · have hi : i=0 ∧ j=0 := by omega
      rcases hi with ⟨rfl,rfl⟩
      simp [hzero]
    · have he : 2+(i+2*j-2)=i+2*j := by omega
      calc
        _ = e*a i j*(δ^2*δ^(i+2*j-2)) := by ring
        _ = _ := by rw [←pow_add,he]

def normalizedPolynomial (a : ℕ→ℕ→K) (δ e : K) (N M : ℕ) : K⟦X⟧[X] :=
  ∑ i ∈ range N, ∑ j ∈ range M,
    Polynomial.C (PowerSeries.C (normalizedCoefficient a δ e i j)*PowerSeries.X^j)*Polynomial.X^i

theorem normalizedPolynomial_coeff (a : ℕ→ℕ→K) (δ e : K) (N M i : ℕ) :
    (normalizedPolynomial a δ e N M).coeff i =
      if i<N then ∑ j ∈ range M,
        PowerSeries.C (normalizedCoefficient a δ e i j)*PowerSeries.X^j else 0 := by
  classical
  simp only [normalizedPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_range]
  split_ifs <;> simp_all

theorem normalizedPolynomial_linear (a : ℕ→ℕ→K) (δ e : K) {N M : ℕ}
    (hN : 1<N) (hM : 0<M) :
    PowerSeries.constantCoeff ((normalizedPolynomial a δ e N M).coeff 1)=1 := by
  rw [normalizedPolynomial_coeff,if_pos hN,map_sum]
  rw [sum_eq_single 0]
  · simp [normalizedCoefficient]
  · intro j hj hj0
    simp [hj0]
  · simp [hM]

theorem normalizedPolynomial_integral (S : Subring K) {a : ℕ→ℕ→K} {δ e : K}
    (hδ : δ∈S) (he : e∈S) {N M : ℕ}
    (ha : ∀i<N,∀j<M,a i j∈S) :
    ∀i,(normalizedPolynomial a δ e N M).coeff i∈coefficientSubring S := by
  intro i
  rw [normalizedPolynomial_coeff]
  split_ifs with hi
  · intro k
    rw [map_sum]
    apply S.sum_mem
    intro j hj
    simp only [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · unfold normalizedCoefficient
      split_ifs
      · exact S.one_mem
      · exact S.mul_mem (S.mul_mem he (ha i hi j (mem_range.mp hj))) (S.pow_mem hδ _)
    · exact S.zero_mem
  · exact (coefficientSubring S).zero_mem

/-- Exact identity behind the rescaling, before any integrality argument. -/
theorem normalizedPolynomial_eval {a : ℕ→ℕ→K} {δ e : K}
    (hzero : a 0 0=0) (hlinear : e*a 1 0=δ) (N M : ℕ) (y : K⟦X⟧) :
    PowerSeries.C (δ^2)*(normalizedPolynomial a δ e N M).eval y=
      PowerSeries.C e*bivariateValue a N M (PowerSeries.C δ*y)
        (PowerSeries.C (δ^2)*PowerSeries.X) := by
  simp only [normalizedPolynomial,bivariateValue,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mul_pow,map_pow]
  have hc := congrArg (PowerSeries.C (R := K)) (normalizedCoefficient_mul hzero hlinear i j)
  simp only [map_mul,map_pow,pow_add,pow_mul] at hc
  linear_combination y^i*PowerSeries.X^j*hc

theorem rescale_bivariateValue (a : ℕ→ℕ→K) (N M : ℕ) (y v : K⟦X⟧) (r : K) :
    PowerSeries.rescale r (bivariateValue a N M y v)=
      bivariateValue a N M (PowerSeries.rescale r y) (PowerSeries.rescale r v) := by
  simp only [bivariateValue,map_sum,map_mul,map_pow]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hC (c : K) : PowerSeries.rescale r (PowerSeries.C c)=PowerSeries.C c := by
    ext k
    simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    split_ifs <;> simp_all
  rw [hC]

/-- Explicit coarse denominators for an actual formal solution of a
finite polynomial equation. All coefficients of the equation and the
inverse-derivative certificate lie in the indicated subring. -/
theorem root_coefficient_denominator (S : Subring K) {a : ℕ→ℕ→K} {δ η e : K}
    (hδ : δ∈S) (hδη : δ*η=1) (he : e∈S) {N M : ℕ} (hN : 1<N) (hM : 0<M)
    (ha : ∀i<N,∀j<M,a i j∈S) (hzero : a 0 0=0) (hlinear : e*a 1 0=δ)
    {y : K⟦X⟧} (hy₀ : PowerSeries.constantCoeff y=0)
    (hy : bivariateValue a N M y PowerSeries.X=0) {k : ℕ} (hk : 0<k) :
    δ^(2*k-1)*PowerSeries.coeff k y∈S := by
  let w : K⟦X⟧ := PowerSeries.C η*PowerSeries.rescale (δ^2) y
  have hw₀ : PowerSeries.constantCoeff w=0 := by
    simp only [w,map_mul,PowerSeries.constantCoeff_C]
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,hy₀]
  have hew : PowerSeries.C δ*w=PowerSeries.rescale (δ^2) y := by
    simp only [w,←mul_assoc,←map_mul,hδη,map_one,one_mul]
  have hr := congrArg (PowerSeries.rescale (δ^2)) hy
  rw [rescale_bivariateValue,PowerSeries.rescale_X,map_zero] at hr
  have hw : (normalizedPolynomial a δ e N M).eval w=0 := by
    have hh := normalizedPolynomial_eval hzero hlinear N M w
    rw [hew,hr,mul_zero] at hh
    have hinv : PowerSeries.C (η^2)*PowerSeries.C (δ^2)=(1:K⟦X⟧) := by
      rw [←map_mul,←mul_pow,mul_comm η δ,hδη,one_pow,map_one]
    have hh' := congrArg (fun u => PowerSeries.C (η^2)*u) hh
    simpa only [←mul_assoc,hinv,one_mul,mul_zero] using hh'
  have hi := coeff_mem_of_unit_implicit S (normalizedPolynomial a δ e N M)
    (normalizedPolynomial_integral S hδ he ha)
    (normalizedPolynomial_linear a δ e hN hM) hw₀ hw k
  have hcoef : PowerSeries.coeff k w=δ^(2*k-1)*PowerSeries.coeff k y := by
    dsimp only [w]
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]
    have hpow : (δ^2)^k=δ*δ^(2*k-1) := by
      rw [←pow_mul,←pow_succ']
      congr 1
      omega
    rw [hpow]
    calc
      _ = (δ*η)*(δ^(2*k-1)*PowerSeries.coeff k y) := by ring
      _ = _ := by rw [hδη,one_mul]
  rwa [hcoef] at hi

end Laguerre.FormalImplicit
