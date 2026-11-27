import Laguerre.ImplicitPolynomialDenominators

/-!
# Coarse denominators for the actual formal Hermite equation

The inverse-derivative certificate `h'_n A_n = n!` gives a uniform
denominator of `(n!)^(2*k-1)` for every positive root coefficient. This
version deliberately uses a coarser denominator than the manuscript's
`(3*k)!`, and does not require its exponential generating-function or
partition-denominator calculation.
-/

noncomputable section
namespace Laguerre
open Polynomial PowerSeries
open scoped PowerSeries

theorem scaledHermiteValue_zero {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    scaledHermiteValue n t 0=aeval t (Hermite.hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteValue,Hermite.hermite]
  | one => simp [scaledHermiteValue,Hermite.hermite]
  | more n ih ih' =>
    rw [Hermite.hermite_succ (n+1),Hermite.derivative_hermite_succ]
    simp only [scaledHermiteValue,mul_zero,add_zero,zero_mul,sub_zero,mul_one,
      map_add,map_mul,aeval_X,map_natCast,ih,ih']

/-- Root-displacement polynomial, with inner variable the scale and
outer variable the displacement from the chosen Hermite root. -/
def hermiteDisplacementPolynomial {R : Type*} [CommRing R] (n : ℕ) (z : R) : R[X][X] :=
  scaledHermiteValue n (Polynomial.X+Polynomial.C (Polynomial.C z))
    (Polynomial.C Polynomial.X)

theorem hermiteDisplacementPolynomial_eval {R K : Type*} [CommRing R] [CommRing K]
    (n : ℕ) (z : R) (φ : R→+*K) (y v : K⟦X⟧) :
    FormalImplicit.bivariatePolynomialEval (hermiteDisplacementPolynomial n z) φ y v=
      scaledHermiteValue n (y+PowerSeries.C (φ z)) v := by
  unfold FormalImplicit.bivariatePolynomialEval hermiteDisplacementPolynomial
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (PowerSeries.C.comp φ) v) y)
    (scaledHermiteValue n _ _)=_
  rw [map_scaledHermiteValue]
  simp

theorem hermiteDisplacementPolynomial_zero_parameter {R : Type*} [CommRing R]
    (n : ℕ) (z : R) :
    (hermiteDisplacementPolynomial n z).map (Polynomial.evalRingHom 0)=
      Polynomial.taylor z ((Hermite.hermite n).map (Int.castRingHom R)) := by
  unfold hermiteDisplacementPolynomial
  change (Polynomial.mapRingHom (Polynomial.evalRingHom (0:R)))
    (scaledHermiteValue n (Polynomial.X+Polynomial.C (Polynomial.C z))
      (Polynomial.C Polynomial.X))=_
  rw [map_scaledHermiteValue]
  simp only [map_add,Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X,map_zero]
  rw [scaledHermiteValue_zero,Polynomial.taylor_apply,Polynomial.comp,Polynomial.eval₂_map]
  change (Hermite.hermite n).eval₂ (algebraMap ℤ R[X]) (Polynomial.X+Polynomial.C z)=_
  congr 2

theorem hermiteDisplacementPolynomial_coeff_zero {R : Type*} [CommRing R]
    (n : ℕ) (z : R) :
    ((hermiteDisplacementPolynomial n z).coeff 0).coeff 0=aeval z (Hermite.hermite n) := by
  have h := congrArg (fun P : R[X] => P.coeff 0)
    (hermiteDisplacementPolynomial_zero_parameter n z)
  simpa only [Polynomial.coeff_map,Polynomial.coe_evalRingHom,
    ←Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_zero,
    Polynomial.eval_map,←algebraMap_int_eq,←Polynomial.aeval_def] using h

theorem hermiteDisplacementPolynomial_coeff_linear {R : Type*} [CommRing R]
    (n : ℕ) (z : R) :
    ((hermiteDisplacementPolynomial n z).coeff 1).coeff 0=
      aeval z (Polynomial.derivative (Hermite.hermite n)) := by
  have h := congrArg (fun P : R[X] => P.coeff 1)
    (hermiteDisplacementPolynomial_zero_parameter n z)
  simpa only [Polynomial.coeff_map,Polynomial.coe_evalRingHom,
    ←Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_one,Polynomial.derivative_map,
    Polynomial.eval_map,←algebraMap_int_eq,←Polynomial.aeval_def] using h

/-- Every positive coefficient of a formal root of the actual Hermite
recurrence has the explicit coarse denominator, uniformly over any
coefficient subring containing its initial root. -/
theorem hermite_formal_root_coefficient_denominator {K : Type*} [CommRing K] [Algebra ℚ K]
    (S : Subring K) {n : ℕ} {z : K} (hzS : z∈S)
    (hz : aeval z (Hermite.hermite n)=0)
    {f : K⟦X⟧} (hf₀ : PowerSeries.constantCoeff f=z)
    (hf : scaledHermiteValue n f PowerSeries.X=0) {k : ℕ} (hk : 0<k) :
    (n.factorial:K)^(2*k-1)*PowerSeries.coeff k f∈S := by
  let zS : S := ⟨z,hzS⟩
  let P := hermiteDisplacementPolynomial n zS
  let e : S := aeval zS (Hermite.derivativeQuotient n n)
  let y : K⟦X⟧ := f-PowerSeries.C z
  have hcast (q : ℤ[X]) : (↑(aeval zS q):K)=aeval z q := by
    change S.subtype (aeval zS q)=aeval z q
    simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,map_sum,map_mul,map_pow]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hzero : (↑((P.coeff 0).coeff 0):K)=0 := by
    rw [hermiteDisplacementPolynomial_coeff_zero,hcast,hz]
  have hlinear : (e:K)*(↑((P.coeff 1).coeff 0):K)=(n.factorial:K) := by
    change (↑(aeval zS (Hermite.derivativeQuotient n n)):K)*_= _
    rw [hermiteDisplacementPolynomial_coeff_linear,hcast,hcast]
    have hh := Hermite.aeval_iterate_derivative_hermite hz n
    rw [Hermite.top_derivative_hermite,map_natCast] at hh
    simpa only [mul_comm] using hh.symm
  have hη : (n.factorial:K)*algebraMap ℚ K ((n.factorial:ℚ)⁻¹)=1 := by
    rw [←map_natCast (algebraMap ℚ K) n.factorial,←map_mul,
      mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),map_one]
  have hy₀ : PowerSeries.constantCoeff y=0 := by simp [y,hf₀]
  have hy : FormalImplicit.bivariatePolynomialEval P S.subtype y PowerSeries.X=0 := by
    rw [hermiteDisplacementPolynomial_eval]
    simpa only [y,show S.subtype zS=z from rfl,sub_add_cancel] using hf
  have hi := FormalImplicit.polynomial_root_coefficient_denominator S P
    (natCast_mem S n.factorial) hη e.property hzero hlinear hy₀ hy hk
  simpa only [y,map_sub,PowerSeries.coeff_C,if_neg (Nat.ne_of_gt hk),sub_zero] using hi

/-- The same rescaling gives one denominator for all powers of the root
series. In particular, it applies to every monomial column of the jet map. -/
theorem hermite_formal_power_coefficient_denominator {K : Type*} [CommRing K] [Algebra ℚ K]
    (S : Subring K) {n : ℕ} {z : K} (hzS : z∈S)
    (hz : aeval z (Hermite.hermite n)=0)
    {f : K⟦X⟧} (hf₀ : PowerSeries.constantCoeff f=z)
    (hf : scaledHermiteValue n f PowerSeries.X=0) (j k : ℕ) :
    (n.factorial:K)^(2*k)*PowerSeries.coeff k (f^j)∈S := by
  have hr : PowerSeries.rescale ((n.factorial:K)^2) f∈FormalImplicit.coefficientSubring S := by
    intro i
    rw [PowerSeries.coeff_rescale,←pow_mul]
    by_cases hi : i=0
    · subst i
      simpa only [mul_zero,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,hf₀]
        using hzS
    · have hh := hermite_formal_root_coefficient_denominator S hzS hz hf₀ hf
        (Nat.pos_of_ne_zero hi)
      have hm := S.mul_mem (natCast_mem S n.factorial) hh
      have hpow : (n.factorial:K)*(n.factorial:K)^(2*i-1)=(n.factorial:K)^(2*i) := by
        rw [←pow_succ']
        congr 1
        omega
      simpa only [←mul_assoc,hpow] using hm
  have hp := (FormalImplicit.coefficientSubring S).pow_mem hr j k
  rwa [←map_pow,PowerSeries.coeff_rescale,←pow_mul] at hp

end Laguerre
