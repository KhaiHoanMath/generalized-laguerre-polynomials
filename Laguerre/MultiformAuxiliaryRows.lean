import Laguerre.MultiformAuxiliary
import Laguerre.MultiformDerivativeAlgebra

/-!
# Rational orbit equations for multiform auxiliary polynomials

Signed rational orbit values are identified with the real logarithmic curve.
Integer invariant derivatives of every box monomial have a common denominator
and an explicit projective row-height bound. The finite-box Siegel construction
therefore produces a nonzero integer auxiliary polynomial with all prescribed
signed-center mixed vanishings and a proved coefficient-mass bound.

Only the elementary dimension inequality is supplied as a numerical premise.
No logarithmic lower bound or unexplained row-height assumption is used here.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset MvPolynomial
open scoped Classical

def orbitLog {r : ℕ} (a b : Fin r → ℕ) (i : Fin r) : ℝ :=
  Real.log (a i : ℝ)-Real.log (b i : ℝ)

theorem norm_orbitLog_le {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (A : Fin r → ℝ)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i) (i : Fin r) :
    ‖(orbitLog a b i : ℂ)‖ ≤ A i := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have ha0 : 0 ≤ Real.log (a i : ℝ) := Real.log_nonneg (by exact_mod_cast ha i)
  have hb0 : 0 ≤ Real.log (b i : ℝ) := Real.log_nonneg (by exact_mod_cast hb i)
  unfold orbitLog
  exact abs_le.mpr ⟨by linarith [hbA i],by linarith [haA i]⟩

theorem exp_orbitLog {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin r) :
    Complex.exp (orbitLog a b i : ℂ) = (a i : ℂ)/(b i : ℂ) := by
  rw [←Complex.ofReal_exp]
  unfold orbitLog
  rw [Real.exp_sub,Real.exp_log (by exact_mod_cast ha i),Real.exp_log (by exact_mod_cast hb i)]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]

theorem ptC_orbitLog {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ) :
    Work.BW.ptC (fun i => (orbitLog a b i : ℂ)) (s : ℂ) = rationalOrbitPoint a b s := by
  funext i
  refine Fin.cases (by rfl) (fun j => ?_) i
  change Complex.exp ((s : ℂ)*(orbitLog a b j : ℂ)) = ((a j : ℂ)/(b j : ℂ))^s
  rw [Complex.exp_int_mul,exp_orbitLog a b ha hb j]

def orbitDerivativeFunctional {r q : ℕ} (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (s : ℤ) (t : Fin q → ℕ) :
    MvPolynomial (Fin (r+1)) ℚ →ₗ[ℚ] ℚ :=
  (MvPolynomial.aeval (rationalOrbitPoint (K:=ℚ) a b s)).toLinearMap.comp
    (applyInvariantDerivsLinearMap (fun k i => (w k i : ℚ)) t)

@[simp] theorem orbitDerivativeFunctional_apply {r q : ℕ}
    (w : Fin q → Fin (r+1) → ℤ) (a b : Fin r → ℕ) (s : ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℚ) :
    orbitDerivativeFunctional w a b s t P =
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (applyInvariantDerivsOver (fun k i => (w k i : ℚ)) t P) := by
  simp only [orbitDerivativeFunctional,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    applyInvariantDerivsLinearMap_apply,MvPolynomial.aeval_eq_eval]

theorem cast_orbitDerivativeFunctional {r q : ℕ}
    (w : Fin q → Fin (r+1) → ℤ) (a b : Fin r → ℕ) (s : ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℚ) :
    (orbitDerivativeFunctional w a b s t P : ℂ) =
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  rw [orbitDerivativeFunctional_apply]
  change (algebraMap ℚ ℂ) (MvPolynomial.eval (rationalOrbitPoint a b s)
    (applyInvariantDerivsOver (fun k i => (w k i : ℚ)) t P)) = _
  rw [MvPolynomial.map_eval]
  rw [map_applyInvariantDerivsOver]
  have hp : (fun i => (algebraMap ℚ ℂ) (rationalOrbitPoint (K:=ℚ) a b s i)) =
      rationalOrbitPoint (K:=ℂ) a b s := by
    funext i
    refine Fin.cases (by simp [rationalOrbitPoint]) (fun j => ?_) i
    simp [rationalOrbitPoint]
  simp only [Function.comp_def]
  rw [hp]
  simp only [map_intCast,applyInvariantDerivsOver_complex]

/-- Derivative growth for an individual monomial in the degree box. -/
theorem norm_orbitDerivative_monomial_le {r q : ℕ}
    (D : Fin (r+1) → ℕ) (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (A : Fin r → ℝ) (_hA : ∀ i, 0≤A i)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i)
    {W S : ℝ} (hW : 0≤W) (hw : ∀ k i, |(w k i : ℝ)| ≤ W)
    (hS : 1≤S) (s : ℤ) (hs : |(s : ℝ)|≤S)
    (t : Fin q → ℕ) (T : ℕ) (ht : ∑ k,t k≤T) (lm : DegreeBox D) :
    ‖(orbitDerivativeFunctional w a b s t
      (MvPolynomial.monomial (boxExponent lm) 1) : ℂ)‖ ≤
      Real.exp ((T : ℝ)*Real.log (max 1 (W*∑ i,(D i : ℝ)))+
        (D 0 : ℝ)*Real.log S+S*∑ i : Fin r,(D i.succ : ℝ)*A i) := by
  rw [cast_orbitDerivativeFunctional]
  simp only [MvPolynomial.map_monomial,map_one]
  rw [←ptC_orbitLog a b ha hb s]
  change ‖Work.BW.fAt (fun i => (orbitLog a b i : ℂ))
    (Work.BW.applyW (fun k i => (w k i : ℂ)) t
      (MvPolynomial.monomial (boxExponent lm) 1)) (s : ℂ)‖ ≤ _
  have hdeg (i : Fin (r+1)) :
      (MvPolynomial.monomial (boxExponent lm) (1 : ℂ)).degreeOf i ≤ D i := by
    exact (degreeOf_monomial_le_exponent _ _ i).trans
      (by simpa using (Nat.le_of_lt_succ (lm i).isLt))
  have hwC (k i) : ‖(w k i : ℂ)‖ ≤ W := by simpa only [Complex.norm_intCast] using hw k i
  have hh := norm_fAt_applyW_le (fun k i => (w k i : ℂ)) t
    (fun i => (orbitLog a b i : ℂ)) (MvPolynomial.monomial (boxExponent lm) 1)
    D hdeg hW hwC (s : ℂ)
  simp only [mvCoefficientMass_monomial,norm_one,mul_one,Complex.norm_intCast] at hh
  let C : ℝ := max 1 (W*∑ i,(D i : ℝ))
  have hC : 1≤C := le_max_left _ _
  have hC0 : 0<C := by linarith
  have hpow : (W*∑ i,(D i : ℝ))^(∑ k,t k) ≤ C^T :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ hC ht)
  have hSpow : (max 1 |(s : ℝ)|)^(D 0) ≤ S^(D 0) :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le hS hs) _
  have hsum : (∑ i : Fin r,(D i.succ : ℝ)*‖(orbitLog a b i : ℂ)‖) ≤
      ∑ i : Fin r,(D i.succ : ℝ)*A i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (norm_orbitLog_le a b ha hb A haA hbA i) (Nat.cast_nonneg _))
  have he : Real.exp (|(s : ℝ)| *∑ i : Fin r,(D i.succ : ℝ)*‖(orbitLog a b i : ℂ)‖) ≤
      Real.exp (S*∑ i : Fin r,(D i.succ : ℝ)*A i) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul hs hsum (by positivity) (by linarith)
  calc
    _ ≤ (W*∑ i,(D i : ℝ))^(∑ k,t k)*(max 1 |(s : ℝ)|)^(D 0)*
        Real.exp (|(s : ℝ)| *∑ i : Fin r,(D i.succ : ℝ)*‖(orbitLog a b i : ℂ)‖) := hh
    _ ≤ C^T*S^(D 0)*Real.exp (S*∑ i : Fin r,(D i.succ : ℝ)*A i) :=
      mul_le_mul (mul_le_mul hpow hSpow (by positivity) (by positivity)) he
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hC0,
        Real.exp_nat_mul,Real.exp_log (by linarith : 0<S)]

/-- Uniform exponential upper bound for the signed orbit denominator. -/
theorem rationalOrbitDenominator_le_exp {r : ℕ}
    (D : Fin (r+1) → ℕ) (a b : Fin r → ℕ)
    (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i) (A : Fin r → ℝ) (_hA : ∀ i, 0≤A i)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i)
    {S : ℝ} (hS : 0≤S) (s : ℤ) (hs : |(s : ℝ)|≤S) :
    (rationalOrbitDenominator a b s D : ℝ) ≤
      Real.exp (2*S*∑ i : Fin r,(D i.succ : ℝ)*A i) := by
  have hden : 0<(rationalOrbitDenominator a b s D : ℝ) := by
    exact_mod_cast rationalOrbitDenominator_pos a b ha hb s D
  apply (Real.log_le_iff_le_exp hden).mp
  rw [log_rationalOrbitDenominator a b ha hb s D]
  have hsum : (∑ i : Fin r,(D i.succ : ℝ)*Real.log ((a i*b i : ℕ) : ℝ)) ≤
      2*∑ i : Fin r,(D i.succ : ℝ)*A i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (ha i).ne') (by exact_mod_cast (hb i).ne')]
    nlinarith [mul_nonneg (Nat.cast_nonneg (D i.succ)) (sub_nonneg.mpr (haA i)),
      mul_nonneg (Nat.cast_nonneg (D i.succ)) (sub_nonneg.mpr (hbA i))]
  have heabs : (s.natAbs : ℝ) = |(s : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs s)
  have hs' : (s.natAbs : ℝ)≤S := by rw [heabs]; exact hs
  have hh := mul_le_mul hs' hsum (by positivity) hS
  nlinarith only [hh]

/-- A common signed-orbit denominator controls the projective height of
an entire derivative-equation row. -/
theorem orbitDerivative_row_logHeight_le {r q : ℕ}
    (D : Fin (r+1) → ℕ) (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (A : Fin r → ℝ) (hA : ∀ i, 0≤A i)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i)
    {W S : ℝ} (hW : 0≤W) (hw : ∀ k i, |(w k i : ℝ)| ≤ W)
    (hS : 1≤S) (s : ℤ) (hs : |(s : ℝ)|≤S)
    (t : Fin q → ℕ) (T : ℕ) (ht : ∑ k,t k≤T) :
    Height.logHeight (fun lm : DegreeBox D => orbitDerivativeFunctional w a b s t
      (MvPolynomial.monomial (boxExponent lm) 1)) ≤
      (T : ℝ)*Real.log (max 1 (W*∑ i,(D i : ℝ)))+
        (D 0 : ℝ)*Real.log S+3*S*∑ i : Fin r,(D i.succ : ℝ)*A i := by
  let x : DegreeBox D → ℚ := fun lm => orbitDerivativeFunctional w a b s t
    (MvPolynomial.monomial (boxExponent lm) 1)
  have hclear (lm : DegreeBox D) : ∃ z : ℤ,
      (rationalOrbitDenominator a b s D : ℚ)*x lm = (z : ℚ) := by
    let P : MvPolynomial (Fin (r+1)) ℤ := MvPolynomial.monomial (boxExponent lm) 1
    have hPdeg (i : Fin (r+1)) : P.degreeOf i ≤ D i := by
      dsimp only [P]
      rw [MvPolynomial.degreeOf_monomial_eq _ _ (by decide)]
      simpa using Nat.le_of_lt_succ (lm i).isLt
    obtain ⟨z,hz⟩ := denominator_mul_eval₂_rationalOrbit_intCast (K:=ℚ)
      (applyInvariantDerivsOver w t P) D
      (fun i => (degreeOf_applyInvariantDerivsOver_int_le w t P i).trans (hPdeg i))
      a b ha hb s
    refine ⟨z,?_⟩
    have hf (z : ℤ) : (Int.castRingHom ℚ) z = (z : ℚ) := rfl
    simpa only [x,P,orbitDerivativeFunctional_apply,MvPolynomial.eval₂_eq_eval_map,
      map_applyInvariantDerivsOver,MvPolynomial.map_monomial,map_one,hf,Int.cast_one] using hz
  choose z hz using hclear
  have hden0 : (rationalOrbitDenominator a b s D : ℚ) ≠ 0 := by
    exact_mod_cast (rationalOrbitDenominator_pos a b ha hb s D).ne'
  have hH : 0 ≤ (T : ℝ)*Real.log (max 1 (W*∑ i,(D i : ℝ)))+
      (D 0 : ℝ)*Real.log S+3*S*∑ i : Fin r,(D i.succ : ℝ)*A i := by
    have hc := Real.log_nonneg (le_max_left 1 (W*∑ i,(D i : ℝ)))
    have hslog := Real.log_nonneg hS
    have hsum : 0 ≤ ∑ i : Fin r,(D i.succ : ℝ)*A i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i))
    positivity
  apply rational_logHeight_le_of_cleared_coefficients_exp x
    (rationalOrbitDenominator a b s D : ℚ) hden0 z hz hH
  intro lm
  have hzc : (rationalOrbitDenominator a b s D : ℂ)*(x lm : ℂ) = (z lm : ℂ) := by
    exact_mod_cast hz lm
  have hznorm : |(z lm : ℝ)| =
      (rationalOrbitDenominator a b s D : ℝ)*‖(x lm : ℂ)‖ := by
    have hh := congrArg norm hzc
    simpa only [norm_mul,Complex.norm_natCast,Complex.norm_intCast] using hh.symm
  rw [hznorm]
  have hv := norm_orbitDerivative_monomial_le D w a b ha hb A hA haA hbA hW hw hS s hs t T ht lm
  have hd := rationalOrbitDenominator_le_exp D a b ha hb A hA haA hbA (by linarith) s hs
  calc
    _ ≤ Real.exp (2*S*∑ i : Fin r,(D i.succ : ℝ)*A i)*
        Real.exp ((T : ℝ)*Real.log (max 1 (W*∑ i,(D i : ℝ)))+
          (D 0 : ℝ)*Real.log S+S*∑ i : Fin r,(D i.succ : ℝ)*A i) :=
      mul_le_mul hd hv (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

@[simp] theorem card_degreeBox {r : ℕ} (D : Fin (r+1) → ℕ) :
    Fintype.card (DegreeBox D) = ∏ i,(D i+1) := by
  simp [DegreeBox,Fintype.card_pi]

/-- Height cost for all signed centers and a box of derivative orders. -/
def auxiliaryRowHeight {r : ℕ} (D : Fin (r+1) → ℕ) (A : Fin r → ℝ)
    (W : ℝ) (q S T : ℕ) : ℝ :=
  ((q*T : ℕ) : ℝ)*Real.log (max 1 (W*∑ i,(D i : ℝ)))+
    (D 0 : ℝ)*Real.log S+3*S*∑ i : Fin r,(D i.succ : ℝ)*A i

/-- A concrete integer auxiliary polynomial vanishing at every signed
rational orbit point and mixed derivative in the prescribed budgets. -/
theorem exists_integer_auxiliary_polynomial {r q : ℕ}
    (D : Fin (r+1) → ℕ) (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (A : Fin r → ℝ) (hA : ∀ i, 0≤A i)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i)
    {W : ℝ} (hW : 0≤W) (hw : ∀ k i, |(w k i : ℝ)| ≤ W)
    (S T : ℕ) (hS : 1≤S)
    (hcount : 2*((2*S+1)*(T+1)^q) ≤ ∏ i,(D i+1)) :
    ∃ P : MvPolynomial (Fin (r+1)) ℤ, P ≠ 0 ∧
      (∀ i,P.degreeOf i≤D i) ∧
      (∀ s : ℤ, |s|≤S → ∀ t : Fin q → ℕ, ∑ k,t k≤T →
        MvPolynomial.eval (rationalOrbitPoint a b s)
          (Work.BW.applyW (fun k i => (w k i : ℂ)) t
            (MvPolynomial.map (Int.castRingHom ℂ) P)) = 0) ∧
      mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) P) ≤
        Real.exp (auxiliaryRowHeight D A W q S T+2*Real.log (∏ i,(D i+1 : ℕ))) := by
  let ι := Fin (2*S+1) × (Fin q → Fin (T+1))
  let center (i : Fin (2*S+1)) : ℤ := (i : ℕ)-(S : ℤ)
  let φ : ι → MvPolynomial (Fin (r+1)) ℚ →ₗ[ℚ] ℚ :=
    fun e => orbitDerivativeFunctional w a b (center e.1) (fun k => (e.2 k : ℕ))
  have hcard : 2*Fintype.card ι ≤ Fintype.card (DegreeBox D) := by
    simpa only [ι,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,card_degreeBox] using hcount
  have hSreal : (1 : ℝ)≤S := by exact_mod_cast hS
  have hH : 0≤auxiliaryRowHeight D A W q S T := by
    unfold auxiliaryRowHeight
    have hc := Real.log_nonneg (le_max_left 1 (W*∑ i,(D i : ℝ)))
    have hslog := Real.log_nonneg hSreal
    have hsum : 0≤∑ i : Fin r,(D i.succ : ℝ)*A i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i))
    positivity
  have hheight (e : ι) : Height.logHeight
      (fun lm : DegreeBox D => φ e (MvPolynomial.monomial (boxExponent lm) 1)) ≤
        auxiliaryRowHeight D A W q S T := by
    have hsZ : |center e.1|≤S := by
      apply abs_le.mpr
      have hh := e.1.isLt
      dsimp only [center]
      omega
    have hs : |(center e.1 : ℝ)|≤(S : ℝ) := by exact_mod_cast hsZ
    have ht : (∑ k : Fin q,(e.2 k : ℕ))≤q*T := by
      calc
        _ ≤ ∑ _k : Fin q,T := Finset.sum_le_sum (fun k _ => Nat.le_of_lt_succ (e.2 k).isLt)
        _ = _ := by simp
    exact orbitDerivative_row_logHeight_le D w a b ha hb A hA haA hbA hW hw hSreal
      (center e.1) hs (fun k => (e.2 k : ℕ)) (q*T) ht
  obtain ⟨P,hP,hdeg,hvan,hmass⟩ := exists_integer_boxPolynomial D φ hH hcard hheight
  refine ⟨P,hP,hdeg,?_,?_⟩
  · intro s hs t ht
    have hs' := abs_le.mp hs
    let j : Fin (2*S+1) := ⟨(s+(S : ℤ)).toNat,by omega⟩
    let u : Fin q → Fin (T+1) := fun k => ⟨t k,by
      have hh : t k≤∑ j,t j := Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (Finset.mem_univ k)
      omega⟩
    have hcenter : center j=s := by dsimp only [center,j]; omega
    have hv := hvan (j,u)
    change orbitDerivativeFunctional w a b (center j) (fun k => (u k : ℕ))
      (MvPolynomial.map (Int.castRingHom ℚ) P) = 0 at hv
    have hu : (fun k => (u k : ℕ))=t := rfl
    rw [hcenter,hu] at hv
    have hc := congrArg (algebraMap ℚ ℂ) hv
    simp only [map_zero] at hc
    change (orbitDerivativeFunctional w a b s t (MvPolynomial.map (Int.castRingHom ℚ) P) : ℂ) = 0 at hc
    rw [cast_orbitDerivativeFunctional,MvPolynomial.map_map] at hc
    have he : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext z; simp
    simpa only [he] using hc
  · simpa only [card_degreeBox,Nat.cast_prod] using hmass

end Laguerre.Multiform
