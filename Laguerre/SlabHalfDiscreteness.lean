import Laguerre.SlabHalfExtrapolation
import Laguerre.MultiquadraticDiscreteness

/-!
# Arithmetic separation for centered half-grid slab values

Euler derivatives of a pure-torus slab function are represented by an
explicit integer polynomial after translating the signed support. The
multiquadratic norm bound therefore applies to the actual centered values
at every signed half-integer.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

def eulerCoefficients {r : ℕ} {S : Finset (Fin r → ℤ)}
    (z : CoefficientIndex 0 S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t : Fin (r-1) → ℕ) :
    CoefficientIndex 0 S → ℤ := fun lm => z lm*∏ j, γ j lm.2^t j

theorem centeredFunction_eulerCoefficients {r : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex 0 S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t : Fin (r-1) → ℕ) (w : ℂ) :
    centeredFunction ℓ (eulerCoefficients z γ t) w=
      centeredMixedFunction ℓ z γ 0 t w := by
  have h0 (lm : CoefficientIndex 0 S) : (lm.1:ℕ)=0 := by have := lm.1.2; omega
  simp only [centeredFunction,centeredMixedFunction,eulerCoefficients,Int.cast_mul,
    Int.cast_prod,Int.cast_pow,h0,Nat.descFactorial_zero,Nat.cast_one,
    Nat.sub_zero,pow_zero,mul_one]

theorem coefficientMass_euler_slab_le {r T : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (z : CoefficientIndex 0 S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t : Fin (r-1) → ℕ)
    {H G K : ℝ} (hG : 1≤G)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : (∑ j, t j)≤T)
    (hbase : (S.card:ℝ)*Real.exp H*G^T≤Real.exp K) :
    mvCoefficientMass (map (Int.castRingHom ℂ)
      (slabPolynomial M (eulerCoefficients z γ t)))≤Real.exp K := by
  have he : Real.exp (H+(T:ℝ)*Real.log G)=Real.exp H*G^T := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith)]
  have hz' (lm : CoefficientIndex 0 S) :
      |(eulerCoefficients z γ t lm:ℝ)|≤Real.exp (H+(T:ℝ)*Real.log G) := by
    have hh := norm_mixed_coefficient_le z γ 0 t hG (by norm_num; linarith)
      hz hγ (by simpa only [zero_add] using ht) lm
    rw [he]
    simpa only [eulerCoefficients,Int.cast_mul,Int.cast_prod,Int.cast_pow,
      Nat.descFactorial_zero,Nat.cast_one,mul_one,←norm_mul,←norm_prod,←norm_pow,
      ←Int.cast_pow,←Int.cast_prod,←Int.cast_mul,Complex.norm_intCast] using hh
  have hh := coefficientMass_slabPolynomial_le M (eulerCoefficients z γ t) hz'
  simp only [Nat.cast_zero,zero_add,one_mul,he] at hh
  exact hh.trans (by simpa only [mul_assoc] using hbase)

def primeLogRoot {r : ℕ} (p : Fin r → ℕ) : Fin r → ℂ :=
  fun i => Complex.exp ((Real.log (p i):ℂ)/2)

theorem primeLogRoot_sq {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, 0<p i) (i : Fin r) :
    primeLogRoot p i^2=(p i:ℂ) := by
  rw [primeLogRoot,←Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℂ)*((Real.log (p i):ℂ)/2)=(Real.log (p i):ℂ) by ring,
    ←Complex.ofReal_exp,Real.exp_log (by exact_mod_cast hp i)]
  norm_cast

theorem primeLogRoot_zpow {r : ℕ} (p : Fin r → ℕ) (s : ℤ) (i : Fin r) :
    primeLogRoot p i^s=Complex.exp (((s:ℂ)/2)*(Real.log (p i):ℂ)) := by
  rw [primeLogRoot,←Complex.exp_int_mul]
  congr 1
  ring

theorem eval_primeLogRoots_half_eq_fAt {r : ℕ} (p : Fin r → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℤ) (s : ℤ) :
    eval₂ (Int.castRingHom ℂ) (Fin.cons ((s:ℂ)/2) (fun i => primeLogRoot p i^s)) P=
      Work.BW.fAt (fun i => (Real.log (p i):ℂ))
        (map (Int.castRingHom ℂ) P) ((s:ℂ)/2) := by
  rw [Work.BW.fAt,←eval₂_eq_eval_map]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simpa only [Fin.cons_succ,Work.BW.ptC] using primeLogRoot_zpow p s j

/-- The arithmetic gap for the actual centered mixed value. The degree of
the square-root field contributes exactly an exponential factor in rank;
the auxiliary coefficient budget enters only linearly in the exponent. -/
theorem norm_centeredMixedFunction_half_lower {r T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (z : CoefficientIndex 0 S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t : Fin (r-1) → ℕ)
    {H G K U : ℝ} (hG : 1≤G) (hK : 0≤K)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : (∑ j, t j)≤T)
    (hbase : (S.card:ℝ)*Real.exp H*G^T≤Real.exp K)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (s : ℤ)
    (hne : centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ 0 t
      ((s:ℂ)/2)≠0) :
    Real.exp (-((2:ℝ)^r*(K+5*(s.natAbs:ℝ)*U)))≤
      ‖centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ 0 t ((s:ℂ)/2)‖ := by
  let P : MvPolynomial (Fin (r+1)) ℤ := slabPolynomial M (eulerCoefficients z γ t)
  let D : Fin (r+1) → ℕ := Fin.cons 0 (fun i => 2*M i)
  let F : ℂ := centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ 0 t ((s:ℂ)/2)
  let A : ℝ := ∑ i, (M i:ℝ)*Real.log (p i)
  have hlog (i : Fin r) : 0≤Real.log (p i:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le)
  have hA : 0≤A := sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hlog i))
  have hU0 : 0≤U := hA.trans hU
  have hd (i : Fin (r+1)) : P.degreeOf i≤D i :=
    degreeOf_slabPolynomial_le M hS (eulerCoefficients z γ t) i
  have hmass : mvCoefficientMass (map (Int.castRingHom ℂ) P)≤Real.exp K :=
    coefficientMass_euler_slab_le M z γ t hG hz hγ ht hbase
  have heval : eval₂ (Int.castRingHom ℂ)
      (Fin.cons ((s:ℂ)/2) (fun i => primeLogRoot p i^s)) P=
      Complex.exp (((s:ℂ)/2)*(A:ℂ))*F := by
    rw [eval_primeLogRoots_half_eq_fAt]
    change Work.BW.fAt (fun i => (Real.log (p i):ℂ))
      (map (Int.castRingHom ℂ) (slabPolynomial M (eulerCoefficients z γ t)))
        ((s:ℂ)/2)=_
    rw [fAt_slabPolynomial _ M hS,centeredFunction_eulerCoefficients]
    congr 2
    simp only [A,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hPne : eval₂ (Int.castRingHom ℂ)
      (Fin.cons ((s:ℂ)/2) (fun i => primeLogRoot p i^s)) P≠0 := by
    rw [heval]
    exact mul_ne_zero (Complex.exp_ne_zero _) hne
  have hsep := Laguerre.Multiquadratic.norm_polynomial_prime_roots_ge_exp
    p hp hinj (primeLogRoot p) (primeLogRoot_sq p (fun i => (hp i).pos))
    P D hd (by rfl) (Real.exp K) (Real.one_le_exp_iff.mpr hK) hmass
    s ((s:ℂ)/2) hPne
  have hsum : (∑ i : Fin r, (D i.succ:ℝ)*Real.log (p i:ℝ))=2*A := by
    simp only [D,Fin.cons_succ,Nat.cast_mul,Nat.cast_ofNat,A,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [Real.log_exp,hsum,heval,norm_mul] at hsep
  have hfactor : ‖Complex.exp (((s:ℂ)/2)*(A:ℂ))‖≤
      Real.exp ((s.natAbs:ℝ)*U/2) := by
    have he : ((s:ℂ)/2)*(A:ℂ)=(((s:ℝ)/2*A:ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_exp,Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have hsabs : (s:ℝ)≤(s.natAbs:ℝ) := by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using le_abs_self (s:ℝ)
    have h1 := mul_le_mul_of_nonneg_right hsabs hA
    have h2 := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg s.natAbs)
    nlinarith
  have hr : (1:ℝ)≤2^r := one_le_pow₀ (by norm_num)
  have hnonneg : 0≤(s.natAbs:ℝ)*U := mul_nonneg (Nat.cast_nonneg _) hU0
  have hAU := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg s.natAbs)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos ((s.natAbs:ℝ)*U/2))).mp
  calc
    _ = Real.exp ((s.natAbs:ℝ)*U/2-(2:ℝ)^r*(K+5*(s.natAbs:ℝ)*U)) := by
      rw [←Real.exp_add]
      congr 1
    _ ≤ Real.exp (-((2:ℝ)^r*(K+2*(s.natAbs:ℝ)*(2*A)))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0≤(2:ℝ)^r by positivity)
        (show 0≤(s.natAbs:ℝ)*(U-A) by nlinarith)]
    _ ≤ ‖Complex.exp (((s:ℂ)/2)*(A:ℂ))‖*‖F‖ := hsep
    _ ≤ Real.exp ((s.natAbs:ℝ)*U/2)*‖F‖ :=
      mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

end Laguerre.Slab
