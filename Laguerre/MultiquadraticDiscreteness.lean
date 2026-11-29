import Laguerre.PrimeKummer
import Laguerre.MultiformAnalyticBounds
import Mathlib.NumberTheory.NumberField.House

/-!
# Arithmetic separation at multiquadratic points

The product of all conjugates of a nonzero algebraic integer is a
nonzero integer. Uniform conjugate bounds therefore give explicit
lower bounds at one embedding. Applied to polynomials at powers of
prime square roots, the degree of the number field is exactly `2^r`.
-/

noncomputable section
namespace Laguerre.Multiquadratic
open Finset MvPolynomial
open scoped Classical NumberField

/-- A nonzero algebraic integer cannot be small at one embedding if
all its other conjugates are bounded. -/
theorem one_le_norm_mul_conjugate_bound_pow {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : IsIntegral ℤ x) (hx0 : x≠0) (φ : K →+* ℂ)
    (H : ℝ) (hH : 0≤H) (hconj : ∀ σ : K →+* ℂ,‖σ x‖≤H) :
    1≤‖φ x‖*H^(Module.finrank ℚ K-1) := by
  let z : 𝓞 K := ⟨x,hx⟩
  have hnorm : Algebra.norm ℚ x≠0 := Algebra.norm_ne_zero_iff.mpr hx0
  have hz : Algebra.norm ℤ z≠0 := by
    intro h
    apply hnorm
    change Algebra.norm ℚ (z : K)=0
    rw [←Algebra.coe_norm_int z,h]
    simp
  have hone : (1 : ℝ)≤‖Algebra.norm ℚ x‖ := by
    change 1≤‖Algebra.norm ℚ (z : K)‖
    rw [←Algebra.coe_norm_int z,←Rat.norm_cast_real]
    simp only [Rat.cast_intCast,Real.norm_eq_abs,←Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have hh : NumberField.house x≤H := by
    rw [NumberField.house,pi_norm_le_iff_of_nonneg hH]
    exact hconj
  exact hone.trans ((NumberField.norm_norm_le_norm_mul_house_pow x φ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NumberField.house_nonneg x) hh _)
      (norm_nonneg _)))

/-- Coordinate denominators clear a polynomial value integrally. The
coordinates themselves may lie in any algebra over the integers. -/
theorem isIntegral_clear_polynomial {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (P : MvPolynomial σ ℤ) (D : σ → ℕ) (hD : ∀ i,P.degreeOf i≤D i)
    (x : σ → K) (c : σ → ℕ)
    (hc : ∀ i,IsIntegral ℤ ((c i : K)*x i)) :
    IsIntegral ℤ ((∏ i,(c i : K)^D i)*eval₂ (Int.castRingHom K) x P) := by
  rw [eval₂_eq',Finset.mul_sum]
  apply IsIntegral.sum
  intro d hd
  have heq : (∏ i,(c i : K)^D i)*
      (((P.coeff d : ℤ) : K)*∏ i,x i^d i)=
      ((P.coeff d : ℤ) : K)*∏ i,(c i : K)^(D i-d i)*((c i : K)*x i)^d i := by
    calc
      _=((P.coeff d : ℤ) : K)*((∏ i,(c i : K)^D i)*(∏ i,x i^d i)) := by ring
      _=((P.coeff d : ℤ) : K)*∏ i,(c i : K)^D i*x i^d i := by
        rw [Finset.prod_mul_distrib]
      _=_ := by
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hdi : d i≤D i := (le_degreeOf_of_mem_support i hd).trans (hD i)
        rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hdi]
  change IsIntegral ℤ ((∏ i,(c i : K)^D i)*
    (((P.coeff d : ℤ) : K)*∏ i,x i^d i))
  rw [heq]
  exact (isIntegral_intCast (P.coeff d)).mul
    (IsIntegral.prod _ (fun i _ =>
      ((isIntegral_natCast (c i)).pow _).mul ((hc i).pow _)))

private theorem degreeOf_map_int {σ : Type*} (P : MvPolynomial σ ℤ) (i : σ) :
    (map (Int.castRingHom ℂ) P).degreeOf i=P.degreeOf i := by
  unfold degreeOf
  rw [degrees_map_of_injective P (f:=Int.castRingHom ℂ) Int.cast_injective]

/-- A common integral denominator and a coordinate box bound control
every complex embedding of an integer polynomial value. -/
theorem norm_polynomial_embedding_le {K σ : Type*} [Field K] [NumberField K] [Fintype σ]
    (P : MvPolynomial σ ℤ) (D : σ → ℕ) (hD : ∀ i,P.degreeOf i≤D i)
    (x : σ → K) (c : σ → ℕ) (hc : ∀ i,1≤c i)
    (M : ℝ) (hM : mvCoefficientMass (map (Int.castRingHom ℂ) P)≤M)
    (φ : K →+* ℂ) (hbox : ∀ i,‖φ (x i)‖≤(c i : ℝ)) :
    ‖φ (eval₂ (Int.castRingHom K) x P)‖≤M*∏ i,(c i : ℝ)^D i := by
  have heval : φ (eval₂ (Int.castRingHom K) x P)=
      eval (fun i => φ (x i)) (map (Int.castRingHom ℂ) P) := by
    rw [←eval₂_eq_eval_map]
    have hcomp : φ.comp (Int.castRingHom K)=Int.castRingHom ℂ := by ext n; simp
    have h := map_eval₂Hom (Int.castRingHom K) x φ P
    rw [hcomp] at h
    exact h
  rw [heval]
  exact (norm_eval_le_coefficientMass_mul_prod (map (Int.castRingHom ℂ) P) D
    (fun i => by rw [degreeOf_map_int]; exact hD i) (fun i => φ (x i))
    (fun i => (c i : ℝ)) (fun i => by exact_mod_cast hc i) hbox).trans
      (mul_le_mul_of_nonneg_right hM (Finset.prod_nonneg (fun i _ => by positivity)))

/-- Explicit separation of a nonzero polynomial value in a number
field, with one denominator box used for integrality and conjugate
growth. The coefficient bound enters logarithmically. -/
theorem norm_polynomial_ge_exp {K σ : Type*} [Field K] [NumberField K] [Fintype σ]
    (P : MvPolynomial σ ℤ) (D : σ → ℕ) (hD : ∀ i,P.degreeOf i≤D i)
    (x : σ → K) (c : σ → ℕ) (hc : ∀ i,1≤c i)
    (hint : ∀ i,IsIntegral ℤ ((c i : K)*x i))
    (M : ℝ) (hM1 : 1≤M) (hM : mvCoefficientMass (map (Int.castRingHom ℂ) P)≤M)
    (hbox : ∀ φ : K →+* ℂ,∀ i,‖φ (x i)‖≤(c i : ℝ))
    (φ : K →+* ℂ) (hne : eval₂ (Int.castRingHom K) x P≠0) :
    Real.exp (-((Module.finrank ℚ K : ℝ)*
      (Real.log M+2*Real.log (∏ i,(c i : ℝ)^D i))))≤
        ‖φ (eval₂ (Int.castRingHom K) x P)‖ := by
  let Q : ℕ := ∏ i,c i^D i
  have hQ1 : 1≤Q := Finset.one_le_prod (fun i _ => one_le_pow₀ (hc i))
  have hQ : (1 : ℝ)≤Q := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ)<Q := by linarith
  have hQK : (Q : K)≠0 := by exact_mod_cast (by omega : Q≠0)
  let y : K := eval₂ (Int.castRingHom K) x P
  let z : K := (Q : K)*y
  have hz : IsIntegral ℤ z := by
    simpa only [z,y,Q,Nat.cast_prod,Nat.cast_pow] using
      isIntegral_clear_polynomial P D hD x c hint
  have hz0 : z≠0 := mul_ne_zero hQK hne
  have hmass0 : 0≤M := by linarith
  have hconj (σ : K →+* ℂ) : ‖σ z‖≤M*(Q : ℝ)^2 := by
    have hy := norm_polynomial_embedding_le P D hD x c hc M hM σ (hbox σ)
    have hQcast : (∏ i,(c i : ℝ)^D i)=(Q : ℝ) := by simp [Q]
    rw [hQcast] at hy
    calc
      ‖σ z‖=(Q : ℝ)*‖σ y‖ := by simp [z]
      _≤(Q : ℝ)*(M*Q) := mul_le_mul_of_nonneg_left hy hQ0.le
      _=M*(Q : ℝ)^2 := by ring
  have hH1 : 1≤M*(Q : ℝ)^2 := by
    nlinarith [sq_nonneg ((Q : ℝ)-1)]
  have hH0 : 0<M*(Q : ℝ)^2 := by linarith
  have hQH : (Q : ℝ)≤M*(Q : ℝ)^2 := by nlinarith
  have hdegree : 1≤Module.finrank ℚ K := by
    have h : 0<Module.finrank ℚ K := Module.finrank_pos
    omega
  have hnorm := one_le_norm_mul_conjugate_bound_pow z hz hz0 φ
    (M*(Q : ℝ)^2) hH0.le hconj
  have hpow : 1≤‖φ y‖*(M*(Q : ℝ)^2)^(Module.finrank ℚ K) := by
    calc
      1≤‖φ z‖*(M*(Q : ℝ)^2)^(Module.finrank ℚ K-1) := hnorm
      _=‖φ y‖*((Q : ℝ)*(M*(Q : ℝ)^2)^(Module.finrank ℚ K-1)) := by
        simp only [z,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
        ring
      _≤‖φ y‖*((M*(Q : ℝ)^2)*(M*(Q : ℝ)^2)^(Module.finrank ℚ K-1)) := by
        gcongr
      _=‖φ y‖*(M*(Q : ℝ)^2)^(Module.finrank ℚ K) := by
        rw [←pow_succ',Nat.sub_add_cancel hdegree]
  have hexp : Real.exp ((Module.finrank ℚ K : ℝ)*
      (Real.log M+2*Real.log (∏ i,(c i : ℝ)^D i)))=
        (M*(Q : ℝ)^2)^(Module.finrank ℚ K) := by
    have hlog : Real.log M+2*Real.log (∏ i,(c i : ℝ)^D i)=
        Real.log (M*(Q : ℝ)^2) := by
      rw [Real.log_mul (by linarith : M≠0) (pow_ne_zero _ hQ0.ne'),Real.log_pow]
      simp [Q]
    rw [hlog,Real.exp_nat_mul,Real.exp_log hH0]
  rw [Real.exp_neg,hexp]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hH0 _)).mpr hpow

/-- Powers of a square root of a positive integer have a uniform
conjugate bound, for positive and negative exponents alike. -/
theorem norm_root_zpow_le {K : Type*} [Field K] [NumberField K]
    (p : ℕ) (hp : 1≤p) (u : K) (hu : u^2=(p : K))
    (φ : K →+* ℂ) (s : ℤ) : ‖φ (u^s)‖≤(p : ℝ)^s.natAbs := by
  have hpR : (1 : ℝ)≤p := by exact_mod_cast hp
  have hsq : ‖φ u‖^2=(p : ℝ) := by
    rw [←norm_pow,←map_pow,hu,map_natCast,Complex.norm_natCast]
  have hu1 : 1≤‖φ u‖ := by nlinarith [norm_nonneg (φ u)]
  have hup : ‖φ u‖≤(p : ℝ) := by nlinarith
  cases s with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast,zpow_natCast,map_pow,norm_pow,Int.natAbs_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) hup _
  | negSucc n =>
      simp only [zpow_negSucc,map_inv₀,map_pow,norm_inv,norm_pow,Int.natAbs_negSucc]
      have hinv : (‖φ u‖^(n+1))⁻¹≤1 :=
        (inv_le_iff_one_le_mul₀ (pow_pos (by linarith : 0<‖φ u‖) _)).mpr
          (by simpa using one_le_pow₀ (n:=n+1) hu1)
      exact hinv.trans (one_le_pow₀ hpR)

/-- The denominator `p^|s|` clears the signed power of a square root
integrally. No field norm estimate is used in this arithmetic fact. -/
theorem isIntegral_clear_root_zpow {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (hp : 1≤p) (u : K) (hu : u^2=(p : K)) (s : ℤ) :
    IsIntegral ℤ ((p : K)^s.natAbs*u^s) := by
  have huI : IsIntegral ℤ u := IsIntegral.of_pow (by norm_num : 0<2)
    (hu ▸ isIntegral_natCast p)
  have hu0 : u≠0 := by
    intro h
    have hp0 : (p : K)≠0 := by exact_mod_cast (by omega : p≠0)
    apply hp0
    simpa [h] using hu.symm
  cases s with
  | ofNat n =>
      simpa only [Int.ofNat_eq_natCast,Int.natAbs_natCast,zpow_natCast] using
        ((isIntegral_natCast p : IsIntegral ℤ (p : K)).pow n).mul (huI.pow n)
  | negSucc n =>
      simp only [Int.natAbs_negSucc,zpow_negSucc]
      have hsq : (p : K)^(n+1)=(u^(n+1))^2 := by
        rw [←hu,←pow_mul,←pow_mul]
        congr 1
        omega
      rw [hsq,pow_two,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hu0),mul_one]
      exact huI.pow _

/-- A polynomial with zero additive degree ignores its additive
evaluation coordinate. -/
theorem eval₂_ignore_additive {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (hP : P.degreeOf 0=0) (a b : ℂ) (y : Fin r → ℂ) :
    eval₂ (Int.castRingHom ℂ) (Fin.cons a y) P=
      eval₂ (Int.castRingHom ℂ) (Fin.cons b y) P := by
  rw [eval₂_eq',eval₂_eq']
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d 0=0 := by
    have hh := le_degreeOf_of_mem_support (0 : Fin (r+1)) hd
    omega
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [hd0]

/-- A nonzero integer polynomial at signed powers of distinct prime
square roots has an explicit lower bound with exponential rank cost.
The first coordinate is immaterial because its degree bound is zero. -/
theorem norm_polynomial_prime_roots_ge_exp {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(p i : ℂ))
    (P : MvPolynomial (Fin (r+1)) ℤ) (D : Fin (r+1) → ℕ)
    (hD : ∀ i,P.degreeOf i≤D i) (hD0 : D 0=0)
    (M : ℝ) (hM1 : 1≤M) (hM : mvCoefficientMass (map (Int.castRingHom ℂ) P)≤M)
    (s : ℤ) (a : ℂ)
    (hne : eval₂ (Int.castRingHom ℂ) (Fin.cons a (fun i => ρ i^s)) P≠0) :
    Real.exp (-((2 : ℝ)^r*(Real.log M+
      2*(s.natAbs : ℝ)*(∑ i : Fin r,(D i.succ : ℝ)*Real.log (p i : ℝ)))))≤
        ‖eval₂ (Int.castRingHom ℂ) (Fin.cons a (fun i => ρ i^s)) P‖ := by
  let K := Work.BW.EL (algebraMap ℚ ℂ) ρ
  have hρQ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (p i : ℚ) := by
    intro i
    simpa using hρ i
  let : NumberField K := Work.BW.EL_numberField hρQ
  let u : Fin r → K := Work.BW.rhoE (algebraMap ℚ ℂ) ρ
  have hu (i : Fin r) : u i^2=(p i : K) := by
    have hh := Work.BW.rhoE_sq hρQ i
    simpa [u] using hh
  let φ : K →+* ℂ := (IntermediateField.val (Work.BW.EL (algebraMap ℚ ℂ) ρ)).toRingHom
  let x : Fin (r+1) → K := Fin.cons 0 (fun i => u i^s)
  let c : Fin (r+1) → ℕ := Fin.cons 1 (fun i => p i^s.natAbs)
  have hc (i : Fin (r+1)) : 1≤c i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · exact one_le_pow₀ (hp j).one_lt.le
  have hint (i : Fin (r+1)) : IsIntegral ℤ ((c i : K)*x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [c,x] using (isIntegral_zero : IsIntegral ℤ (0 : K))
    · simpa only [c,x,Fin.cons_succ,Nat.cast_pow] using
        isIntegral_clear_root_zpow (p j) (hp j).one_lt.le (u j) (hu j) s
  have hbox (σ : K →+* ℂ) (i : Fin (r+1)) : ‖σ (x i)‖≤(c i : ℝ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [c,x]
    · simpa only [c,x,Fin.cons_succ,Nat.cast_pow] using
        norm_root_zpow_le (p j) (hp j).one_lt.le (u j) (hu j) σ s
  have hP0 : P.degreeOf 0=0 := by have h := hD 0; omega
  have heval : φ (eval₂ (Int.castRingHom K) x P)=
      eval₂ (Int.castRingHom ℂ) (Fin.cons a (fun i => ρ i^s)) P := by
    have hcomp : φ.comp (Int.castRingHom K)=Int.castRingHom ℂ := by ext n; simp
    have hh := map_eval₂Hom (Int.castRingHom K) x φ P
    rw [hcomp] at hh
    change φ (eval₂ (Int.castRingHom K) x P)=
      eval₂ (Int.castRingHom ℂ) (φ ∘ x) P at hh
    rw [hh]
    have hx : φ ∘ x=Fin.cons 0 (fun i => ρ i^s) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [x]
      · change φ (u j^s)=ρ j^s
        rw [map_zpow₀]
        rfl
    rw [hx]
    exact eval₂_ignore_additive P hP0 0 a _
  have hy0 : eval₂ (Int.castRingHom K) x P≠0 := by
    intro hy
    apply hne
    rw [←heval,hy,map_zero]
  have hmain := norm_polynomial_ge_exp P D hD x c hc hint M hM1 hM hbox φ hy0
  rw [heval] at hmain
  have hdegree : Module.finrank ℚ K=2^r := by
    have hh := Work.BW.est17_finrank
      (fun i => by exact_mod_cast (hp i).ne_zero) hρQ
      (kummerCond_distinct_primes p hp hinj)
    simpa only [Module.finrank_self,mul_one] using hh
  have hlog : Real.log (∏ i,(c i : ℝ)^D i)=
      (s.natAbs : ℝ)*(∑ i : Fin r,(D i.succ : ℝ)*Real.log (p i : ℝ)) := by
    rw [Fin.prod_univ_succ]
    simp only [c,Fin.cons_zero,Fin.cons_succ,Nat.cast_one,one_pow,one_mul,Nat.cast_pow]
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (pow_ne_zero _ (by
      exact_mod_cast (hp i).ne_zero : (p i : ℝ)≠0)))]
    simp_rw [Real.log_pow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hdegree,hlog] at hmain
  simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hmain

end Laguerre.Multiquadratic
