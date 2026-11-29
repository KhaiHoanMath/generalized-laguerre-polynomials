import Laguerre.LogarithmicForms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prime logarithms with flexible absolute constants

The four-fiber argument needs exponential dependence on the number of
primes, but does not need Matveev's particular numerical constant. It
also tolerates any fixed power of the coefficient and radical logarithms.
This file proves that conversion, keeping the scalar logarithm estimate
as an explicit hypothesis until its analytic construction is supplied.
-/

noncomputable section
namespace Laguerre
open Finset Real UniqueFactorizationMonoid
open scoped Classical

/-- A scalar estimate with an absolute exponential rank constant and an
absolute logarithmic exponent. Both constants are independent of the
prime support, coefficients, and heights. -/
def ExponentialPrimeLogarithmEstimate (C : ℝ) (k : ℕ) : Prop :=
  ∀ (P : Finset ℕ) (b : ℕ → ℤ) (B : ℝ), (∀ p ∈ P,p.Prime) → 1≤B →
    (∀ p ∈ P,|(b p : ℝ)|≤B) →
    (∑ p ∈ P,(b p : ℝ)*log p)≠0 →
    -(C^P.card*(∏ p ∈ P,log p)*(1+log B+∑ p ∈ P,log p)^k) <
      log |∑ p ∈ P,(b p : ℝ)*log p|

/-- Every fixed logarithmic power is bounded by an arbitrarily small
positive power, with a displayed absolute constant. -/
theorem fixed_log_power_bound {η x : ℝ} (k : ℕ) (hη : 0<η) (hx : 1≤x) :
    (1+log x)^k ≤ (1+(k : ℝ)/η)^k*x^η := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Real.one_le_rpow hx hη.le
  have hk0 : (0 : ℝ)<k := by exact_mod_cast hk
  let ρ := η/(k : ℝ)
  have hρ : 0<ρ := div_pos hη hk0
  have hlog := Real.log_le_rpow_div hx0.le hρ
  have hone := Real.one_le_rpow hx hρ.le
  have hsum : 1+log x ≤ (1+1/ρ)*x^ρ := by
    rw [div_eq_mul_inv] at hlog
    rw [one_div]
    nlinarith
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hsum k
  rw [mul_pow,←Real.rpow_mul_natCast hx0.le] at hpow
  have he : ρ*(k : ℝ)=η := by dsimp [ρ]; field_simp
  have hi : 1/ρ=(k : ℝ)/η := by dsimp [ρ]; field_simp
  simpa only [he,hi] using hpow

/-- The product of prime logarithms with any fixed factor per prime is
uniformly subpolynomial in the radical. -/
theorem constant_prime_log_product_bound {C η : ℝ} (hC : 0≤C) (hη : 0<η) :
    ∃ D : ℝ, 1≤D ∧ ∀ m : ℕ,
      (∏ p ∈ m.primeFactors,C*log p) ≤ D*((radical m : ℕ) : ℝ)^η := by
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (2*C/η^2))
  let w : ℕ → ℝ := fun p => if p<K then 1+C*(K : ℝ) else 1
  have hw (p : ℕ) : 1≤w p := by
    dsimp [w]
    split <;> nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨∏ p ∈ range K,w p,one_le_prod (fun p _=>hw p),?_⟩
  intro m
  let P := m.primeFactors
  have hind (p : ℕ) (hp : p∈P) : C*log p ≤ w p*(p : ℝ)^η := by
    have hp1 : (1 : ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hpp : 0<(p : ℝ) := zero_lt_one.trans_le hp1
    by_cases hpK : p<K
    · rw [show w p=1+C*(K : ℝ) by simp [w,hpK]]
      have hlog := Real.log_le_sub_one_of_pos hpp
      have hcast : (p : ℝ)≤K := by exact_mod_cast hpK.le
      have hpow := Real.one_le_rpow hp1 hη.le
      exact le_trans (by nlinarith : C*log p≤1+C*(K : ℝ))
        (le_mul_of_one_le_right (by positivity) hpow)
    · rw [show w p=1 by simp [w,hpK],one_mul]
      have hpK' : (K : ℝ)≤p := by exact_mod_cast Nat.le_of_not_gt hpK
      have hlarge := (Real.lt_log_iff_exp_lt hpp).mpr (hK.trans_le hpK')
      have hbudget := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hlarge
      have hlog := Real.log_nonneg hp1
      have hexp := Real.pow_div_factorial_le_exp (x:=log p*η)
        (mul_nonneg hlog hη.le) 2
      rw [Real.rpow_def_of_pos hpp]
      norm_num at hexp
      nlinarith [mul_nonneg hlog (sub_nonneg.mpr hbudget.le)]
  have hsubset : (∏ p ∈ P,w p)≤∏ p ∈ range K,w p := by
    calc
      _ ≤ ∏ p ∈ P∪range K,w p := prod_le_prod_of_subset_of_one_le
        subset_union_left (fun p _=>(hw p).trans' zero_le_one) (fun p _ _=>hw p)
      _ = _ := (prod_subset subset_union_right (fun p _ hn=>by
        have hn' : ¬p<K := by simpa only [mem_range] using hn
        simp [w,hn'])).symm
  rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ P,w p*(p : ℝ)^η := prod_le_prod
      (fun p hp=>mul_nonneg hC (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))) hind
    _ = (∏ p ∈ P,w p)*(∏ p ∈ P,(p : ℝ))^η := by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (fun p _=>by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsubset
      (Real.rpow_nonneg (prod_nonneg (fun p _=>by positivity)) _)

/-- The extra fixed logarithmic power of the radical can be included in
the same subpolynomial budget. -/
theorem prime_logarithmic_budget {C η : ℝ} (k : ℕ) (hC : 0≤C) (hη : 0<η) :
    ∃ D : ℝ, 1≤D ∧ ∀ m : ℕ,
      (∏ p ∈ m.primeFactors,C*log p)*(1+∑ p ∈ m.primeFactors,log p)^k ≤
        D*((radical m : ℕ) : ℝ)^η := by
  obtain ⟨D,hD,hprod⟩ := constant_prime_log_product_bound hC
    (show 0<η/2 by positivity)
  let Q : ℝ := (1+(k : ℝ)/(η/2))^k
  have hQ : 1≤Q := one_le_pow₀
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg k) (by positivity)))
  refine ⟨D*Q,one_le_mul_of_one_le_of_one_le hD hQ,?_⟩
  intro m
  let R : ℝ := ((radical m : ℕ) : ℝ)
  have hR : 1≤R := by
    dsimp [R]
    exact_mod_cast Nat.radical_pos m
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hlogR : (∑ p ∈ m.primeFactors,log p)=log R := by
    dsimp [R]
    rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hlogR]
  have hlog := fixed_log_power_bound k (show 0<η/2 by positivity) hR
  have hmul := mul_le_mul (hprod m) hlog
    (pow_nonneg (by linarith [Real.log_nonneg hR]) _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg hR0.le _))
  have he : R^(η/2)*R^(η/2)=R^η := by rw [←Real.rpow_add hR0]; congr 1 <;> ring
  calc
    _ ≤ (D*R^(η/2))*(Q*R^(η/2)) := hmul
    _ = D*Q*(R^(η/2)*R^(η/2)) := by ring
    _ = _ := by rw [he]

/-- Nearby integers have subpolynomial logarithmic height under any one
of the flexible scalar estimates above. The constants are uniform in
the number and size of their prime divisors. -/
theorem nearby_height_of_exponential_prime {C η : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k) (hη : 0<η) :
    ∃ D : ℝ,1≤D ∧ ∀ x h : ℕ,0<x → 0<h →
      log x ≤ 2*log h+2+D*((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
  obtain ⟨D,hD,hprod⟩ := prime_logarithmic_budget k (zero_le_one.trans hC) hη
  let Q : ℝ := (1+(k : ℝ)/(1/2 : ℝ))^k
  have hQ : 1≤Q := one_le_pow₀
    (le_add_of_nonneg_right (by positivity : (0 : ℝ)≤(k : ℝ)/(1/2 : ℝ)))
  let K := D*Q
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hD hQ
  refine ⟨8*K^2,by nlinarith [sq_nonneg (K-1)],?_⟩
  intro x h hx hh
  let y : ℕ := x+h
  let R : ℝ := ((radical (x*y) : ℕ) : ℝ)
  let L : ℝ := log x
  let B : ℝ := 1+2*log y
  let W : ℝ := K*R^η
  have hy : 0<y := by dsimp [y]; omega
  have hxy : x<y := by dsimp [y]; omega
  have hx' : (0 : ℝ)<x := by exact_mod_cast hx
  have hh' : (0 : ℝ)<h := by exact_mod_cast hh
  have hy' : (0 : ℝ)<y := by exact_mod_cast hy
  have hH : 0≤log h := Real.log_nonneg (by exact_mod_cast hh)
  have hY : 0≤log y := Real.log_nonneg (by exact_mod_cast hy)
  have hB : 1≤B := by dsimp [B]; linarith
  have hBpos : 0<B := zero_lt_one.trans_le hB
  have hR : 0≤R := by dsimp [R]; positivity
  have hW : 0≤W := mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hR _)
  change L≤2*log h+2+8*K^2*R^(2*η)
  have hW2 : 8*W^2=8*K^2*R^(2*η) := by
    rw [mul_comm 2 η,show η*2=η*(2 : ℕ) by norm_num,Real.rpow_mul_natCast hR]
    dsimp [W]
    ring
  rw [←hW2]
  by_cases hxle : x≤h
  · have hL : L≤log h := Real.log_le_log hx' (by exact_mod_cast hxle)
    nlinarith [sq_nonneg W]
  have hlog2 : (1 : ℝ)/2<log 2 := by
    have h0 := Real.lt_log_one_add_of_pos (x:=(1 : ℝ)) (by norm_num)
    norm_num at h0 ⊢
    linarith
  obtain ⟨heq,hpos,hclose,hcoeff⟩ := nearby_log_form hx hxy
  let P := (x*y).primeFactors
  let b := fun p=>(y.factorization p : ℤ)-(x.factorization p : ℤ)
  have hML := hEstimate P b B (fun p hp=>Nat.prime_of_mem_primeFactors hp) hB
    (fun p hp=>(hcoeff p hp).trans (by
      apply (div_le_iff₀ (by linarith : 0<log (2 : ℝ))).mpr
      dsimp [B]
      nlinarith [mul_nonneg hY (show 0≤log (2 : ℝ)-1/2 by linarith)]))
  change (∑ p ∈ P,(b p : ℝ)*log p)=_ at heq
  have h' := hML (heq ▸ hpos.ne')
  rw [heq,abs_of_pos hpos] at h'
  have hratio : ((y : ℝ)-x)/x=(h : ℝ)/x := by dsimp [y]; push_cast; ring
  rw [hratio] at hclose
  have hlog := Real.log_le_log hpos hclose
  rw [Real.log_div hh'.ne' hx'.ne'] at hlog
  have hlogB : 0≤log B := Real.log_nonneg hB
  have hlogp (p : ℕ) (hp : p∈P) : 0≤log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  have hsum : 0≤∑ p ∈ P,log p := Finset.sum_nonneg hlogp
  have hprod0 : 0≤∏ p ∈ P,log p := Finset.prod_nonneg hlogp
  have hsplit : 1+log B+∑ p ∈ P,log p ≤ (1+log B)*(1+∑ p ∈ P,log p) := by
    nlinarith [mul_nonneg hlogB hsum]
  have hsplitpow := pow_le_pow_left₀ (by linarith : (0 : ℝ)≤1+log B+∑ p ∈ P,log p) hsplit k
  have hCprod : C^P.card*(∏ p ∈ P,log p)=∏ p ∈ P,C*log p := by
    rw [prod_mul_distrib,prod_const]
  have hbudget : C^P.card*(∏ p ∈ P,log p)*(1+log B+∑ p ∈ P,log p)^k ≤
      D*R^η*(1+log B)^k := by
    calc
      _ ≤ C^P.card*(∏ p ∈ P,log p)*((1+log B)*(1+∑ p ∈ P,log p))^k :=
        mul_le_mul_of_nonneg_left hsplitpow (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hprod0)
      _ = ((∏ p ∈ P,C*log p)*(1+∑ p ∈ P,log p)^k)*(1+log B)^k := by
        rw [mul_pow,hCprod]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hprod (x*y)) (pow_nonneg (by linarith) _)
  have hcoeffpower : (1+log B)^k≤Q*Real.sqrt B := by
    simpa only [Real.sqrt_eq_rpow] using fixed_log_power_bound k (by norm_num : (0 : ℝ)<1/2) hB
  have hbudget' : C^P.card*(∏ p ∈ P,log p)*(1+log B+∑ p ∈ P,log p)^k ≤
      W*Real.sqrt B := by
    apply hbudget.trans
    have hm := mul_le_mul_of_nonneg_left hcoeffpower
      (mul_nonneg (zero_le_one.trans hD) (Real.rpow_nonneg hR η))
    simpa only [W,K,mul_assoc,mul_left_comm,mul_comm] using hm
  have hL : L<log h+W*Real.sqrt B := by dsimp only [L]; linarith
  have hy2 : (y : ℝ)≤2*(x : ℝ) := by
    exact_mod_cast (show y≤2*x by dsimp [y]; omega)
  have hlogy := Real.log_le_log hy' hy2
  rw [Real.log_mul (by norm_num) hx'.ne'] at hlogy
  have hlog2' : log (2 : ℝ)≤1 := by
    linarith [Real.log_le_sub_one_of_pos (x:=(2 : ℝ)) (by norm_num)]
  have hBL : B≤3+2*L := by dsimp [B,L]; linarith
  nlinarith [Real.sq_sqrt hBpos.le,sq_nonneg (4*W-Real.sqrt B)]

end Laguerre
