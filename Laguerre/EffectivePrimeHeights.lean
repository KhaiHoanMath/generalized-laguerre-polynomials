import Laguerre.ExponentialPrimeLogarithms

/-!
Explicit natural constants for the prime-product and nearby-height steps.
This development uses the existing proved scalar estimate as an
input and replaces its Archimedean existential majorants by closed natural
expressions. It does not introduce any further analytic assumption.
-/

namespace Laguerre.EffectiveCutoff
open Finset Real UniqueFactorizationMonoid
open scoped Classical

/-- A cutoff beyond which a fixed prime-logarithm factor is absorbed by
the reciprocal power `1/d`. -/
def primeLogCutoff (C d : ℕ) : ℕ := (2*d*C)^(2*d)

/-- An explicit majorant for all prime factors below `primeLogCutoff`. -/
def primeLogProductConstant (C d : ℕ) : ℕ :=
  (C*primeLogCutoff C d)^(primeLogCutoff C d)

theorem primeLogCutoff_pos {C d : ℕ} (hC : 1≤C) (hd : 0<d) :
    0<primeLogCutoff C d := by
  unfold primeLogCutoff
  positivity

theorem primeLogProductConstant_pos {C d : ℕ} (hC : 1≤C) (hd : 0<d) :
    0<primeLogProductConstant C d := by
  have hM := primeLogCutoff_pos hC hd
  unfold primeLogProductConstant
  positivity

theorem prime_log_factor_le_rpow {C d p : ℕ} (hC : 1≤C) (hd : 0<d)
    (hp : 1≤p) (hMp : primeLogCutoff C d≤p) :
    (C : ℝ)*log p ≤ (p : ℝ)^(1/(d : ℝ)) := by
  have hd' : (0 : ℝ)<d := by exact_mod_cast hd
  have hp' : (1 : ℝ)≤p := by exact_mod_cast hp
  have hC' : (0 : ℝ)≤C := by positivity
  have hα : (0 : ℝ)<1/((2*d : ℕ) : ℝ) := by positivity
  have hpow : ((2*d*C : ℕ) : ℝ)≤(p : ℝ)^(1/((2*d : ℕ) : ℝ)) := by
    have hb : (0 : ℝ)≤((2*d*C : ℕ) : ℝ) := by positivity
    have hm : (((2*d*C : ℕ) : ℝ)^(2*d))≤p := by
      exact_mod_cast hMp
    have hr := Real.rpow_le_rpow (pow_nonneg hb _) hm hα.le
    simpa only [one_div,Real.pow_rpow_inv_natCast hb (by omega : 2*d≠0)] using hr
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hp') hα
  have hlog' : log (p : ℝ)≤((2*d : ℕ) : ℝ)*(p : ℝ)^(1/((2*d : ℕ) : ℝ)) := by
    convert hlog using 1
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hlog' hC'
  calc
    (C : ℝ)*log p ≤ ((2*d*C : ℕ) : ℝ)*(p : ℝ)^(1/((2*d : ℕ) : ℝ)) := by
      push_cast at hmul ⊢
      nlinarith
    _ ≤ (p : ℝ)^(1/((2*d : ℕ) : ℝ))*(p : ℝ)^(1/((2*d : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
    _ = (p : ℝ)^(1/(d : ℝ)) := by
      rw [←Real.rpow_add (zero_lt_one.trans_le hp')]
      congr 1
      push_cast
      field_simp
      ring

theorem constant_prime_log_product_bound_explicit {C d : ℕ}
    (hC : 1≤C) (hd : 0<d) (m : ℕ) :
    (∏ p ∈ m.primeFactors,(C : ℝ)*log p) ≤
      (primeLogProductConstant C d : ℝ)*((radical m : ℕ) : ℝ)^(1/(d : ℝ)) := by
  let M := primeLogCutoff C d
  let A : ℝ := C*M
  let w : ℕ → ℝ := fun p => if p<M then A else 1
  have hM : 0<M := primeLogCutoff_pos hC hd
  have hA : 1≤A := by
    dsimp [A]
    exact_mod_cast (show 1≤C*M by nlinarith)
  have hw (p : ℕ) : 1≤w p := by dsimp [w]; split; exact hA; exact le_rfl
  have hd' : (0 : ℝ)<d := by exact_mod_cast hd
  have hη : (0 : ℝ)<1/(d : ℝ) := by positivity
  let P := m.primeFactors
  have hind (p : ℕ) (hp : p∈P) :
      (C : ℝ)*log p ≤ w p*(p : ℝ)^(1/(d : ℝ)) := by
    have hp1 : (1 : ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hpp : (0 : ℝ)<p := zero_lt_one.trans_le hp1
    by_cases hpM : p<M
    · rw [show w p=A by simp [w,hpM]]
      have hlog := Real.log_le_sub_one_of_pos hpp
      have hcast : (p : ℝ)≤M := by exact_mod_cast hpM.le
      have hpow := Real.one_le_rpow hp1 hη.le
      apply le_trans (b:=A)
      · dsimp [A]
        nlinarith [Nat.cast_nonneg (α:=ℝ) C]
      · exact le_mul_of_one_le_right (zero_le_one.trans hA) hpow
    · rw [show w p=1 by simp [w,hpM],one_mul]
      exact prime_log_factor_le_rpow hC hd (Nat.prime_of_mem_primeFactors hp).one_le
        (Nat.le_of_not_gt hpM)
  have hsubset : (∏ p ∈ P,w p)≤∏ p ∈ range M,w p := by
    calc
      _ ≤ ∏ p ∈ P∪range M,w p := prod_le_prod_of_subset_of_one_le
        subset_union_left (fun p _=>(hw p).trans' zero_le_one) (fun p _ _=>hw p)
      _ = _ := (prod_subset subset_union_right (fun p _ hn=>by
        have hn' : ¬p<M := by simpa only [mem_range] using hn
        simp [w,hn'])).symm
  have hrange : (∏ p ∈ range M,w p)=(primeLogProductConstant C d : ℝ) := by
    calc
      _ = ∏ _p ∈ range M,A := prod_congr rfl (fun p hp=>by simp [w,mem_range.mp hp])
      _ = _ := by simp [primeLogProductConstant,A,M]
  rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ P,w p*(p : ℝ)^(1/(d : ℝ)) := prod_le_prod
      (fun p hp=>mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))) hind
    _ = (∏ p ∈ P,w p)*(∏ p ∈ P,(p : ℝ))^(1/(d : ℝ)) := by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (fun p _=>by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsubset.trans_eq hrange)
      (Real.rpow_nonneg (prod_nonneg (fun p _=>by positivity)) _)

/-- Natural coefficient after absorbing a fixed logarithmic power of
the radical in the other half of the exponent. -/
def primeLogBudgetConstant (C k d : ℕ) : ℕ :=
  primeLogProductConstant C (2*d)*(1+2*k*d)^k

theorem primeLogBudgetConstant_pos {C d : ℕ} (k : ℕ)
    (hC : 1≤C) (hd : 0<d) : 0<primeLogBudgetConstant C k d := by
  have hP := primeLogProductConstant_pos hC (by omega : 0<2*d)
  unfold primeLogBudgetConstant
  positivity

theorem prime_logarithmic_budget_explicit {C d : ℕ} (k : ℕ)
    (hC : 1≤C) (hd : 0<d) (m : ℕ) :
    (∏ p ∈ m.primeFactors,(C : ℝ)*log p)*(1+∑ p ∈ m.primeFactors,log p)^k ≤
      (primeLogBudgetConstant C k d : ℝ)*((radical m : ℕ) : ℝ)^(1/(d : ℝ)) := by
  let R : ℝ := ((radical m : ℕ) : ℝ)
  have hR : 1≤R := by dsimp [R]; exact_mod_cast Nat.radical_pos m
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hd' : (0 : ℝ)<d := by exact_mod_cast hd
  have hη : (0 : ℝ)<1/((2*d : ℕ) : ℝ) := by positivity
  have hlogR : (∑ p ∈ m.primeFactors,log p)=log R := by
    dsimp [R]
    rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hlogR]
  have hlog := fixed_log_power_bound k hη hR
  have hcoeff : (1+(k : ℝ)/(1/((2*d : ℕ) : ℝ)))^k=((1+2*k*d)^k : ℕ) := by
    push_cast
    congr 1
    field_simp
  rw [hcoeff] at hlog
  have hprod := constant_prime_log_product_bound_explicit hC (by omega : 0<2*d) m
  have hmul := mul_le_mul hprod hlog
    (pow_nonneg (by linarith [Real.log_nonneg hR]) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _))
  have he : R^(1/((2*d : ℕ) : ℝ))*R^(1/((2*d : ℕ) : ℝ))=R^(1/(d : ℝ)) := by
    rw [←Real.rpow_add hR0]
    congr 1
    push_cast
    field_simp
    ring
  calc
    _ ≤ ((primeLogProductConstant C (2*d) : ℝ)*R^(1/((2*d : ℕ) : ℝ)))*
      (((1+2*k*d)^k : ℕ) : ℝ)*R^(1/((2*d : ℕ) : ℝ)) := by nlinarith [hmul]
    _ = (primeLogProductConstant C (2*d) : ℝ)*(((1+2*k*d)^k : ℕ) : ℝ)*
      (R^(1/((2*d : ℕ) : ℝ))*R^(1/((2*d : ℕ) : ℝ))) := by ring
    _ = _ := by rw [he]; simp [primeLogBudgetConstant,R]

/-- The nearby-height argument with its prime-logarithmic budget
supplied explicitly. Every resulting coefficient is displayed. -/
theorem nearby_height_of_logarithmic_budget {C η : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k)
    (D : ℝ) (hD : 1≤D)
    (hprod : ∀ m : ℕ,
      (∏ p ∈ m.primeFactors,C*log p)*(1+∑ p ∈ m.primeFactors,log p)^k ≤
        D*((radical m : ℕ) : ℝ)^η) :
    ∀ x h : ℕ, 0<x → 0<h →
      log x ≤ 2*log h+2+(8*(D*(1+(k : ℝ)/(1/2 : ℝ))^k)^2)*
        ((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
  let Q : ℝ := (1+(k : ℝ)/(1/2 : ℝ))^k
  have hQ : 1≤Q := one_le_pow₀
    (le_add_of_nonneg_right (by positivity : (0 : ℝ)≤(k : ℝ)/(1/2 : ℝ)))
  let K := D*Q
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hD hQ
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

/-- A natural nearby-height coefficient at reciprocal exponent `1/d`. -/
def nearbyHeightConstant (C k d : ℕ) : ℕ :=
  8*(primeLogBudgetConstant C k d*(1+2*k)^k)^2

theorem nearbyHeightConstant_pos {C d : ℕ} (k : ℕ)
    (hC : 1≤C) (hd : 0<d) : 0<nearbyHeightConstant C k d := by
  have hD := primeLogBudgetConstant_pos k hC hd
  unfold nearbyHeightConstant
  positivity

theorem nearby_height_explicit {C d : ℕ} (k : ℕ)
    (hC : 1≤C) (hd : 0<d)
    (hEstimate : ExponentialPrimeLogarithmEstimate (C : ℝ) k)
    (x h : ℕ) (hx : 0<x) (hh : 0<h) :
    log x ≤ 2*log h+2+(nearbyHeightConstant C k d : ℝ)*
      ((radical (x*(x+h)) : ℕ) : ℝ)^(2/(d : ℝ)) := by
  have hD : (1 : ℝ)≤primeLogBudgetConstant C k d := by
    exact_mod_cast primeLogBudgetConstant_pos k hC hd
  have hb := nearby_height_of_logarithmic_budget (by exact_mod_cast hC) hEstimate
    (primeLogBudgetConstant C k d : ℝ) hD
    (prime_logarithmic_budget_explicit k hC hd) x h hx hh
  have he : (2 : ℝ)*(1/(d : ℝ))=2/(d : ℝ) := by ring
  rw [he] at hb
  convert hb using 1
  simp only [nearbyHeightConstant,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  congr 3
  ring

end Laguerre.EffectiveCutoff
