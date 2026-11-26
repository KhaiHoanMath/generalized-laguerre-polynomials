import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime logarithms and close integers

These arguments isolate the scalar transcendence input used after the four-fiber
theorem. The product of the logarithmic heights in Matveev's bound is uniformly
subpolynomial in the product of the distinct primes. A finite product over the
small primes gives a constant independent of the number of terms.
-/

namespace Laguerre

open Finset Real UniqueFactorizationMonoid

/-- Prime-base special case of Matveev's bound (paper, Lemma 2.9). The second
constant there is `2^(6 t+20)`. The bases are distinct primes and the
coefficient norm is bounded by `B`. This definition is an external theorem
statement, and every use below takes a proof of it as an explicit argument. -/
def MatveevPrimeEstimate : Prop :=
  ∀ (P : Finset ℕ) (b : ℕ → ℤ) (B : ℝ), (∀ p ∈ P, p.Prime) → 1 ≤ B →
    (∀ p ∈ P, |(b p : ℝ)| ≤ B) →
    let Λ := ∑ p ∈ P, (b p : ℝ) * log p
    Λ ≠ 0 →
      -(2^20 * (∏ p ∈ P, (64:ℝ)*log p) * (1+log B)) < log |Λ|

/-- For fixed positive η the product of the individual logarithmic factors
costs at most a constant times the η-power of the radical, uniformly in k. -/
theorem prime_log_product_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ,
      (∏ p ∈ k.primeFactors, (64:ℝ)*log p) ≤ C*((radical k : ℕ) : ℝ)^η := by
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (128/η^2))
  let w : ℕ → ℝ := fun p => if p < K then 1+64*(K:ℝ) else 1
  have hw (p : ℕ) : 1 ≤ w p := by dsimp [w]; split <;> linarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨∏ p ∈ range K, w p, one_le_prod (fun p _ => hw p), ?_⟩
  intro k
  let P := k.primeFactors
  have hind (p : ℕ) (hp : p ∈ P) : (64:ℝ)*log p ≤ w p*(p:ℝ)^η := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hpp : 0 < (p:ℝ) := by linarith
    by_cases hpK : p < K
    · rw [show w p = 1+64*(K:ℝ) by simp [w,hpK]]
      have hlog := Real.log_le_sub_one_of_pos hpp
      have hcast : (p:ℝ) ≤ K := by exact_mod_cast hpK.le
      have hpow := Real.one_le_rpow hp1 hη.le
      exact le_trans (by linarith : (64:ℝ)*log p ≤ 1+64*(K:ℝ))
        (le_mul_of_one_le_right (by positivity) hpow)
    · rw [show w p = 1 by simp [w,hpK], one_mul]
      have hpK' : (K:ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt hpK
      have hlarge := (Real.lt_log_iff_exp_lt hpp).mpr (hK.trans_le hpK')
      have h128 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hlarge
      have hlog := Real.log_nonneg hp1
      have hexp := Real.pow_div_factorial_le_exp (x := log p*η)
        (mul_nonneg hlog hη.le) 2
      rw [Real.rpow_def_of_pos hpp]
      norm_num at hexp
      nlinarith [mul_nonneg hlog (sub_nonneg.mpr h128.le)]
  have hsubset : (∏ p ∈ P, w p) ≤ ∏ p ∈ range K, w p := by
    calc
      _ ≤ ∏ p ∈ P ∪ range K, w p := prod_le_prod_of_subset_of_one_le
        subset_union_left (fun p _ => (hw p).trans' zero_le_one) (fun p _ _ => hw p)
      _ = _ := (prod_subset subset_union_right (fun p _ hn => by
        have hn' : ¬p<K := by simpa only [mem_range] using hn
        simp [w,hn'])).symm
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ P, w p*(p:ℝ)^η := prod_le_prod
      (fun p hp => mul_nonneg (by norm_num) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))) hind
    _ = (∏ p ∈ P, w p)*(∏ p ∈ P, (p:ℝ))^η := by
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsubset
      (Real.rpow_nonneg (prod_nonneg (fun p _ => by positivity)) _)

private theorem log_nat_on_superset (k : ℕ) (P : Finset ℕ) (hk : k.primeFactors ⊆ P) :
    (∑ p ∈ P, (k.factorization p : ℝ)*log p) = log k := by
  rw [Real.log_nat_eq_sum_factorization]
  symm
  apply sum_subset hk
  intro p _ hp
  have h0 : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [h0]

private theorem factorization_log_bound {k p : ℕ} (hk : 0<k) (hp : p.Prime) :
    (k.factorization p:ℝ)*log 2 ≤ log k := by
  have hpow : 2^k.factorization p ≤ k :=
    (Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hk.ne')
  have hcast : (2:ℝ)^k.factorization p ≤ k := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hcast

/-- A nonzero logarithm of a ratio of nearby positive integers, written over
the prime support of their product. Includes the coefficient bound that feeds
the transcendence theorem. -/
theorem nearby_log_form {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    let P := (x*y).primeFactors
    let b := fun p => (y.factorization p:ℤ) - (x.factorization p:ℤ)
    (∑ p ∈ P, (b p : ℝ)*log p) = log ((y:ℝ)/x) ∧
    0 < log ((y:ℝ)/x) ∧ log ((y:ℝ)/x) ≤ ((y:ℝ)-x)/x ∧
    ∀ p ∈ P, |(b p : ℝ)| ≤ log y / log 2 := by
  dsimp only
  have hy : 0<y := hx.trans hxy
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hxy' : (x:ℝ)<y := by exact_mod_cast hxy
  have hlog2 : (0:ℝ)<log 2 := Real.log_pos (by norm_num)
  have hP := Nat.primeFactors_mul hx.ne' hy.ne'
  refine ⟨?_, Real.log_pos ((one_lt_div hx').mpr hxy'), ?_, ?_⟩
  · simp only [Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
    rw [hP, log_nat_on_superset _ _ subset_union_right, log_nat_on_superset _ _ subset_union_left,
      Real.log_div hy'.ne' hx'.ne']
  · calc
      _ ≤ (y:ℝ)/x-1 := Real.log_le_sub_one_of_pos (div_pos hy' hx')
      _ = _ := by field_simp
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hb1 := factorization_log_bound hx hp'
    have hb2 := factorization_log_bound hy hp'
    have hlogxy := Real.log_le_log hx' hxy'.le
    simp only [Int.cast_sub, Int.cast_natCast]
    rw [abs_le]
    constructor
    · have h := (le_div_iff₀ hlog2).mpr (hb1.trans hlogxy)
      linarith [Nat.cast_nonneg (α:=ℝ) (y.factorization p)]
    · have h := (le_div_iff₀ hlog2).mpr hb2
      linarith [Nat.cast_nonneg (α:=ℝ) (x.factorization p)]

/-- A uniform bound for close integers in terms of their radical. The only
external input is the scalar prime-logarithm inequality above. This slightly
weaker numerical bound than Lemma 2.10 suffices for every exponent in
Corollary 2.16, including polynomially growing denominators. -/
theorem nearby_height_of_matveev (hMat : MatveevPrimeEstimate) {η : ℝ} (hη : 0<η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x h : ℕ, 0<x → 0<h →
      log x ≤ 2*log h + 2 + D*((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
  obtain ⟨C,hC,hprod⟩ := prime_log_product_bound hη
  let K : ℝ := 2^20*C
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨8*K^2, by nlinarith [sq_nonneg (K-1)], ?_⟩
  intro x h hx hh
  let y : ℕ := x+h
  let r : ℝ := (radical (x*y) : ℕ)
  let L : ℝ := log x
  let B : ℝ := 1+2*log y
  let W : ℝ := K*r^η
  have hy : 0<y := by dsimp [y]; omega
  have hxy : x<y := by dsimp [y]; omega
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hH : 0 ≤ log h := Real.log_nonneg (by exact_mod_cast hh)
  have hY : 0 ≤ log y := Real.log_nonneg (by exact_mod_cast hy)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hW : 0 ≤ W := mul_nonneg (by linarith) (Real.rpow_nonneg hr _)
  have hBpos : 0<B := by linarith
  change L ≤ 2*log h+2+8*K^2*r^(2*η)
  have hW2 : 8*W^2 = 8*K^2*r^(2*η) := by
    rw [mul_comm 2 η, show η*2=η*(2:ℕ) by norm_num, Real.rpow_mul_natCast hr]
    dsimp [W]; ring
  rw [← hW2]
  by_cases hxle : x ≤ h
  · have hL : L ≤ log h := Real.log_le_log hx' (by exact_mod_cast hxle)
    nlinarith [sq_nonneg W]
  have hlog2 : (1:ℝ)/2 < log 2 := by
    have h0 := Real.lt_log_one_add_of_pos (x:=(1:ℝ)) (by norm_num)
    norm_num at h0 ⊢
    linarith
  obtain ⟨heq,hpos,hclose,hcoeff⟩ := nearby_log_form hx hxy
  let P := (x*y).primeFactors
  let b := fun p => (y.factorization p:ℤ)-(x.factorization p:ℤ)
  have hML := hMat P b B (fun p hp => Nat.prime_of_mem_primeFactors hp) hB
    (fun p hp => (hcoeff p hp).trans (by
      apply (div_le_iff₀ (by linarith : 0<log (2:ℝ))).mpr
      dsimp [B]
      nlinarith [mul_nonneg hY (show 0≤log (2:ℝ)-1/2 by linarith)]))
  change (∑ p ∈ P, (b p:ℝ)*log p) = _ at heq
  change (∑ p ∈ P, (b p:ℝ)*log p) ≠ 0 → _ at hML
  have h' := hML (heq ▸ hpos.ne')
  rw [heq, abs_of_pos hpos] at h'
  have hratio : ((y:ℝ)-x)/x = (h:ℝ)/x := by dsimp [y]; push_cast; ring
  rw [hratio] at hclose
  have hlog := Real.log_le_log hpos hclose
  rw [Real.log_div hh'.ne' hx'.ne'] at hlog
  have hrem : 0 ≤ 1+log B := by linarith [Real.log_nonneg hB]
  have hprod' : 2^20*(∏ p ∈ P, (64:ℝ)*log p) ≤ W := by
    dsimp [P,W,K,r]
    linarith [hprod (x*y)]
  have hpbd := mul_le_mul_of_nonneg_right hprod' hrem
  have hL : L < log h+W*(1+log B) := by dsimp only [L]; linarith
  have hy2 : (y:ℝ) ≤ 2*(x:ℝ) := by
    have hn : y ≤ 2*x := by dsimp [y]; omega
    exact_mod_cast hn
  have hlogy := Real.log_le_log hy' hy2
  rw [Real.log_mul (by norm_num) hx'.ne'] at hlogy
  have hlog2' : log (2:ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (x:=(2:ℝ)) (by norm_num)]
  have hBL : B ≤ 3+2*L := by dsimp [B,L]; linarith
  have hlogsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hBpos)
  rw [Real.log_sqrt hBpos.le] at hlogsqrt
  have hlogB : 1+log B ≤ 2*Real.sqrt B := by linarith
  have hupper := mul_le_mul_of_nonneg_left hlogB hW
  nlinarith [Real.sq_sqrt hBpos.le, sq_nonneg (4*W-Real.sqrt B)]

end Laguerre
