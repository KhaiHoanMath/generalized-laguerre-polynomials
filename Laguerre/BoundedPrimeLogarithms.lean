import BakerWustholz.RationalEight
import Laguerre.LogarithmicForms
import Laguerre.PrimeRankConstants

/-!
# Bounded-rank prime logarithms

The complete Baker–Wüstholz theorem supplies an unconditional lower bound
at every prescribed finite rank. The coefficient depends on that rank;
this file does not assert the varying-rank Matveev estimate.
-/

noncomputable section
namespace LaguerreBWRational
open Finset Real
open scoped BigOperators

/-- The rational logarithmic lower bound, with an explicit coefficient
for any fixed rank. No transcendence estimate is an argument. -/
theorem bounded_rank_rational_logarithm_lower_bound_fin (R : ℕ)
    {n : ℕ} (hnR : n≤R) (a b : Fin n → ℕ) (c : Fin n → ℤ)
    (A : Fin n → ℝ) (B : ℝ)
    (ha : ∀i,0<a i) (hb : ∀i,0<b i)
    (hA : ∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i)
    (hB : 1≤B) (hc : ∀i,|(c i:ℝ)|≤B)
    (hne : (∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)))≠0) :
    -(boundedRankBWConstant R * (∏i,A i) * (1+Real.log B)) <
      Real.log |∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))| := by
  have hn : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    subst n
    simp at hne
  let α : Fin n → ℚ := fun i=>(a i:ℚ)/b i
  let N := max 2 ⌈B⌉₊
  obtain ⟨hN2,hNB,hlogN⟩ := coefficient_bound_rounding hB
  have hα (i) : α i≠0 := div_ne_zero
    (by exact_mod_cast (ha i).ne') (by exact_mod_cast (hb i).ne')
  have hNc (i) : (c i).natAbs≤N := by
    have hh : ((c i).natAbs:ℝ)≤(N:ℝ) := by
      have he : ((c i).natAbs:ℝ)=|(c i:ℝ)| := by
        simpa only [Int.cast_natCast,Int.cast_abs] using
          congrArg (fun z : ℤ=>(z:ℝ)) (Int.natCast_natAbs (c i))
      rw [he]
      exact (hc i).trans hNB
    exact_mod_cast hh
  have hΛ : (∑i,(c i:ℂ)*Complex.log (α i:ℂ))=
      ((∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)):ℝ):ℂ) := by
    simp only [α,complex_log_rat_div (ha _) (hb _)]
    push_cast
    rfl
  have hΛne : (∑i,(c i:ℂ)*Complex.log (α i:ℂ))≠0 := by
    rw [hΛ]
    exact Complex.ofReal_ne_zero.mpr hne
  have hform := literalRationalBakerWustholz hn α hα c N hN2 hNc hΛne
  rw [hΛ,Complex.norm_real,Real.norm_eq_abs] at hform
  have hmod0 (i) : 0≤rationalModifiedHeight (α i) := by
    exact (by norm_num : (0:ℝ)≤1).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hmod (i) : rationalModifiedHeight (α i)≤2*A i :=
    modified_height_rat_div_le (ha i) (hb i) (hA i).1 (hA i).2.1 (hA i).2.2
  have hprod : (∏i,rationalModifiedHeight (α i))≤(2:ℝ)^R*(∏i,A i) := by
    calc
      _ ≤ ∏i,2*A i := Finset.prod_le_prod (fun i _=>hmod0 i) (fun i _=>hmod i)
      _ = (2:ℝ)^n*(∏i,A i) := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ (2:ℝ)^R*(∏i,A i) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hnR)
        (Finset.prod_nonneg (fun i _=>by linarith [(hA i).2.2]))
  let S : ℝ := ∑k∈Finset.range (R+1),|rationalBWConstant k|
  have hS0 : 0≤S := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hC : rationalBWConstant n≤S := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _=>abs_nonneg (rationalBWConstant i))
      (Finset.mem_range.mpr (by omega)))
  have hA0 : 0 < ∏i,A i := Finset.prod_pos (fun i _=>by linarith [(hA i).2.2])
  have hlogB : 0 < 1+Real.log B := by linarith [Real.log_nonneg hB]
  have hlogN0 : 0≤max (Real.log N) 1 := (by norm_num : (0:ℝ)≤1).trans (le_max_right ..)
  have hprod0 : 0≤∏i,rationalModifiedHeight (α i) := Finset.prod_nonneg (fun i _=>hmod0 i)
  have hbound : rationalBWConstant n * max (Real.log N) 1 *
      (∏i,rationalModifiedHeight (α i)) ≤
      S*(1+Real.log B)*((2:ℝ)^R*(∏i,A i)) := by
    exact mul_le_mul
      (mul_le_mul hC hlogN hlogN0 hS0) hprod hprod0
      (mul_nonneg hS0 hlogB.le)
  have hstrict : S*(1+Real.log B)*((2:ℝ)^R*(∏i,A i)) <
      boundedRankBWConstant R*(∏i,A i)*(1+Real.log B) := by
    unfold boundedRankBWConstant
    change S*(1+Real.log B)*((2:ℝ)^R*(∏i,A i)) <
      (2:ℝ)^R*(1+S)*(∏i,A i)*(1+Real.log B)
    nlinarith only [mul_pos (show (0:ℝ)<2^R by positivity) (mul_pos hA0 hlogB)]
  exact (neg_lt_neg (hbound.trans_lt hstrict)).trans_le hform

/-- The same fixed-rank bound indexed by any finite type. -/
theorem bounded_rank_rational_logarithm_lower_bound (R : ℕ)
    {ι : Type} [Fintype ι] (ht : Fintype.card ι≤R)
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀i,0<a i) (hb : ∀i,0<b i)
    (hA : ∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i)
    (hB : 1≤B) (hc : ∀i,|(c i:ℝ)|≤B)
    (hne : (∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)))≠0) :
    -(boundedRankBWConstant R * (∏i,A i) * (1+Real.log B)) <
      Real.log |∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))| := by
  let e := (Fintype.equivFin ι).symm
  have hsum : (∑i,(c (e i):ℝ)*(Real.log (a (e i))-Real.log (b (e i))))=
      ∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i)) :=
    e.sum_comp (fun i=>(c i:ℝ)*(Real.log (a i)-Real.log (b i)))
  have hprod : (∏i,A (e i))=∏i,A i := e.prod_comp A
  have h := bounded_rank_rational_logarithm_lower_bound_fin R ht
    (fun i=>a (e i)) (fun i=>b (e i)) (fun i=>c (e i)) (fun i=>A (e i)) B
    (fun i=>ha (e i)) (fun i=>hb (e i)) (fun i=>hA (e i)) hB (fun i=>hc (e i))
    (by rw [hsum]; exact hne)
  rwa [hsum,hprod] at h

end LaguerreBWRational

namespace Laguerre
open Finset Real UniqueFactorizationMonoid
open scoped BigOperators

/-- The prime specialization of the proved Baker–Wüstholz theorem, uniform
in the prime bases and the coefficients at every prescribed rank. -/
theorem bounded_rank_prime_logarithm_lower_bound (R : ℕ)
    (P : Finset ℕ) (b : ℕ → ℤ) (B : ℝ)
    (hcard : P.card ≤ R) (hP : ∀ p ∈ P, p.Prime) (hB : 1 ≤ B)
    (hb : ∀ p ∈ P, |(b p : ℝ)| ≤ B)
    (hne : (∑ p ∈ P, (b p : ℝ) * log p) ≠ 0) :
    -(LaguerreBWRational.boundedRankBWConstant R *
      (∏ p ∈ P, (64:ℝ) * log p) * (1+log B)) <
      log |∑ p ∈ P, (b p : ℝ) * log p| := by
  have hlog2 : (1:ℝ)/2 < log 2 := by
    have h := Real.lt_log_one_add_of_pos (x:=(1:ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlog (p : P) : (1:ℝ)/2 < log (p.val:ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num)
      (by exact_mod_cast (hP p.val p.property).two_le))
  have hsum := Finset.sum_coe_sort P (fun p => (b p:ℝ)*log p)
  have hprod := Finset.prod_coe_sort P (fun p => (64:ℝ)*log p)
  have h := LaguerreBWRational.bounded_rank_rational_logarithm_lower_bound R
    (ι := P) (by simpa only [Fintype.card_coe] using hcard)
    (fun p => p.val) (fun _ => 1) (fun p => b p.val)
    (fun p => (64:ℝ) * log p.val) B
    (fun p => (hP p.val p.property).pos) (fun _ => by decide)
    (fun p => by
      have hp := hlog p
      simp only [Nat.cast_one, Real.log_one]
      exact ⟨by linarith, by linarith, by linarith⟩)
    hB (fun p => hb p.val p.property) (by
      simpa only [Nat.cast_one,Real.log_one,sub_zero,hsum] using hne)
  simpa only [Nat.cast_one,Real.log_one,sub_zero,hsum,hprod] using h

/-- An exact unconditional bound for the height of two nearby positive
integers, displaying the actual Baker–Wüstholz rank coefficient and the
product of prime logarithms. -/
theorem nearby_height_baker_wustholz (R x h : ℕ) (hx : 0<x) (hh : 0<h)
    (hRank : (x*(x+h)).primeFactors.card≤R) :
    log x ≤ 2*log h+2 + 8*(LaguerreBWRational.boundedRankBWConstant R *
      (∏ p ∈ (x*(x+h)).primeFactors, (64:ℝ)*log p))^2 := by
  let y : ℕ := x+h
  let L : ℝ := log x
  let B : ℝ := 1+2*log y
  let W : ℝ := LaguerreBWRational.boundedRankBWConstant R *
    (∏ p ∈ (x*y).primeFactors, (64:ℝ)*log p)
  have hy : 0<y := by dsimp [y]; omega
  have hxy : x<y := by dsimp [y]; omega
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hH : 0 ≤ log h := Real.log_nonneg (by exact_mod_cast hh)
  have hY : 0 ≤ log y := Real.log_nonneg (by exact_mod_cast hy)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hW : 0 ≤ W := by
    apply mul_nonneg (le_trans zero_le_one
      (LaguerreBWRational.boundedRankBWConstant_one_le R))
    exact Finset.prod_nonneg (fun p hp => mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
  have hBpos : 0<B := by linarith
  change L ≤ 2*log h+2+8*W^2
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
  have hML := bounded_rank_prime_logarithm_lower_bound R P b B hRank (fun p hp => Nat.prime_of_mem_primeFactors hp) hB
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
  have hL : L < log h+W*(1+log B) := by
    change -(W*(1+log B)) < log (log ((y:ℝ)/x)) at h'
    dsimp only [L]
    linarith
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


/-- The constant is uniform in the rank as well as the primes: all
rank dependence is displayed in the squared Baker–Wüstholz coefficient. -/
theorem nearby_height_of_bounded_prime_rank_uniform {η : ℝ} (hη : 0<η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ R x h : ℕ, 0<x → 0<h →
      (x*(x+h)).primeFactors.card ≤ R →
      log x ≤ 2*log h + 2 + D*(LaguerreBWRational.boundedRankBWConstant R)^2*
        ((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
  obtain ⟨C,hC,hprod⟩ := prime_log_product_bound hη
  refine ⟨8*C^2, by nlinarith [sq_nonneg (C-1)], ?_⟩
  intro R x h hx hh hRank
  let r : ℝ := (radical (x*(x+h)) : ℕ)
  have hr : 0≤r := by dsimp [r]; positivity
  have hc : 0≤LaguerreBWRational.boundedRankBWConstant R :=
    le_trans zero_le_one (LaguerreBWRational.boundedRankBWConstant_one_le R)
  have hprod0 : 0≤∏ p ∈ (x*(x+h)).primeFactors, (64:ℝ)*log p :=
    Finset.prod_nonneg (fun p hp => mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
  have hbound := mul_le_mul_of_nonneg_left (hprod (x*(x+h))) hc
  have hsq := pow_le_pow_left₀ (mul_nonneg hc hprod0) hbound 2
  have heq : 8*(LaguerreBWRational.boundedRankBWConstant R*(C*r^η))^2 =
      (8*C^2)*(LaguerreBWRational.boundedRankBWConstant R)^2*r^(2*η) := by
    rw [mul_comm 2 η, show η*2=η*(2:ℕ) by norm_num,Real.rpow_mul_natCast hr]
    ring
  have hhgt := nearby_height_baker_wustholz R x h hx hh hRank
  change log x ≤ 2*log h+2+(8*C^2)*(LaguerreBWRational.boundedRankBWConstant R)^2*r^(2*η)
  rw [←heq]
  nlinarith

/-- A fixed-rank specialization of the preceding uniform formula. -/
theorem nearby_height_of_bounded_prime_rank (R : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x h : ℕ, 0<x → 0<h →
      (x*(x+h)).primeFactors.card ≤ R →
      log x ≤ 2*log h + 2 + D*((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
  obtain ⟨D,hD,hheight⟩ := nearby_height_of_bounded_prime_rank_uniform hη
  refine ⟨D*(LaguerreBWRational.boundedRankBWConstant R)^2, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (LaguerreBWRational.boundedRankBWConstant_one_le R))
  · exact hheight R

end Laguerre
