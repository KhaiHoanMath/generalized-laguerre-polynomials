import Laguerre.EffectivePrimeCounting
import Laguerre.SemiprimeWidthCounting

/-! Explicit reciprocal-prime and semiprime-width budgets conditional on
one numerical theta bound. All starting degrees are executable naturals. -/

namespace Laguerre.EffectiveCutoff
open Real Finset

/-- A finite real-variable form of the relative theta error. -/
theorem theta_error_le_thousandth_real {T : ℕ} {x : ℝ}
    (hθ : ThetaLogSquareBound T) (hx : 0<x) (hT : (T : ℝ)≤Real.log x)
    (h100 : 100≤Real.log x) :
    |Chebyshev.theta x-x|≤x/1000 := by
  apply (hθ x ((Real.le_log_iff_exp_le hx).mp hT)).trans
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ)<(Real.log x)^2)
    (by norm_num : (0 : ℝ)<1000)).mpr
  have hu : (5000 : ℝ)≤(Real.log x)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hu hx.le]

/-- Explicit denominator of the lower power used for a prescribed width density. -/
def semiprimeExponentDenominator (C : ℕ) : ℕ := 4*3^(32*C+10)

theorem semiprimeExponentDenominator_gt_four (C : ℕ) :
    4<semiprimeExponentDenominator C := by
  have hh := pow_le_pow_right' (by decide : 1≤(3 : ℕ))
    (show 1≤32*C+10 by omega)
  norm_num only [pow_one] at hh
  unfold semiprimeExponentDenominator
  omega

def semiprimeReciprocalCutoff (T C : ℕ) : ℕ :=
  3^(semiprimeExponentDenominator C*(max T 100+1))

/-- The smaller prime factors already carry reciprocal mass greater than
`16 C`, at an explicit lower exponent `1/d(C)`. -/
theorem semiprime_reciprocal_budget_explicit {T C n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : semiprimeReciprocalCutoff T C≤n) :
    (16 : ℝ)*(C : ℝ)<∑ p∈semiprimeWidthPrimes n
      (1/(semiprimeExponentDenominator C : ℝ)),(1 : ℝ)/p := by
  classical
  let d := semiprimeExponentDenominator C
  let a : ℝ := 1/(d : ℝ)
  let x : ℝ := (n : ℝ)^a
  let y : ℝ := (n : ℝ)^(1/4 : ℝ)
  have hd4 : 4<d := semiprimeExponentDenominator_gt_four C
  have hd : (0 : ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have ha : 0<a := by dsimp [a]; positivity
  have ha4 : a<1/4 := by
    apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ)<4)
    exact_mod_cast hd4
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlog := log_ge_of_three_pow hn
  change (d*(max T 100+1) : ℕ)≤Real.log n at hlog
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hlog
  have hq : ((max T 100 : ℕ) : ℝ)+1≤Real.log n/(d : ℝ) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have hxlog : Real.log x=Real.log n/(d : ℝ) := by
    dsimp only [x,a]
    rw [Real.log_rpow hnr]
    ring
  have hx100 : 100≤Real.log x := by
    have hm : (100 : ℝ)≤(max T 100 : ℕ) := by exact_mod_cast le_max_right T 100
    rw [hxlog]
    linarith
  have hxT : (T : ℝ)≤Real.log x := by
    have hm : (T : ℝ)≤(max T 100 : ℕ) := by exact_mod_cast le_max_left T 100
    rw [hxlog]
    linarith
  have hx0 : 0<x := Real.rpow_pos_of_pos hnr a
  have hx : 1<x := by
    have hh := Real.one_lt_exp_iff.mpr (show 0<Real.log x by linarith)
    simpa only [Real.exp_log hx0] using hh
  have hln : 0<Real.log (n : ℝ) := by
    have hq0 : 0<Real.log n/(d : ℝ) := by rw [←hxlog]; linarith
    exact (div_pos_iff_of_pos_right hd).mp hq0
  have hn1 : (1 : ℝ)<n := by
    have hh := Real.one_lt_exp_iff.mpr hln
    simpa only [Real.exp_log hnr] using hh
  have hxy : x≤y := Real.rpow_le_rpow_of_exponent_le hn1.le ha4.le
  have htheta : ∀ z∈Set.Icc x y,(99/100 : ℝ)*z≤Chebyshev.theta z := by
    intro z hz
    have hz0 : 0<z := hx0.trans_le hz.1
    have hzlog := Real.log_le_log hx0 hz.1
    have hh := (abs_le.mp (theta_error_le_thousandth_real hθ hz0
      (hxT.trans hzlog) (hx100.trans hzlog))).1
    linarith
  have hleft : Chebyshev.theta x≤2*x := by
    have hh := (abs_le.mp (theta_error_le_thousandth_real hθ hx0 hxT hx100)).2
    linarith
  have hsum := prime_reciprocal_interval_lower hx hxy htheta hleft
  have hlogs : Real.log (Real.log y)-Real.log (Real.log x)=
      (32*(C : ℝ)+10)*Real.log 3 := by
    have hlogy : Real.log y=(1/4 : ℝ)*Real.log n := Real.log_rpow hnr _
    have hlogx : Real.log x=a*Real.log n := Real.log_rpow hnr _
    rw [hlogy,hlogx,Real.log_mul (by norm_num : (1/4 : ℝ)≠0) hln.ne',
      Real.log_mul ha.ne' hln.ne']
    have halog : Real.log a = -Real.log (d : ℝ) := by
      change Real.log (1/(d : ℝ))= -Real.log (d : ℝ)
      rw [Real.log_div (by norm_num) hd.ne',Real.log_one,zero_sub]
    have hdlog : Real.log (d : ℝ)=Real.log 4+(32*(C : ℝ)+10)*Real.log 3 := by
      change Real.log ((4*3^(32*C+10) : ℕ) : ℝ)=_
      push_cast
      rw [Real.log_mul (by norm_num : (4 : ℝ)≠0) (by positivity),Real.log_pow]
      push_cast
      ring
    rw [halog,hdlog]
    have hquarter : Real.log (1/4 : ℝ)= -Real.log 4 := by
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    rw [hquarter]
    ring
  rw [hlogs] at hsum
  have hlog3 : (1 : ℝ)≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hmass : 32*(C : ℝ)+10≤(32*(C : ℝ)+10)*Real.log 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog3
      (show 0≤32*(C : ℝ)+10 by positivity)]
  have herr : 2/Real.log x≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hstrict : 16*(C : ℝ)<
      (99/100 : ℝ)*((32*(C : ℝ)+10)*Real.log 3)-2/Real.log x := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) C]
  have hset : (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime=semiprimeWidthPrimes n a := by
    ext p
    simp only [mem_filter,mem_Ioc,semiprimeWidthPrimes,Nat.mem_primesLE,
      Nat.floor_lt hx0.le]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨hu,hp⟩,hl⟩
    · rintro ⟨⟨hu,hp⟩,hl⟩
      exact ⟨⟨hl,hu⟩,hp⟩
  rw [hset] at hsum
  exact hstrict.trans_le hsum

def semiprimePartnerCutoff (T : ℕ) : ℕ :=
  (4*(thetaRelativeCutoff T+101))^4

/-- Uniform partner counts and strict ordering of the two prime factors. -/
theorem semiprimePartnerPrimes_count_explicit {T n : ℕ}
    (hθ : ThetaLogSquareBound T) (hncut : semiprimePartnerCutoff T≤n) :
    ∀ q : ℕ,q.Prime→(q : ℝ)≤(n : ℝ)^(1/4 : ℝ)→
      (n : ℝ)/(q : ℝ)/(16*Real.log n)≤(semiprimePartnerPrimes n q).card ∧
        (∀ p∈semiprimePartnerPrimes n q,q<p) := by
  let Y : ℝ := (thetaRelativeCutoff T : ℝ)+100
  let A : ℕ := 4*(thetaRelativeCutoff T+101)
  let t : ℝ := (n : ℝ)^(1/4 : ℝ)
  have hY : 100≤Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α:=ℝ) (thetaRelativeCutoff T)]
  have hYX : (thetaRelativeCutoff T : ℝ)≤Y := by dsimp [Y]; linarith
  have hA : (A : ℝ)=4*(Y+1) := by dsimp only [A,Y]; push_cast; ring
  have hn : 2≤n := by
    have hA2 : 2≤A := by dsimp [A]; omega
    have hA4 : 16≤A^4 := by simpa using pow_le_pow_left' hA2 4
    change A^4≤n at hncut
    omega
  have ht0 : 0≤t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ht4 : t^4=(n : ℝ) := by
    dsimp [t]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have ht : 4*(Y+1)≤t := by
    have hbound : (A : ℝ)^4≤n := by exact_mod_cast hncut
    rw [hA] at hbound
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh ht0 (by decide : (4 : ℕ)≠0)
    linarith
  have ht100 : 100≤t := by linarith
  have ht2 : t^2≤t^4 := pow_le_pow_right₀ (by linarith : 1≤t) (by decide)
  intro q hq hqt
  change (q : ℝ)≤t at hqt
  have hqR : (0 : ℝ)<q := by exact_mod_cast hq.pos
  have hsize : 100*q≤n := by
    have h := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ)≤100)
    have htbig : 100*t≤t^2 := by nlinarith
    rw [ht4] at ht2
    exact_mod_cast h.trans (htbig.trans ht2)
  have hquot : Y≤((n/(4*q) : ℕ) : ℝ) := by
    have hfloor := Nat.lt_mul_div_succ n (by have := hq.pos; omega : 0<4*q)
    have hfloorR : (n : ℝ)<4*(q : ℝ)*(((n/(4*q) : ℕ) : ℝ)+1) := by exact_mod_cast hfloor
    have hbound : 4*(q : ℝ)*(Y+1)≤(n : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right hqt (by linarith : 0≤4*(Y+1))
      have h₂ : 4*t*(Y+1)≤t^2 := by nlinarith
      nlinarith only [h₁,h₂,ht2,ht4]
    nlinarith
  have hquot2 : Y≤((n/(2*q) : ℕ) : ℝ) := by
    have hdiv : n/(4*q)≤n/(2*q) := by apply Nat.div_le_div_left <;> have := hq.pos <;> omega
    exact hquot.trans (by exact_mod_cast hdiv)
  have hsmallcut : thetaRelativeCutoff T≤n/(4*q) := by exact_mod_cast hYX.trans hquot
  have hlargecut : thetaRelativeCutoff T≤n/(2*q) := by exact_mod_cast hYX.trans hquot2
  have hsmall := (theta_error_le_thousandth hθ hsmallcut).2
  have hlarge := (theta_error_le_thousandth hθ hlargecut).2
  refine ⟨semiprimePartnerPrimes_card_lower (by omega) hq.pos hsize ?_ ?_,?_⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) (n/(4*q))]
  · linarith [Nat.cast_nonneg (α:=ℝ) (n/(2*q))]
  · intro p hp
    have h := mem_semiprimePartnerPrimes hq.pos |>.mp hp
    have hq2 : 4*(q : ℝ)^2<(n : ℝ) := by
      have hsq := pow_le_pow_left₀ hqR.le hqt 2
      have htstrong : 4*t^2<t^4 := by nlinarith [sq_nonneg (t^2-4)]
      nlinarith only [hsq,htstrong,ht4]
    have hq2N : 4*q^2<n := by exact_mod_cast hq2
    by_contra! hqp
    have hprod : 4*q*p≤4*q^2 := by nlinarith
    omega

def semiprimeWidthCutoff (T C k : ℕ) : ℕ :=
  max (semiprimeReciprocalCutoff T C)
    (max (semiprimePartnerCutoff T) (logPowerThreshold 1 k (semiprimeExponentDenominator C)))

/-- Explicitly many proper widths, all coprime to every positive exponent
below a specified fixed logarithmic power. -/
theorem many_semiprime_coprime_widths_explicit {T C k n : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : semiprimeWidthCutoff T C k≤n) :
    ∃ W : Finset ℕ,(∀ w∈W,2≤w ∧ w<n) ∧
      (C : ℝ)*(n : ℝ)/Real.log n≤W.card ∧
      (∀ E : ℕ,(E : ℝ)≤(Real.log n)^k→
        ∀ w∈W,∀ e : ℕ,0<e→e≤E→Nat.Coprime w e) := by
  let d := semiprimeExponentDenominator C
  let a : ℝ := 1/(d : ℝ)
  have hrecip := (le_max_left _ _).trans hn
  have hrest := (le_max_right _ _).trans hn
  have hpartnercut := (le_max_left _ _).trans hrest
  have hlogcut := (le_max_right _ _).trans hrest
  have hbudget := semiprime_reciprocal_budget_explicit hθ hrecip
  have hpartner := semiprimePartnerPrimes_count_explicit hθ hpartnercut
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hrecip
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlogn := log_ge_of_three_pow hrecip
  have hln : 0<Real.log (n : ℝ) := by
    have hpos : 0<semiprimeExponentDenominator C*(max T 100+1) :=
      Nat.mul_pos (by have := semiprimeExponentDenominator_gt_four C; omega) (by omega)
    exact (by exact_mod_cast hpos : (0 : ℝ)<(semiprimeExponentDenominator C*(max T 100+1) : ℕ)).trans_le hlogn
  have hcount (q : ℕ) (hq : q∈semiprimeWidthPrimes n a) :=
    hpartner q (mem_semiprimeWidthPrimes.mp hq).1 (mem_semiprimeWidthPrimes.mp hq).2.2
  have hlarge := fun q hq => (hcount q hq).2
  refine ⟨semiprimeWidths n a,semiprimeWidths_proper,?_,?_⟩
  · have hsum := sum_le_sum (fun q hq => (hcount q hq).1)
    have heq : (∑ q∈semiprimeWidthPrimes n a,(n : ℝ)/(q : ℝ)/(16*Real.log n))=
        (n : ℝ)/(16*Real.log n)*(∑ q∈semiprimeWidthPrimes n a,(1 : ℝ)/q) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring
    rw [heq,←Nat.cast_sum,←semiprimeWidths_card hlarge] at hsum
    have hmul := mul_lt_mul_of_pos_left hbudget
      (div_pos hnr (by positivity : 0<16*Real.log n))
    have he : (n : ℝ)/(16*Real.log n)*(16*(C : ℝ))=(C : ℝ)*(n : ℝ)/Real.log n := by ring
    rw [he] at hmul
    exact hmul.le.trans hsum
  · have hslow := constant_log_pow_lt_rpow_of_threshold 1 k d n
      (by have := semiprimeExponentDenominator_gt_four C; omega) hlogcut
    norm_num only [Nat.cast_one,one_mul] at hslow
    intro E hE
    exact semiprimeWidths_coprime (a:=a) (hE.trans hslow.le) hlarge

end Laguerre.EffectiveCutoff
