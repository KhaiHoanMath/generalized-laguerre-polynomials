import Laguerre.SlabTorusParameters

/-!
# Explicit initial scales for scalar prime logarithms

The pure torus auxiliary polynomial uses an integer node radius `X0` and an
integer support scale `L`. We choose them by two ceilings and verify their
logarithmic margins without assuming the product of prime logarithms is at
least one. The final product bound has an absolute exponential dependence on
the rank and the fourth power of the input logarithmic budget.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

/-- The scalar coefficient and prime-height logarithmic budget. -/
def primeHeightBudget {r : ℕ} (p : Fin r → ℕ) (B : ℝ) : ℝ :=
  1+Real.log B+∑ i,Real.log (p i)

def primeHeightProduct {r : ℕ} (p : Fin r → ℕ) : ℝ :=
  ∏ i,Real.log (p i)

/-- A fixed margin depending only on the chosen absolute exponential base. -/
def initialScaleRoot (a : ℝ) : ℝ := 1000*(1+Real.log a)

/-- This derivative scale also covers recentered hyperplane eigenvalues. -/
def initialDerivativeScale (B L : ℝ) : ℝ := max 1 (4*B*L/Real.log 2)

theorem prime_log_ge_half (p : ℕ) (hp : p.Prime) : (1 : ℝ)/2≤Real.log p := by
  have hhalf : (1 : ℝ)/2<Real.log 2 := by
    have hh := Real.lt_log_one_add_of_pos (x:=(1 : ℝ)) (by norm_num)
    norm_num at hh
    linarith
  exact hhalf.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))

theorem primeHeightBudget_ge_one {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {B : ℝ} (hB : 1≤B) : 1≤primeHeightBudget p B := by
  have hlogB := Real.log_nonneg hB
  have hs : 0≤∑ i,Real.log (p i) := sum_nonneg (fun i _ => by linarith [prime_log_ge_half _ (hp i)])
  unfold primeHeightBudget
  linarith

theorem primeHeightProduct_pos {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) :
    0<primeHeightProduct p := prod_pos (fun i _ => by linarith [prime_log_ge_half _ (hp i)])

theorem rank_le_two_primeHeightBudget {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {B : ℝ} (hB : 1≤B) : (r : ℝ)≤2*primeHeightBudget p B := by
  have hs := sum_le_sum (s:=univ) (fun i _ => prime_log_ge_half _ (hp i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hlogB := Real.log_nonneg hB
  unfold primeHeightBudget
  linarith

theorem log_primeHeightProduct_le_budget {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i,(p i).Prime) {B : ℝ} (hB : 1≤B) :
    Real.log (primeHeightProduct p)≤primeHeightBudget p B := by
  have hpos (i) : 0<Real.log (p i) := by linarith [prime_log_ge_half _ (hp i)]
  have hlog (i) : Real.log (Real.log (p i))≤Real.log (p i) := by
    have hh := Real.log_le_sub_one_of_pos (hpos i)
    linarith
  have hs := sum_le_sum (s:=univ) (fun i _ => hlog i)
  have hB0 := Real.log_nonneg hB
  unfold primeHeightProduct primeHeightBudget
  rw [Real.log_prod (fun i _ => (hpos i).ne')]
  linarith

theorem exponential_primeHeightProduct_ge_one {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i,(p i).Prime) {a : ℝ} (ha : 2≤a) :
    1≤a^r*primeHeightProduct p := by
  have hterm (i : Fin r) : 1≤a*Real.log (p i) := by
    have hh := mul_le_mul ha (prime_log_ge_half _ (hp i)) (by norm_num : (0 : ℝ)≤1/2)
      (show 0≤a by linarith)
    norm_num at hh
    exact hh
  have hh := one_le_prod (s:=univ) (fun i _ => hterm i)
  simpa only [primeHeightProduct,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hh

/-- The same initial radius bounds the logarithm of the projected derivative
weight, independently of the number of primes. -/
theorem log_projection_weight_le_initial_radius {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) {B a X0 : ℝ}
    (hB : 1≤B) (ha : 2≤a)
    (hX0 : (initialScaleRoot a)^2*(primeHeightBudget p B)^2≤X0) :
    Real.log (1+∑ i,Real.log (p i))≤X0 := by
  have hH := primeHeightBudget_ge_one p hp hB
  have hs : 0≤∑ i,Real.log (p i) := sum_nonneg (fun i _=>by
    linarith [prime_log_ge_half _ (hp i)])
  have hlogB := Real.log_nonneg hB
  have hR : 1 ≤ initialScaleRoot a := by
    have hloga := Real.log_nonneg (show 1≤a by linarith)
    dsimp [initialScaleRoot]
    linarith
  have hR2 : 1≤(initialScaleRoot a)^2 := one_le_pow₀ hR
  have hH2 : primeHeightBudget p B≤(primeHeightBudget p B)^2 := by
    nlinarith only [hH]
  have hmul := mul_le_mul_of_nonneg_right hR2 (sq_nonneg (primeHeightBudget p B))
  have hlog := Real.log_le_sub_one_of_pos (show 0<1+∑ i,Real.log (p i) by linarith)
  have hsum : (∑ i,Real.log (p i))≤primeHeightBudget p B := by
    dsimp [primeHeightBudget]
    linarith
  nlinarith only [hlog,hsum,hH2,hmul,hX0]

/-- Concrete initial integer scales satisfy every small-log and dimension
margin needed by the pure-torus construction. Their product has absolute
exponential rank dependence and only the fourth power of the input budget. -/
theorem exists_slab_initial_parameters {r : ℕ} (hr : 1≤r)
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) {B a : ℝ} (hB : 1≤B) (ha : 2≤a) :
    let H := primeHeightBudget p B
    let Ω := primeHeightProduct p
    let R := initialScaleRoot a
    ∃ X0 L : ℕ,1≤X0 ∧ 1≤L ∧
      R^2*H^2≤(X0 : ℝ) ∧ (X0 : ℝ)≤2*R^2*H^2 ∧
      a^r*Ω*(X0 : ℝ)≤L ∧ (L : ℝ)≤4*a^r*Ω*R^2*H^2 ∧
      Real.log (initialDerivativeScale B L)≤(X0 : ℝ)/100 ∧
      Real.log (2*(L : ℝ)+1)≤(X0 : ℝ)/100 ∧
      (L : ℝ)*X0≤(8*a*R^4)^r*Ω*H^4 := by
  let H := primeHeightBudget p B
  let Ω := primeHeightProduct p
  let R := initialScaleRoot a
  let Y := a^r*Ω
  have hH1 : 1≤H := primeHeightBudget_ge_one p hp hB
  have hH : 0<H := by linarith
  have hΩ : 0<Ω := primeHeightProduct_pos p hp
  have ha1 : 1≤a := by linarith
  have ha0 : 0<a := by linarith
  have hloga : 0≤Real.log a := Real.log_nonneg ha1
  have hR1000 : 1000≤R := by dsimp [R,initialScaleRoot]; linarith
  have hR1 : 1≤R := by linarith
  have hR : 0<R := by linarith
  have hY1 : 1≤Y := exponential_primeHeightProduct_ge_one p hp ha
  have hY : 0<Y := by linarith
  have hBpos : 0<B := by linarith
  have hlogB : Real.log B≤H := by
    have hs : 0≤∑ i,Real.log (p i) := sum_nonneg (fun i _ => by linarith [prime_log_ge_half _ (hp i)])
    dsimp [H,primeHeightBudget]
    linarith
  have hlogY : Real.log Y≤(2*Real.log a+1)*H := by
    have hlogΩ : Real.log Ω≤H := log_primeHeightProduct_le_budget p hp hB
    have hrH : (r : ℝ)≤2*H := rank_le_two_primeHeightBudget p hp hB
    have hm := mul_le_mul_of_nonneg_right hrH hloga
    dsimp only [Y]
    rw [Real.log_mul (pow_pos ha0 _).ne' hΩ.ne',Real.log_pow]
    nlinarith only [hlogΩ,hm]
  let X0 : ℕ := ⌈R^2*H^2⌉₊
  have hxlo : R^2*H^2≤(X0 : ℝ) := Nat.le_ceil _
  have hxbase : 1≤R^2*H^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (one_le_pow₀ hH1)
  have hx1 : (1 : ℝ)≤X0 := hxbase.trans hxlo
  have hxN : 1≤X0 := by exact_mod_cast hx1
  have hxpos : (0 : ℝ)<X0 := by linarith
  have hxceil : (X0 : ℝ)<R^2*H^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hxhi : (X0 : ℝ)≤2*R^2*H^2 := by nlinarith only [hxceil,hxbase]
  let L : ℕ := ⌈Y*(X0 : ℝ)⌉₊
  have hLlo : Y*(X0 : ℝ)≤L := Nat.le_ceil _
  have hLbase : 1≤Y*(X0 : ℝ) := one_le_mul_of_one_le_of_one_le hY1 hx1
  have hL1 : (1 : ℝ)≤L := hLbase.trans hLlo
  have hLN : 1≤L := by exact_mod_cast hL1
  have hLpos : (0 : ℝ)<L := by linarith
  have hLceil : (L : ℝ)<Y*(X0 : ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hLtwo : (L : ℝ)≤2*Y*(X0 : ℝ) := by nlinarith only [hLceil,hLbase]
  have hLhi : (L : ℝ)≤4*Y*R^2*H^2 := by
    have hm := mul_le_mul_of_nonneg_left hxhi (show 0≤2*Y by positivity)
    nlinarith only [hLtwo,hm]
  have hlog2 : Real.log (2 : ℝ)≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hlogX : Real.log (X0 : ℝ)≤4*R*H := by
    have hxlog := Real.log_le_log hxpos hxhi
    rw [Real.log_mul (by positivity) (pow_pos hH _).ne',
      Real.log_mul (by norm_num) (pow_pos hR _).ne',Real.log_pow,Real.log_pow] at hxlog
    have hRlog := Real.log_le_sub_one_of_pos hR
    have hHlog := Real.log_le_sub_one_of_pos hH
    have hRH_R := le_mul_of_one_le_right hR.le hH1
    have hRH_H := le_mul_of_one_le_left hH.le hR1
    norm_num only [Nat.cast_ofNat] at hxlog
    nlinarith only [hxlog,hRlog,hHlog,hlog2,hRH_R,hRH_H]
  have hlogL : Real.log (L : ℝ)≤5*R*H := by
    have hllog := Real.log_le_log hLpos hLtwo
    rw [Real.log_mul (by positivity) hxpos.ne',Real.log_mul (by norm_num) hY.ne'] at hllog
    have hscale : 2*Real.log a+2≤R := by dsimp [R,initialScaleRoot]; linarith
    have hm := mul_le_mul_of_nonneg_right hscale hH.le
    nlinarith only [hllog,hlog2,hlogY,hlogX,hm,hH1]
  have hRH1000 : 1000≤R*H := by
    have hm := mul_le_mul_of_nonneg_left hH1 hR.le
    nlinarith only [hm,hR1000]
  have hsmall : 6*R*H≤(X0 : ℝ)/100 := by
    have hm := mul_le_mul_of_nonneg_right hRH1000 (mul_pos hR hH).le
    nlinarith only [hm,hxlo,hRH1000]
  have hGbound : initialDerivativeScale B L≤8*B*(L : ℝ) := by
    have hloghalf : (1 : ℝ)/2≤Real.log 2 := prime_log_ge_half 2 Nat.prime_two
    have hlogpos : 0<Real.log 2 := Real.log_pos (by norm_num)
    unfold initialDerivativeScale
    apply max_le
    · have hm := one_le_mul_of_one_le_of_one_le hB hL1
      nlinarith only [hm]
    · apply (div_le_iff₀ hlogpos).mpr
      have hm := mul_le_mul_of_nonneg_left hloghalf (show 0≤8*B*(L : ℝ) by positivity)
      nlinarith only [hm]
  have hGlog : Real.log (initialDerivativeScale B L)≤6*R*H := by
    have hGpos : 0 < initialDerivativeScale B L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hh := Real.log_le_log hGpos hGbound
    rw [Real.log_mul (by positivity) hLpos.ne',Real.log_mul (by norm_num) hBpos.ne'] at hh
    have hlog8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<8)
    have hm := mul_le_mul_of_nonneg_right hR1000 hH.le
    nlinarith only [hh,hlog8,hlogB,hlogL,hm,hH1]
  have hLlog' : Real.log (2*(L : ℝ)+1)≤6*R*H := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ)<2*(L : ℝ)+1)
      (show 2*(L : ℝ)+1≤3*L by linarith)
    rw [Real.log_mul (by norm_num) hLpos.ne'] at hh
    have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<3)
    nlinarith only [hh,hlog3,hlogL,hRH1000]
  have hprod : (L : ℝ)*X0≤8*Y*R^4*H^4 := by
    have hm := mul_le_mul hLhi hxhi hxpos.le (by positivity)
    nlinarith only [hm]
  have hC1 : 1≤8*R^4 := by
    have hh : 1≤R^4 := one_le_pow₀ hR1
    linarith
  have hCpow : 8*R^4≤(8*R^4)^r := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 hr
  have hfinal : 8*Y*R^4*H^4≤(8*a*R^4)^r*Ω*H^4 := by
    have hm := mul_le_mul_of_nonneg_right hCpow (show 0≤a^r*Ω*H^4 by positivity)
    dsimp only [Y]
    simpa only [mul_pow,pow_mul,mul_assoc,mul_left_comm,mul_comm] using hm
  refine ⟨X0,L,hxN,hLN,hxlo,hxhi,hLlo,?_,hGlog.trans hsmall,hLlog'.trans hsmall,hprod.trans hfinal⟩
  simpa only [Y,mul_assoc] using hLhi

end Laguerre.Slab
