import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Numerical gates for a scalar slab extrapolation stage

All arithmetic and analytic input is represented by explicit scalar
bounds. The common error budget is exponential in the number of primes.
The estimates cover integer, odd-integer, and half-integer grids through
their radius and cardinality bounds.
-/

noncomputable section
namespace Laguerre.Slab

/-- Error exponent used uniformly within one scalar descent stage. -/
def stageErrorBudget (r : ℕ) (P : ℝ) : ℝ := 1024*(2 : ℝ)^r*(r : ℝ)*P

/-- The stated geometric scale bounds discharge the outer, inner,
closeness, and small-radius requirements of scalar extrapolation. -/
theorem scalar_stage_numerical_bounds
    (r : ℕ) (hr : 2≤r) (P X q w K Gap L B E card A : ℝ)
    (hP : 1≤P) (hX : 2≤X) (hq : 1≤q) (hw : 0≤w) (hwq : w≤q)
    (hPX : 2*P≤w*X)
    (hqX : q*X≤12*(2 : ℝ)^r*P) (hXcap : X≤8*(2 : ℝ)^r*P)
    (hK : K≤4*(r : ℝ)*P) (hGap : Gap≤8*(r : ℝ)*X*w)
    (hLlo : X+1≤L) (hLhi : L≤2*X)
    (hB : 2≤B) (hlogBlo : 20*(r : ℝ)≤Real.log B)
    (hlogBhi : Real.log B≤40*(r : ℝ))
    (hE : 0≤E) (hBE : B*E≤2*w)
    (hcardlo : X≤card) (hcardhi : card≤3*X)
    (hqlogA : q*Real.log A≤2*P) :
    (K+(B*L)*E+1)+Gap+3*Real.log 2 <
      (q+1)*card*Real.log ((B*L)/L) ∧
    Real.log (card*(q+1))+
      (K+X*E+Real.log (2*X)+q*Real.log A-stageErrorBudget r P)+
      Gap+Real.log 2+4*(q+1)*L < -Real.log 2 ∧
    (∀ Y : ℝ,1≤Y → Y≤L →
      K+Y*E+Real.log (2*Y)-stageErrorBudget r P≤-Gap-Real.log 2) ∧
    (B*L)*Real.exp (-stageErrorBudget r P)≤1 := by
  have hrR : (2 : ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0 : ℝ)≤r := by positivity
  have hX0 : 0<X := by linarith
  have hL0 : 0<L := by linarith
  have hB0 : 0<B := by linarith
  have hq0 : 0≤q := by linarith
  have hcard0 : 0<card := by linarith
  have hpow1 : (1 : ℝ)≤2^r := one_le_pow₀ (by norm_num)
  let Q : ℝ := (2 : ℝ)^r*P
  have hPQ : P≤Q := by dsimp [Q]; nlinarith only [hP,hpow1]
  have hQ1 : 1≤Q := by linarith only [hPQ,hP]
  have hQ0 : 0≤Q := by linarith only [hQ1]
  have hqX' : q*X≤12*Q := by simpa [Q,mul_assoc] using hqX
  have hXcap' : X≤8*Q := by simpa [Q,mul_assoc] using hXcap
  have hZ : stageErrorBudget r P=1024*(r : ℝ)*Q := by
    dsimp [stageErrorBudget,Q]
    ring
  have hlog2 : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith only [h]
  have hwX : w*X≤q*X := mul_le_mul_of_nonneg_right hwq hX0.le
  have hEw : E≤w := by nlinarith only [hBE,hB,hE]
  have hRE : (B*L)*E≤4*X*w := by
    have h1 := mul_le_mul_of_nonneg_left hBE hL0.le
    have h2 := mul_le_mul_of_nonneg_right hLhi hw
    nlinarith only [h1,h2]
  have hXL : X*E≤X*w := mul_le_mul_of_nonneg_left hEw hX0.le
  have hXE : X*E≤12*Q := by nlinarith only [hXL,hwX,hqX']
  have hK' : K≤4*(r : ℝ)*Q := hK.trans (by nlinarith only [hPQ,hr0])
  have hGap' : Gap≤96*(r : ℝ)*Q := by
    have h := mul_le_mul_of_nonneg_left (hwX.trans hqX') (by positivity : 0≤8*(r : ℝ))
    nlinarith only [hGap,h]
  have hcardq : card*(q+1)≤60*Q := by
    have h := mul_le_mul_of_nonneg_right hcardhi (by linarith : 0≤q+1)
    nlinarith only [h,hqX',hXcap']
  have hlogcard : Real.log (card*(q+1))≤60*Q := by
    have h := Real.log_le_sub_one_of_pos
      (mul_pos hcard0 (by linarith : 0<q+1))
    linarith only [h,hcardq]
  have hlogX : Real.log (2*X)≤16*Q := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0<2*X)
    linarith only [h,hXcap']
  have hqL : 4*(q+1)*L≤160*Q := by
    have h := mul_le_mul_of_nonneg_left hLhi (by linarith : 0≤4*(q+1))
    nlinarith only [h,hqX',hXcap']
  have hlogR : Real.log (B*L)≤40*(r : ℝ)+16*Q := by
    rw [Real.log_mul hB0.ne' hL0.ne']
    have h := Real.log_le_sub_one_of_pos hL0
    linarith only [h,hlogBhi,hLhi,hXcap']
  have hrQ : (2 : ℝ)*Q≤(r : ℝ)*Q := mul_le_mul_of_nonneg_right hrR hQ0
  have hrle : (r : ℝ)≤(r : ℝ)*Q := by nlinarith only [hr0,hQ1]
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_div_cancel_right₀ _ hL0.ne']
    have hKX : K≤2*(r : ℝ)*(w*X) := by
      have h := mul_le_mul_of_nonneg_left hPX (by positivity : 0≤2*(r : ℝ))
      nlinarith only [h,hK]
    have houter : 20*(r : ℝ)*(q*X)≤(q+1)*card*Real.log B := by
      calc
        20*(r : ℝ)*(q*X)=q*X*(20*(r : ℝ)) := by ring
        _≤(q+1)*card*(Real.log B) := by
          gcongr
          linarith only [hcardlo,hlogBlo]
    have hqXpos : 2≤q*X := by nlinarith only [hq,hX]
    have hrw : 2*(w*X)≤(r : ℝ)*(w*X) :=
      mul_le_mul_of_nonneg_right hrR (mul_nonneg hw hX0.le)
    have hrx : (r : ℝ)*(w*X)≤(r : ℝ)*(q*X) :=
      mul_le_mul_of_nonneg_left hwX hr0
    have hrqx : 4≤(r : ℝ)*(q*X) := by nlinarith only [hrR,hqXpos]
    nlinarith only [hRE,hKX,hGap,hlog2,houter,hrw,hrx,hrqx]
  · rw [hZ]
    nlinarith only [hlogcard,hK',hXE,hlogX,hqlogA,hPQ,hGap',hlog2,hqL,hrQ,hQ1]
  · intro Y hY hYL
    have hY0 : 0<Y := by linarith
    have hYE : Y*E≤24*Q := by
      have h1 := mul_le_mul_of_nonneg_right hYL hE
      have h2 := mul_le_mul_of_nonneg_right hLhi hE
      nlinarith only [h1,h2,hXE]
    have hlogY : Real.log (2*Y)≤32*Q := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0<2*Y)
      linarith only [h,hYL,hLhi,hXcap']
    rw [hZ]
    nlinarith only [hK',hYE,hlogY,hGap',hlog2,hrQ,hQ1]
  · have hsmall : Real.log (B*L)≤stageErrorBudget r P := by
      rw [hZ]
      nlinarith only [hlogR,hrle,hrQ,hQ1]
    have hR : B*L≤Real.exp (stageErrorBudget r P) :=
      (Real.log_le_iff_le_exp (mul_pos hB0 hL0)).mp hsmall
    calc
      (B*L)*Real.exp (-stageErrorBudget r P)≤
          Real.exp (stageErrorBudget r P)*Real.exp (-stageErrorBudget r P) :=
        mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
      _=1 := by rw [←Real.exp_add]; simp

end Laguerre.Slab
