import Laguerre.MultiformSystems
import Laguerre.MultiformHeightReduction
import Laguerre.MultiformParameterCosts
import Laguerre.MultiformConstruction

/-!
# Choosing the multiform parameters uniformly in the input data

All constants in this file depend only on the ambient dimension and the
number of forms. The natural logarithm parameter and the natural degree
scale are obtained by ceiling, with explicit losses relative to the
original product height and logarithmic coefficient parameter.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Height
open scoped Classical

def dimensionConstant (r t : ℕ) : ℕ := 6*(2*r+3)^(r-t+1)
def upperScaleConstant (r t : ℕ) : ℕ := 2^t*dimensionConstant r t
def centerMultiplier (r t : ℕ) : ℕ := upperScaleConstant r t*((r+1).factorial)^2+1
def multiplicityMultiplier (r t : ℕ) : ℕ :=
  parameterGrowthConstant r (centerMultiplier r t)+
    parameterArithmeticConstant r (centerMultiplier r t)+4
def logarithmFloor (r t : ℕ) : ℕ :=
  multiplicityMultiplier r t+2*r+1+2*(r+1)*centerMultiplier r t+
    t.factorial+2*dimensionConstant r t+1
def degreeScaleConstant (r t : ℕ) : ℕ :=
  dimensionConstant r t*(multiplicityMultiplier r t)^(r-t+1)

theorem dimensionConstant_pos (r t : ℕ) : 1 ≤ dimensionConstant r t := by
  unfold dimensionConstant
  apply Nat.succ_le_of_lt
  positivity

theorem degreeScaleConstant_pos (r t : ℕ) : 1 ≤ degreeScaleConstant r t := by
  have hd := dimensionConstant_pos r t
  have hK : 1 ≤ multiplicityMultiplier r t := by unfold multiplicityMultiplier; omega
  unfold degreeScaleConstant
  exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hK)

theorem centerMultiplier_strict (r t : ℕ) :
    ((upperScaleConstant r t : ℕ) : ℝ)*((r+1).factorial : ℝ)^2 < centerMultiplier r t := by
  unfold centerMultiplier
  push_cast
  linarith

theorem upperScaleConstant_ge_one (r t : ℕ) : 1 ≤ upperScaleConstant r t := by
  unfold upperScaleConstant
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by omega : 1 ≤ (2 : ℕ))) (dimensionConstant_pos r t)

theorem centerMultiplier_ge_two (r t : ℕ) : 2 ≤ centerMultiplier r t := by
  have hU := upperScaleConstant_ge_one r t
  have hF := Nat.factorial_pos (r+1)
  have hp : 1 ≤ upperScaleConstant r t*((r+1).factorial)^2 :=
    one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hF)
  unfold centerMultiplier
  omega

/-- The chosen logarithm floor contains every constant needed in the
subsequent logarithmic estimates. -/
theorem logarithmFloor_bounds (r t : ℕ) :
    multiplicityMultiplier r t ≤ logarithmFloor r t ∧
    2*r+1 ≤ logarithmFloor r t ∧
    2*(r+1)*centerMultiplier r t ≤ logarithmFloor r t ∧
    t.factorial ≤ logarithmFloor r t ∧
    2*dimensionConstant r t ≤ logarithmFloor r t := by
  unfold logarithmFloor
  omega

theorem RationalLogSystem.log_coeffBound_le {r t : ℕ} (S : RationalLogSystem r t) :
    Real.log S.coeffBound ≤ S.logParameter := by
  apply Real.log_le_log (by linarith [S.coeffBound_ge_four])
  exact le_mul_of_one_le_right (by linarith [S.coeffBound_ge_four]) S.heightProduct_ge_one

theorem RationalLogSystem.log_heightProduct_le {r t : ℕ} (S : RationalLogSystem r t) :
    Real.log S.heightProduct ≤ S.logParameter := by
  apply Real.log_le_log S.heightProduct_pos
  exact le_mul_of_one_le_left S.heightProduct_pos.le (by linarith [S.coeffBound_ge_four])

/-- Uniform choices of the logarithm and degree scales, before testing
whether an individual input height is too large for the degree box. -/
theorem exists_construction_scales {r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r)
    (S : RationalLogSystem r t) :
    ∃ h H : ℕ,
      1 ≤ h ∧ 1 ≤ H ∧ multiplicityMultiplier r t ≤ h ∧
      (logarithmFloor r t : ℝ) ≤ h ∧ S.logParameter ≤ h ∧
      (h : ℝ) ≤ (logarithmFloor r t+2 : ℝ)*S.logParameter ∧
      S.geometricHeight ≤ H ∧
      (degreeScaleConstant r t : ℝ)*S.heightProduct*h ≤ (H : ℝ)^t ∧
      (H : ℝ)^t ≤ (upperScaleConstant r t : ℝ)*
        (multiplicityMultiplier r t : ℝ)^(r-t+1)*S.heightProduct*h ∧
      (H : ℝ) ≤ 2*(degreeScaleConstant r t : ℝ)*S.geometricHeight*h ∧
      Real.log ((t.factorial : ℝ)*S.coeffBound^t) ≤ (r+1 : ℝ)*h ∧
      Real.log (H : ℝ) ≤ (r+4 : ℝ)*h ∧
      Real.log (2*r+1 : ℝ) ≤ h ∧
      Real.log (2*(r+1 : ℝ)*centerMultiplier r t) ≤ h := by
  let K := multiplicityMultiplier r t
  let V := degreeScaleConstant r t
  let C0 := dimensionConstant r t
  have hK : 1 ≤ K := by dsimp [K,multiplicityMultiplier]; omega
  have hV : (1 : ℝ) ≤ V := by exact_mod_cast degreeScaleConstant_pos r t
  have hC0 : (1 : ℝ) ≤ C0 := by exact_mod_cast dimensionConstant_pos r t
  obtain ⟨h,hh,hhfloor,hTh,hhupper⟩ := exists_logarithm_parameter
    (Nat.cast_nonneg (logarithmFloor r t)) S.logParameter_ge_one
  have hfloorNat : logarithmFloor r t ≤ h := by exact_mod_cast hhfloor
  have hKh : K ≤ h := (logarithmFloor_bounds r t).1.trans hfloorNat
  obtain ⟨H,hH,hHlower,hHupper,hHscale⟩ :=
    exists_height_parameter (V := (V : ℝ)) (Ω := S.heightProduct) (h := (h : ℝ)) ht hV
      S.heightProduct_ge_one (by exact_mod_cast hh)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hC00 : (0 : ℝ) < C0 := by linarith
  have hΩ : 0 < S.heightProduct := S.heightProduct_pos
  have hHroot : S.geometricHeight ≤ H := by
    apply geometric_root_le_of_pow_bound ht hΩ.le hH0.le
    apply le_trans _ hHlower
    have hp := one_le_mul_of_one_le_of_one_le hV hhr
    nlinarith only [mul_le_mul_of_nonneg_right hp hΩ.le]
  have hHupper' : (H : ℝ)^t ≤ (upperScaleConstant r t : ℝ)*
      (multiplicityMultiplier r t : ℝ)^(r-t+1)*S.heightProduct*h := by
    convert hHupper using 1
    dsimp [upperScaleConstant,V,degreeScaleConstant]
    push_cast
    ring
  have hlogfact : Real.log (t.factorial : ℝ) ≤ h :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans
      (by exact_mod_cast (logarithmFloor_bounds r t).2.2.2.1.trans hfloorNat)
  have hlogB : Real.log S.coeffBound ≤ h := S.log_coeffBound_le.trans hTh
  have hlogW : Real.log ((t.factorial : ℝ)*S.coeffBound^t) ≤ (r+1 : ℝ)*h := by
    rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos t).ne')
      (pow_ne_zero _ (by linarith [S.coeffBound_ge_four])),Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg t)
    have htR : (t : ℝ) ≤ r := by exact_mod_cast htr
    have hrh := mul_le_mul_of_nonneg_right htR (show (0 : ℝ) ≤ h by positivity)
    linarith
  have hlogC : Real.log (2*(C0 : ℝ)) ≤ h :=
    (Real.log_le_self (by positivity)).trans
      (by dsimp [C0]; exact_mod_cast (logarithmFloor_bounds r t).2.2.2.2.trans hfloorNat)
  have hlogK : Real.log (K : ℝ) ≤ h :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hKh)
  have hlogΩ : Real.log S.heightProduct ≤ h := S.log_heightProduct_le.trans hTh
  have hlogh : Real.log (h : ℝ) ≤ h := Real.log_le_self (Nat.cast_nonneg _)
  have hinv : (1/(t : ℝ)) ≤ 1 :=
    (div_le_one (by exact_mod_cast (show 0 < t by omega))).mpr (by exact_mod_cast ht)
  have hRΩ : S.geometricHeight ≤ S.heightProduct :=
    Real.rpow_le_self_of_one_le S.heightProduct_ge_one hinv
  have hHbig : (H : ℝ) ≤ 2*(C0 : ℝ)*(K : ℝ)^(r-t+1)*S.heightProduct*h := by
    have hm := mul_le_mul_of_nonneg_left hRΩ (show 0 ≤ 2*(V : ℝ) by positivity)
    have hm' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg h)
    apply hHscale.trans
    simpa only [V,degreeScaleConstant,Nat.cast_mul,Nat.cast_pow,K,C0,mul_assoc,
      RationalLogSystem.geometricHeight] using hm'
  have hHlog : Real.log (H : ℝ) ≤ (r+4 : ℝ)*h := by
    have hm := Real.log_le_log hH0 hHbig
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hΩ.ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hK0.ne'),Real.log_pow] at hm
    have hq : (r-t+1 : ℕ) ≤ r+1 := by omega
    have hqR : ((r-t+1 : ℕ) : ℝ) ≤ r+1 := by exact_mod_cast hq
    have hmq := mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg (r-t+1))
    have hqrh := mul_le_mul_of_nonneg_right hqR (Nat.cast_nonneg h)
    linarith
  have hrlog : Real.log (2*r+1 : ℝ) ≤ h :=
    (Real.log_le_self (by positivity)).trans
      (by exact_mod_cast (logarithmFloor_bounds r t).2.1.trans hfloorNat)
  have hLlog : Real.log (2*(r+1 : ℝ)*centerMultiplier r t) ≤ h :=
    (Real.log_le_self (by positivity)).trans
      (by exact_mod_cast (logarithmFloor_bounds r t).2.2.1.trans hfloorNat)
  exact ⟨h,H,hh,hH,hKh,hhfloor,hTh,hhupper,hHroot,hHlower,hHupper',
    hHscale,hlogW,hHlog,hrlog,hLlog⟩

/-- Constant paying for propagation and the Cramer displacement multiplier. -/
def constructionErrorConstant (r t : ℕ) : ℕ :=
  2*parameterErrorConstant r (multiplicityMultiplier r t) (centerMultiplier r t)*
      degreeScaleConstant r t*(logarithmFloor r t+2)^3+
    (r+2)*(logarithmFloor r t+2)+1

theorem constructionErrorConstant_pos (r t : ℕ) : 1 ≤ constructionErrorConstant r t := by
  unfold constructionErrorConstant
  omega

theorem projection_multiplier_bound {r t h : ℕ} (ht : 1 ≤ t) (hth : t ≤ h)
    {W : ℝ} (hW : 0 < W) (hlogW : Real.log W ≤ (r+1 : ℝ)*h) :
    (t : ℝ)*W ≤ Real.exp ((r+2 : ℝ)*h) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlogt : Real.log (t : ℝ) ≤ h :=
    (Real.log_le_self ht0.le).trans (by exact_mod_cast hth)
  calc
    _ = Real.exp (Real.log (t : ℝ)+Real.log W) := by
      rw [Real.exp_add,Real.exp_log ht0,Real.exp_log hW]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hlogt,hlogW])

/-- An explicit cubic logarithm budget absorbs both the propagation
cost and an exponentially bounded projection multiplier. -/
theorem exponential_projection_budget {R T h c E g M δ cost : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hh : 0 ≤ h) (hc : 1 ≤ c)
    (hE : 0 ≤ E) (hg : 0 ≤ g) (hhc : h ≤ c*T)
    (hM : M ≤ Real.exp (g*h)) (hδ : 0 ≤ δ)
    (hsmall : δ ≤ Real.exp (-((E*c^3+g*c+1)*R*T^3)))
    (hcost : cost ≤ E*R*h^3) : M*δ ≤ Real.exp (-cost) := by
  have hT0 : 0 ≤ T := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hp := pow_le_pow_left₀ hh hhc 3
  rw [mul_pow] at hp
  have hcost' : cost ≤ E*c^3*R*T^3 := by
    have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hE hR0)
    nlinarith only [hcost,hm]
  have hTcube : T ≤ T^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ (3 : ℕ))
  have hRT : T ≤ R*T^3 := hTcube.trans (le_mul_of_one_le_left (pow_nonneg hT0 _) hR)
  have hgh : g*h ≤ g*c*R*T^3 := by
    have hm := mul_le_mul_of_nonneg_left hhc hg
    have hm' := mul_le_mul_of_nonneg_left hRT (mul_nonneg hg (show 0 ≤ c by linarith))
    nlinarith only [hm,hm']
  calc
    _ ≤ Real.exp (g*h)*Real.exp (-((E*c^3+g*c+1)*R*T^3)) :=
      mul_le_mul hM hsmall hδ (Real.exp_pos _).le
    _ = Real.exp (g*h-(E*c^3+g*c+1)*R*T^3) := by
      rw [←Real.exp_add]
      congr 1
    _ ≤ Real.exp (-cost) := Real.exp_le_exp.mpr (by
      have hz : 0 ≤ R*T^3 := mul_nonneg hR0 (pow_nonneg hT0 _)
      nlinarith only [hcost',hgh,hz])

end Laguerre.Multiform
