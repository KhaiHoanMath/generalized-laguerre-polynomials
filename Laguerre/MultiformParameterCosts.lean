import Laguerre.MultiformParameters
import Laguerre.MultiformPropagationCost

/-!
# Quantitative costs of the rounded multiform parameters

The degree box `D₀=Hh`, `Dᵢ=⌊H/Aᵢ⌋`, the initial grid `S=h²`, and
the derivative order `(r+1)KH` turn the analytic propagation costs into
explicit polynomial multiples of `Hh²`. Integer rounding is retained.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset
open scoped Classical

def parameterMassExponent {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (W : ℝ) (q K : ℕ) : ℝ :=
  auxiliaryRowHeight (parameterDegrees A H h) A W (q+1) (h^2) (2*(r+1)*K*H)+
    2*Real.log (∏ i,(parameterDegrees A H h i+1 : ℕ))

def parameterMassConstant (r : ℕ) : ℕ :=
  2*(r+1)^2*(3*r+7)+2+3*r+2*(r+1)*(r+6)

def parameterGrowthConstant (r Lmul : ℕ) : ℕ :=
  parameterMassConstant r+(r+1)*(3*r+7)+3+4*r*(r+1)*Lmul

def parameterArithmeticConstant (r Lmul : ℕ) : ℕ := 2*r*(r+1)*Lmul

def parameterErrorConstant (r K Lmul : ℕ) : ℕ :=
  parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+
    (r+1)*(3*r+7)+4*((r+1)*K+1)*(r+1)*Lmul+
    3*((r+1)*K+1)+8*(r+1)^2*Lmul+1

theorem parameterMassExponent_nonneg {r : ℕ}
    (A : Fin r → ℝ) (H h : ℕ) (W : ℝ) (q K : ℕ)
    (hA : ∀ i,0≤A i) (hh : 1≤h) : 0≤parameterMassExponent A H h W q K := by
  have hC : 0≤Real.log (max 1 (W*∑ i,(parameterDegrees A H h i : ℝ))) :=
    Real.log_nonneg (le_max_left _ _)
  have hS : 0≤Real.log ((h^2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (one_le_pow₀ hh (n:=2))
  have hN : 0≤Real.log (∏ i,(parameterDegrees A H h i+1 : ℕ)) := by
    apply Real.log_nonneg
    apply Finset.one_le_prod
    intro i _
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsum : 0≤∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ)*A i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i))
  unfold parameterMassExponent auxiliaryRowHeight
  positivity

theorem parameterDegrees_succ_le {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i,1≤A i) (i : Fin r) :
    (parameterDegrees A H h i.succ : ℝ)≤H := by
  rw [parameterDegrees_succ]
  have hA0 : 0<A i := lt_of_lt_of_le zero_lt_one (hA i)
  exact (Nat.floor_le (div_nonneg (Nat.cast_nonneg H) hA0.le)).trans
    (div_le_self (Nat.cast_nonneg H) (hA i))

theorem parameterDegrees_le_mul {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i,1≤A i) (hh : 1≤h) (i : Fin (r+1)) :
    (parameterDegrees A H h i : ℝ)≤(H : ℝ)*h := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [parameterDegrees_zero,Nat.cast_mul,le_refl]
  · exact (parameterDegrees_succ_le A H h hA j).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg H) (by exact_mod_cast hh))

theorem parameterDegrees_sum_le {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i,1≤A i) :
    (∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ))≤(r : ℝ)*H := by
  calc
    _ ≤ ∑ _i : Fin r,(H : ℝ) :=
      Finset.sum_le_sum (fun i _ => parameterDegrees_succ_le A H h hA i)
    _ = _ := by simp

theorem parameterDegrees_weighted_sum_le {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i,0<A i) :
    (∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ)*A i)≤(r : ℝ)*H := by
  calc
    _ ≤ ∑ _i : Fin r,(H : ℝ) :=
      Finset.sum_le_sum (fun i _ => parameterDegrees_weighted_le A H h hA i)
    _ = _ := by simp

theorem parameterDegrees_weighted_add_one_sum_le {r : ℕ}
    (A : Fin r → ℝ) (H h : ℕ) (hA : ∀ i,1≤A i) :
    (∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ)*(A i+1))≤2*r*H := by
  simp only [mul_add,mul_one,Finset.sum_add_distrib]
  have h1 := parameterDegrees_weighted_sum_le A H h
    (fun i => lt_of_lt_of_le zero_lt_one (hA i))
  have h2 := parameterDegrees_sum_le A H h hA
  linarith

theorem parameter_derivative_bound {r : ℕ} (A : Fin r → ℝ) (H h : ℕ) (W : ℝ)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hW : 1≤W) :
    propagationDerivativeBound (parameterDegrees A H h) A W≤
      (2*r+1 : ℝ)*W*H*h := by
  have hHr : (1 : ℝ)≤H := by exact_mod_cast hH
  have hhr : (1 : ℝ)≤h := by exact_mod_cast hh
  have hW0 : 0≤W := zero_le_one.trans hW
  have hHh : (H : ℝ)≤(H : ℝ)*h := le_mul_of_one_le_right (by positivity) hhr
  have hsum : (∑ i,(parameterDegrees A H h i : ℝ))≤(r+1 : ℝ)*H*h := by
    calc
      _ ≤ ∑ _i : Fin (r+1),(H : ℝ)*h :=
        Finset.sum_le_sum (fun i _ => parameterDegrees_le_mul A H h hA hh i)
      _ = _ := by simp; ring
  have hprod : 1≤(2*r+1 : ℝ)*W*H*h := by
    apply one_le_mul_of_one_le_of_one_le _ hhr
    apply one_le_mul_of_one_le_of_one_le _ hHr
    apply one_le_mul_of_one_le_of_one_le _ hW
    have hr0 : (0 : ℝ)≤r := Nat.cast_nonneg r
    linarith
  unfold propagationDerivativeBound
  apply max_le hprod
  apply max_le
  · calc
      _ ≤ W*((r+1 : ℝ)*H*h) := mul_le_mul_of_nonneg_left hsum hW0
      _ ≤ (2*r+1 : ℝ)*W*H*h := by
        have hr0 : (0 : ℝ)≤r := Nat.cast_nonneg r
        nlinarith [mul_nonneg hr0 (show 0≤W*(H : ℝ)*h by positivity)]
  · calc
      _ ≤ (H : ℝ)*h+2*r*H := by
        rw [parameterDegrees_zero,Nat.cast_mul]
        exact add_le_add le_rfl (parameterDegrees_weighted_add_one_sum_le A H h hA)
      _ ≤ (H : ℝ)*h+2*r*((H : ℝ)*h) := by gcongr
      _ = (2*r+1 : ℝ)*H*h := by ring
      _ ≤ (2*r+1 : ℝ)*W*H*h := by
        have hm := mul_le_mul_of_nonneg_right hW
          (show 0≤(2*r+1 : ℝ)*H*h by positivity)
        nlinarith only [hm]

theorem parameter_derivative_log_bound {r : ℕ}
    (A : Fin r → ℝ) (H h : ℕ) (W : ℝ)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hW : 1≤W)
    (hWlog : Real.log W≤(r+1 : ℝ)*h)
    (hHlog : Real.log (H : ℝ)≤(r+4 : ℝ)*h)
    (hrlog : Real.log (2*r+1 : ℝ)≤h) :
    Real.log (propagationDerivativeBound (parameterDegrees A H h) A W)≤(3*r+7 : ℝ)*h := by
  have hHr : (0 : ℝ)<H := by exact_mod_cast (by omega : 0<H)
  have hhr : (0 : ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hWr : 0<W := lt_of_lt_of_le zero_lt_one hW
  have hrr : (0 : ℝ)<2*r+1 := by positivity
  have hcpos := lt_of_lt_of_le zero_lt_one
    (propagationDerivativeBound_ge_one (parameterDegrees A H h) A W)
  have hlog := Real.log_le_log hcpos (parameter_derivative_bound A H h W hA hH hh hW)
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hrr.ne' hWr.ne') hHr.ne') hhr.ne',
    Real.log_mul (mul_ne_zero hrr.ne' hWr.ne') hHr.ne',
    Real.log_mul hrr.ne' hWr.ne'] at hlog
  have hhlog := Real.log_le_sub_one_of_pos hhr
  have hrh : 0≤(r : ℝ)*h := by positivity
  nlinarith

theorem parameter_radius_log_bound {r Lmul h : ℕ}
    (hLmul : 1≤Lmul) (hh : 1≤h)
    (hconst : Real.log (2*(r+1 : ℝ)*Lmul)≤h) :
    Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*h := by
  have hhp : (0 : ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hLp : (0 : ℝ)<Lmul := by exact_mod_cast (by omega : 0<Lmul)
  have heq : 2*(((r+1)*Lmul*h^2 : ℕ) : ℝ)=
      (2*(r+1 : ℝ)*Lmul)*(h : ℝ)^2 := by push_cast; ring
  rw [heq,Real.log_mul (by positivity) (pow_ne_zero _ hhp.ne'),Real.log_pow]
  have hhlog := Real.log_le_sub_one_of_pos hhp
  norm_num
  linarith

theorem parameter_degree_card_log_bound {r : ℕ}
    (A : Fin r → ℝ) (H h : ℕ) (hA : ∀ i,1≤A i)
    (hH : 1≤H) (hh : 1≤h)
    (hHlog : Real.log (H : ℝ)≤(r+4 : ℝ)*h) :
    Real.log (∏ i,(parameterDegrees A H h i+1 : ℕ))≤(r+1 : ℝ)*(r+6 : ℝ)*h := by
  have hHp : (0 : ℝ)<H := by exact_mod_cast (by omega : 0<H)
  have hhp : (0 : ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hhr : (1 : ℝ)≤h := by exact_mod_cast hh
  have hHh : (1 : ℝ)≤(H : ℝ)*h := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hH) hhr
  have hlog : Real.log (2*(H : ℝ)*h)≤(r+6 : ℝ)*h := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) hHp.ne') hhp.ne',
      Real.log_mul (by norm_num) hHp.ne']
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    have hlogh := Real.log_le_sub_one_of_pos hhp
    linarith
  rw [Real.log_prod (fun i _ => by positivity)]
  calc
    _ ≤ ∑ _i : Fin (r+1),(r+6 : ℝ)*h := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ hlog
      apply Real.log_le_log (by positivity)
      have hi := parameterDegrees_le_mul A H h hA hh i
      push_cast
      linarith
    _ = _ := by simp; ring

/-- The actual Siegel coefficient-mass exponent is at most a fixed
rank-dependent multiple of `Hh²` once `K≤h`. -/
theorem parameter_mass_exponent_bound {r q H h K : ℕ}
    (A : Fin r → ℝ) (W : ℝ) (hqr : q≤r)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hKh : K≤h) (hW : 1≤W)
    (hWlog : Real.log W≤(r+1 : ℝ)*h)
    (hHlog : Real.log (H : ℝ)≤(r+4 : ℝ)*h)
    (hrlog : Real.log (2*r+1 : ℝ)≤h) :
    parameterMassExponent A H h W q K≤(parameterMassConstant r : ℝ)*H*(h : ℝ)^2 := by
  let D := parameterDegrees A H h
  let C := max 1 (W*∑ i,(D i : ℝ))
  have hC : 1≤C := le_max_left _ _
  have hC0 : 0≤Real.log C := Real.log_nonneg hC
  have hlogC : Real.log C≤(3*r+7 : ℝ)*h := by
    apply le_trans _ (parameter_derivative_log_bound A H h W hA hH hh hW hWlog hHlog hrlog)
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one hC)
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hhr : (1 : ℝ)≤h := by exact_mod_cast hh
  have hHr : (1 : ℝ)≤H := by exact_mod_cast hH
  have hqrR : (q+1 : ℝ)≤r+1 := by exact_mod_cast Nat.succ_le_succ hqr
  have hKhR : (K : ℝ)≤h := by exact_mod_cast hKh
  have hterm1 : (((q+1)*(2*(r+1)*K*H) : ℕ) : ℝ)*Real.log C≤
      (2*(r+1 : ℝ)^2*(3*r+7))*H*(h : ℝ)^2 := by
    push_cast
    calc
      _ ≤ (r+1 : ℝ)*(2*(r+1)*h*H)*((3*r+7)*h) := by gcongr
      _ = _ := by ring
  have hlogS : Real.log ((h^2 : ℕ) : ℝ)≤2*h := by
    rw [Nat.cast_pow,Real.log_pow]
    have hhlog := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ)<h)
    norm_num
    linarith
  have hterm2 : (D 0 : ℝ)*Real.log ((h^2 : ℕ) : ℝ)≤2*(H : ℝ)*(h : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_left hlogS (show 0≤(H : ℝ)*h by positivity)
    dsimp only [D]
    rw [parameterDegrees_zero,Nat.cast_mul]
    nlinarith only [hm]
  have hterm3 : 3*((h^2 : ℕ) : ℝ)*(∑ i : Fin r,(D i.succ : ℝ)*A i)≤
      (3*r : ℝ)*H*(h : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_left (parameterDegrees_weighted_sum_le A H h
      (fun i => lt_of_lt_of_le zero_lt_one (hA i)))
      (show 0≤3*(h : ℝ)^2 by positivity)
    simpa only [D,Nat.cast_pow] using (by nlinarith only [hm] :
      3*(h : ℝ)^2*(∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ)*A i)≤
        (3*r : ℝ)*H*(h : ℝ)^2)
  have hhbig : (h : ℝ)≤(H : ℝ)*(h : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hHr hhr) (show (0 : ℝ)≤h by positivity)
    nlinarith only [hm]
  have hterm4 : 2*Real.log (∏ i,(D i+1 : ℕ))≤
      (2*(r+1 : ℝ)*(r+6))*H*(h : ℝ)^2 := by
    have hc := parameter_degree_card_log_bound A H h hA hH hh hHlog
    have hm := mul_le_mul_of_nonneg_left hhbig
      (show 0≤2*(r+1 : ℝ)*(r+6) by positivity)
    dsimp [D]
    nlinarith only [hc,hm]
  unfold parameterMassExponent auxiliaryRowHeight parameterMassConstant
  change (((q+1)*(2*(r+1)*K*H) : ℕ) : ℝ)*Real.log C+
    (D 0 : ℝ)*Real.log ((h^2 : ℕ) : ℝ)+
    3*((h^2 : ℕ) : ℝ)*(∑ i : Fin r,(D i.succ : ℝ)*A i)+
    2*Real.log (∏ i,(D i+1 : ℕ))≤_
  push_cast
  push_cast at hterm1 hterm2 hterm3 hterm4
  nlinarith only [hterm1,hterm2,hterm3,hterm4]

theorem parameter_order_mul_log_bound {r H h K : ℕ} {x : ℝ}
    (hKh : K≤h) (hx : x≤(3*r+7 : ℝ)*h) :
    (((r+1)*K*H : ℕ) : ℝ)*x≤((r+1 : ℝ)*(3*r+7))*H*(h : ℝ)^2 := by
  have hKhR : (K : ℝ)≤h := by exact_mod_cast hKh
  push_cast
  calc
    _ ≤ (r+1 : ℝ)*K*H*((3*r+7)*h) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (r+1 : ℝ)*h*H*((3*r+7)*h) := by gcongr
    _ = _ := by ring

theorem parameter_growth_exponent_bound {r H h K Lmul : ℕ}
    (A : Fin r → ℝ) (W Mlog : ℝ) (hA : ∀ i,1≤A i) (hKh : K≤h)
    (hMlog : Mlog≤(parameterMassConstant r : ℝ)*H*(h : ℝ)^2)
    (hClog : Real.log (propagationDerivativeBound (parameterDegrees A H h) A W)≤
      (3*r+7 : ℝ)*h)
    (hLlog : Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*h) :
    propagationGrowthExponent (parameterDegrees A H h) A W Mlog
      (((r+1)*Lmul*h^2 : ℕ) : ℝ) ((r+1)*K*H)≤
      (parameterGrowthConstant r Lmul : ℝ)*H*(h : ℝ)^2 := by
  have hT := parameter_order_mul_log_bound (H:=H) hKh hClog
  have hD : (parameterDegrees A H h 0 : ℝ)*
      Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*(H : ℝ)*(h : ℝ)^2 := by
    rw [parameterDegrees_zero,Nat.cast_mul]
    have hh := mul_le_mul_of_nonneg_left hLlog (show 0≤(H : ℝ)*h by positivity)
    nlinarith only [hh]
  have hE : 2*(((r+1)*Lmul*h^2 : ℕ) : ℝ)*
      (∑ i : Fin r,(parameterDegrees A H h i.succ : ℝ)*(A i+1))≤
        (4*r*(r+1 : ℝ)*Lmul)*H*(h : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_left (parameterDegrees_weighted_add_one_sum_le A H h hA)
      (show 0≤2*(((r+1)*Lmul*h^2 : ℕ) : ℝ) by positivity)
    push_cast at hm ⊢
    nlinarith only [hm]
  unfold propagationGrowthExponent parameterGrowthConstant
  push_cast at hT hD hE ⊢
  nlinarith only [hMlog,hT,hD,hE]

theorem parameter_arithmetic_exponent_bound {r H h Lmul : ℕ}
    (A : Fin r → ℝ) (hA : ∀ i,0<A i) :
    propagationArithmeticExponent (parameterDegrees A H h) A
      (((r+1)*Lmul*h^2 : ℕ) : ℝ)≤
      (parameterArithmeticConstant r Lmul : ℝ)*H*(h : ℝ)^2 := by
  have hm := mul_le_mul_of_nonneg_left (parameterDegrees_weighted_sum_le A H h hA)
    (show 0≤2*(((r+1)*Lmul*h^2 : ℕ) : ℝ) by positivity)
  unfold propagationArithmeticExponent parameterArithmeticConstant
  push_cast at hm ⊢
  nlinarith only [hm]

/-- All analytic and arithmetic losses are a fixed polynomial multiple
of `Hh²`; the coefficient depends only on the chosen rank parameters. -/
theorem parameter_error_cost_bound {r H h K Lmul : ℕ}
    (A : Fin r → ℝ) (W Mlog : ℝ)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hLmul : 1≤Lmul) (hKh : K≤h)
    (hMlog : Mlog≤(parameterMassConstant r : ℝ)*H*(h : ℝ)^2)
    (hClog : Real.log (propagationDerivativeBound (parameterDegrees A H h) A W)≤
      (3*r+7 : ℝ)*h)
    (hLlog : Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*h) :
    propagationErrorCost (parameterDegrees A H h) A W Mlog
      (((r+1)*Lmul*h^2 : ℕ) : ℝ) (h^2) ((r+1)*K*H) ((r+1)*K*H)≤
      (parameterErrorConstant r K Lmul : ℝ)*H*(h : ℝ)^2 := by
  let D := parameterDegrees A H h
  let T : ℕ := (r+1)*K*H
  let S : ℕ := h^2
  let L : ℝ := (((r+1)*Lmul*h^2 : ℕ) : ℝ)
  have hHr : (1 : ℝ)≤H := by exact_mod_cast hH
  have hhr : (1 : ℝ)≤h := by exact_mod_cast hh
  have hHh2 : (1 : ℝ)≤(H : ℝ)*(h : ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hHr (one_le_pow₀ hhr)
  have hTp : 0≤(T : ℝ) := Nat.cast_nonneg T
  have hSp : 0≤(S : ℝ) := Nat.cast_nonneg S
  have hLp : 0<L := by
    have hhpos : 0<h := by omega
    have hLmulpos : 0<Lmul := by omega
    dsimp [L]
    positivity
  have hT1 : (T+1 : ℝ)≤((r+1 : ℝ)*K+1)*H := by
    dsimp [T]
    push_cast
    nlinarith only [hHr]
  have hS1 : (2*S+1 : ℝ)≤3*(h : ℝ)^2 := by
    dsimp [S]
    push_cast
    nlinarith only [one_le_pow₀ hhr (n:=2)]
  have hZ : Real.log ((2*S+1 : ℝ)*(T+1))≤
      (3*((r+1 : ℝ)*K+1))*H*(h : ℝ)^2 := by
    calc
      _ ≤ (2*S+1 : ℝ)*(T+1) := by
        have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ)<(2*S+1 : ℝ)*(T+1) by positivity)
        linarith
      _ ≤ (3*(h : ℝ)^2)*(((r+1 : ℝ)*K+1)*H) :=
        mul_le_mul hS1 hT1 (by positivity) (by positivity)
      _ = _ := by ring
  have hn : 1+(∑ i : Fin r,(D i.succ : ℝ))≤(r+1 : ℝ)*H := by
    have hn0 := parameterDegrees_sum_le A H h hA
    change (∑ i : Fin r,(D i.succ : ℝ))≤(r : ℝ)*H at hn0
    nlinarith only [hn0,hHr]
  have hF : Real.log (8*L*(1+∑ i : Fin r,(D i.succ : ℝ)))≤
      (8*(r+1 : ℝ)^2*Lmul)*H*(h : ℝ)^2 := by
    calc
      _ ≤ 8*L*(1+∑ i : Fin r,(D i.succ : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos
          (show 0<8*L*(1+∑ i : Fin r,(D i.succ : ℝ)) by positivity)
        linarith
      _ ≤ 8*L*((r+1 : ℝ)*H) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by dsimp [L]; push_cast; ring
  have hTL : 4*(T+1 : ℝ)*L≤
      (4*((r+1 : ℝ)*K+1)*(r+1)*Lmul)*H*(h : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1
      (by norm_num : (0 : ℝ)≤4)) hLp.le
    dsimp [L] at hm ⊢
    push_cast at hm ⊢
    nlinarith only [hm]
  have hU := parameter_growth_exponent_bound A W Mlog hA hKh hMlog hClog hLlog
  have hG := parameter_arithmetic_exponent_bound (H:=H) (h:=h) (Lmul:=Lmul) A
    (fun i => lt_of_lt_of_le zero_lt_one (hA i))
  have hT := parameter_order_mul_log_bound (H:=H) hKh hClog
  unfold propagationErrorCost parameterErrorConstant
  change propagationGrowthExponent D A W Mlog L T+propagationArithmeticExponent D A L+
    (T : ℝ)*Real.log (propagationDerivativeBound D A W)+4*(T+1 : ℝ)*L+
    Real.log ((2*S+1 : ℝ)*(T+1))+Real.log (8*L*(1+∑ i : Fin r,(D i.succ : ℝ)))+1≤_
  push_cast
  change propagationGrowthExponent D A W Mlog L T≤_ at hU
  change propagationArithmeticExponent D A L≤_ at hG
  change (T : ℝ)*Real.log (propagationDerivativeBound D A W)≤_ at hT
  nlinarith only [hU,hG,hT,hTL,hZ,hF,hHh2]

theorem parameter_radius_covers_initial_grid {r h Lmul : ℕ}
    (hr : 1≤r) (hh : 1≤h) (hLmul : 1≤Lmul) :
    ((h^2 : ℕ) : ℝ)+1≤(((r+1)*Lmul*h^2 : ℕ) : ℝ) := by
  have hs : 1≤h^2 := one_le_pow₀ hh
  have hc : 2≤(r+1)*Lmul := by nlinarith
  have hnat : h^2+1≤(r+1)*Lmul*h^2 := by nlinarith
  exact_mod_cast hnat

/-- Choosing `K` above the displayed rank-dependent constant proves
the sole outer-contour inequality left by the propagation-cost wrapper. -/
theorem parameter_outer_inequality {r H h K Lmul : ℕ}
    (A : Fin r → ℝ) (W Mlog : ℝ)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hKh : K≤h)
    (hMlog : Mlog≤(parameterMassConstant r : ℝ)*H*(h : ℝ)^2)
    (hClog : Real.log (propagationDerivativeBound (parameterDegrees A H h) A W)≤
      (3*r+7 : ℝ)*h)
    (hLlog : Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*h)
    (hK : parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+3 < (r+1)*K) :
    propagationGrowthExponent (parameterDegrees A H h) A W Mlog
      (((r+1)*Lmul*h^2 : ℕ) : ℝ) ((r+1)*K*H)+
    propagationArithmeticExponent (parameterDegrees A H h) A
      (((r+1)*Lmul*h^2 : ℕ) : ℝ)+3*Real.log 2 <
      (((r+1)*K*H+1 : ℕ) : ℝ)*(2*(h^2 : ℕ)+1)*Real.log 2 := by
  let T : ℕ := (r+1)*K*H
  let S : ℕ := h^2
  have hHr : (1 : ℝ)≤H := by exact_mod_cast hH
  have hhr : (1 : ℝ)≤h := by exact_mod_cast hh
  have hHh2 : (1 : ℝ)≤(H : ℝ)*(h : ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hHr (one_le_pow₀ hhr)
  have hU := parameter_growth_exponent_bound A W Mlog hA hKh hMlog hClog hLlog
  have hG := parameter_arithmetic_exponent_bound (H:=H) (h:=h) (Lmul:=Lmul) A
    (fun i => lt_of_lt_of_le zero_lt_one (hA i))
  have hlog2 : Real.log 2≤1 := by
    have hh2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hupper : propagationGrowthExponent (parameterDegrees A H h) A W Mlog
        (((r+1)*Lmul*h^2 : ℕ) : ℝ) T+
      propagationArithmeticExponent (parameterDegrees A H h) A
        (((r+1)*Lmul*h^2 : ℕ) : ℝ)+3*Real.log 2≤
      ((parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+3 : ℕ) : ℝ)*
        H*(h : ℝ)^2 := by
    change propagationGrowthExponent (parameterDegrees A H h) A W Mlog
      (((r+1)*Lmul*h^2 : ℕ) : ℝ) T≤_ at hU
    push_cast at hU hG ⊢
    nlinarith only [hU,hG,hlog2,hHh2]
  have hKreal : ((parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+3 : ℕ) : ℝ)<
      (((r+1)*K : ℕ) : ℝ) := by exact_mod_cast hK
  have hstrict := mul_lt_mul_of_pos_right hKreal (lt_of_lt_of_le zero_lt_one hHh2)
  have hlog2lower : (1/2 : ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hT0 : (0 : ℝ)≤T := Nat.cast_nonneg T
  have hS0 : (0 : ℝ)≤S := Nat.cast_nonneg S
  have hlower : (((r+1)*K : ℕ) : ℝ)*H*(h : ℝ)^2≤
      (T+1 : ℝ)*(2*S+1)*Real.log 2 := by
    calc
      _ = (T : ℝ)*S := by dsimp [T,S]; push_cast; ring
      _ ≤ (T+1 : ℝ)*(2*S+1)*(1/2) := by nlinarith only [hT0,hS0]
      _ ≤ (T+1 : ℝ)*(2*S+1)*Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2lower (by positivity)
  have hstrict' : ((parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+3 : ℕ) : ℝ)*
      H*(h : ℝ)^2 < (((r+1)*K : ℕ) : ℝ)*H*(h : ℝ)^2 := by
    nlinarith only [hstrict]
  have hfinal := hupper.trans_lt (hstrict'.trans_le hlower)
  simpa only [T,S,Nat.cast_add,Nat.cast_one] using hfinal

/-- The rounded height estimate converts the full cost to a cubic
power of the logarithm parameter, with the required product-of-heights
root. -/
theorem parameter_error_cost_le_height_root {r t H h K Lmul : ℕ}
    (A : Fin r → ℝ) (W Mlog V Ω : ℝ)
    (hA : ∀ i,1≤A i) (hH : 1≤H) (hh : 1≤h) (hLmul : 1≤Lmul) (hKh : K≤h)
    (hMlog : Mlog≤(parameterMassConstant r : ℝ)*H*(h : ℝ)^2)
    (hClog : Real.log (propagationDerivativeBound (parameterDegrees A H h) A W)≤
      (3*r+7 : ℝ)*h)
    (hLlog : Real.log (2*(((r+1)*Lmul*h^2 : ℕ) : ℝ))≤3*h)
    (hHroot : (H : ℝ)≤2*V*Ω^(1/(t : ℝ))*h) :
    propagationErrorCost (parameterDegrees A H h) A W Mlog
      (((r+1)*Lmul*h^2 : ℕ) : ℝ) (h^2) ((r+1)*K*H) ((r+1)*K*H)≤
      2*(parameterErrorConstant r K Lmul : ℝ)*V*Ω^(1/(t : ℝ))*(h : ℝ)^3 := by
  calc
    _ ≤ (parameterErrorConstant r K Lmul : ℝ)*H*(h : ℝ)^2 :=
      parameter_error_cost_bound A W Mlog hA hH hh hLmul hKh hMlog hClog hLlog
    _ ≤ (parameterErrorConstant r K Lmul : ℝ)*(2*V*Ω^(1/(t : ℝ))*h)*(h : ℝ)^2 := by
      gcongr
    _ = _ := by ring

end Laguerre.Multiform
