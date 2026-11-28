import Laguerre.PrimeCountingDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform cube-progression tests for a growing step

For each fixed width proportion `c`, one threshold works for every
positive progression step `D` satisfying `8000*c*D ≤ log n`. The
previous fourth-power condition remains a proved corollary. With
`k = n/(D*c)`, the elementary Chebyshev estimate gives `π(n) ≤ k/1000`.
The remaining finite cube tests follow from `k ≥ sqrt n` and domination
of fixed logarithmic powers by positive powers of the degree.

The quantifier over `D` comes after the single degree threshold. This
is stronger than applying a fixed-step eventual statement separately
for each `D`.
-/

namespace Laguerre
open Filter Real Asymptotics
open scoped Topology

/-- All numerical tests for the rough-prime cube progression hold
uniformly over the displayed growing range of steps. -/
theorem eventually_uniform_polynomial_cutoffs_linear (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → 8000*(c : ℝ)*(D : ℝ) ≤ Real.log n →
      let k := n / (D*c)
      1 ≤ k ∧ 1000 ≤ Real.log k ∧
        64000 ≤ (k : ℝ)^(2/5 : ℝ) ∧ 2 ≤ (k : ℝ)^(9/10 : ℝ) ∧
        65536*(D : ℝ)^3 < (k : ℝ)^(1/2 : ℝ) ∧
        (n.primeCounting : ℝ) ≤ (k : ℝ)/1000 := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsmall₁ : (fun x : ℝ => (Real.log x)^1) =o[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((1 : ℕ) : ℝ) (s := (1/2 : ℝ)) (by norm_num))
  have hsmall₃ : (fun x : ℝ => (Real.log x)^3) =o[atTop]
      (fun x : ℝ => x^(1/4 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (s := (1/4 : ℝ)) (by norm_num))
  have hstep := (hsmall₁.bound (by positivity : (0 : ℝ) < 1/(2*(c : ℝ)))).filter_mono hcast
  have hcubic := (hsmall₃.bound (by norm_num : (0 : ℝ) < 1/131072)).filter_mono hcast
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop
    (max 2000 ((8000*(c : ℝ))^2))
  have hgrow₁ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hcast).eventually_ge_atTop 64000
  have hgrow₂ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).comp hcast).eventually_ge_atTop 2
  have hcount := (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1)).filter_mono hcast
  filter_upwards [hstep, hcubic, hlog, hgrow₁, hgrow₂, hcount,
    eventually_ge_atTop (1 : ℕ)] with n hstep hcubic hlog hgrow₁ hgrow₂ hcount hn
  intro D hD hprimeScale
  dsimp only
  let k := n/(D*c)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hu2000 : (2000 : ℝ) ≤ Real.log n := (le_max_left ..).trans hlog
  have hu : 0 < Real.log n := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hDle : (D : ℝ) ≤ Real.log n := by
    calc
      (D : ℝ) = 1*(D : ℝ) := by ring
      _ ≤ (8000*(c : ℝ))*(D : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hc1]) hD0.le
      _ ≤ _ := hprimeScale
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hrootSquare : Real.sqrt (n : ℝ)*Real.sqrt (n : ℝ) = n := by
    nlinarith [Real.sq_sqrt hn0.le]
  change ‖(Real.log (n : ℝ))^1‖ ≤
    (1/(2*(c : ℝ)))*‖(n : ℝ)^(1/2 : ℝ)‖ at hstep
  rw [pow_one, Real.norm_of_nonneg hu.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hstep
  have hstep' : 2*(c : ℝ)*Real.log n ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2*(c : ℝ) by positivity)
    calc
      _ ≤ (2*(c : ℝ))*((1/(2*(c : ℝ)))*(n : ℝ)^(1/2 : ℝ)) := hh
      _ = _ := by field_simp
  have hstepD : 2*(D : ℝ)*(c : ℝ) ≤ Real.sqrt (n : ℝ) := by
    nlinarith only [hstep', mul_le_mul_of_nonneg_left hDle hcR.le]
  have hmcR : (D*c : ℕ) ≤ n := by
    have hsqle : Real.sqrt (n : ℝ) ≤ n := by
      nlinarith only [hn1, hrootSquare, hsqrt]
    have hDc : ((D*c : ℕ) : ℝ) ≤ n := by
      push_cast
      nlinarith only [hstepD, hsqle, mul_pos hD0 hcR]
    exact_mod_cast hDc
  have hmc : 0 < D*c := Nat.mul_pos hD hc
  have hk : 1 ≤ k := Nat.div_pos hmcR hmc
  have hfloor : n ≤ 2*(D*c)*k := by
    have hmle : D*c ≤ (D*c)*k := Nat.le_mul_of_pos_right (D*c) hk
    have hrem := Nat.mod_lt n hmc
    have he := Nat.mod_add_div n (D*c)
    change n%(D*c)+(D*c)*k=n at he
    have hh : n ≤ (D*c)*k+(D*c)*k := by omega
    nlinarith only [hh]
  have hfloorR : (n : ℝ) ≤ 2*(D : ℝ)*(c : ℝ)*(k : ℝ) := by
    have hh : (n : ℝ) ≤ 2*((D : ℝ)*(c : ℝ))*(k : ℝ) := by exact_mod_cast hfloor
    nlinarith only [hh]
  have hksqrt : Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
    apply le_of_mul_le_mul_left (a := Real.sqrt (n : ℝ)) _ hsqrt
    calc
      Real.sqrt (n : ℝ)*Real.sqrt (n : ℝ) = n := hrootSquare
      _ ≤ 2*(D : ℝ)*(c : ℝ)*(k : ℝ) := hfloorR
      _ ≤ _ := mul_le_mul_of_nonneg_right hstepD (Nat.cast_nonneg k)
  have hlogk : 1000 ≤ Real.log k := by
    have hh := Real.log_le_log hsqrt hksqrt
    rw [Real.log_sqrt hn0.le] at hh
    linarith
  have hrootPow (r : ℝ) : (Real.sqrt (n : ℝ))^r = (n : ℝ)^((1/2 : ℝ)*r) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
  have hg₁ : 64000 ≤ (k : ℝ)^(2/5 : ℝ) := by
    have hh := Real.rpow_le_rpow hsqrt.le hksqrt (by norm_num : (0 : ℝ) ≤ 2/5)
    rw [hrootPow] at hh
    norm_num only [show (1/2 : ℝ)*(2/5)=1/5 by norm_num] at hh
    exact hgrow₁.trans hh
  have hg₂ : 2 ≤ (k : ℝ)^(9/10 : ℝ) := by
    have hh := Real.rpow_le_rpow hsqrt.le hksqrt (by norm_num : (0 : ℝ) ≤ 9/10)
    rw [hrootPow] at hh
    norm_num only [show (1/2 : ℝ)*(9/10)=9/20 by norm_num] at hh
    exact hgrow₂.trans hh
  have hg₃ : 65536*(D : ℝ)^3 < (k : ℝ)^(1/2 : ℝ) := by
    change ‖(Real.log (n : ℝ))^3‖ ≤ (1/131072)*‖(n : ℝ)^(1/4 : ℝ)‖ at hcubic
    rw [Real.norm_of_nonneg (pow_nonneg hu.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hcubic
    have hh := Real.rpow_le_rpow hsqrt.le hksqrt (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [hrootPow] at hh
    norm_num only [show (1/2 : ℝ)*(1/2)=1/4 by norm_num] at hh
    have hd := pow_le_pow_left₀ hD0.le hDle 3
    have hp := Real.rpow_pos_of_pos hn0 (1/4 : ℝ)
    nlinarith only [hcubic, hh, hd, hp]
  have hπ : (n.primeCounting : ℝ) ≤ 4*(n : ℝ)/Real.log n := by
    change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤
      (Real.log 4+1)*(n : ℝ)/Real.log n at hcount
    rw [Nat.floor_natCast] at hcount
    apply hcount.trans
    apply div_le_div_of_nonneg_right _ hu.le
    have hfour : Real.log 4+1 ≤ (4 : ℝ) := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    exact mul_le_mul_of_nonneg_right hfour hn0.le
  have hπk : (n.primeCounting : ℝ) ≤ (k : ℝ)/1000 := by
    calc
      _ ≤ 4*(n : ℝ)/Real.log n := hπ
      _ ≤ 4*(n : ℝ)/(8000*(c : ℝ)*(D : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprimeScale
      _ = (n : ℝ)/(2000*(D : ℝ)*(c : ℝ)) := by field_simp; ring
      _ ≤ (2*(D : ℝ)*(c : ℝ)*(k : ℝ))/(2000*(D : ℝ)*(c : ℝ)) :=
        div_le_div_of_nonneg_right hfloorR (by positivity)
      _ = _ := by field_simp; ring
  exact ⟨hk, hlogk, hg₁, hg₂, hg₃, hπk⟩

/-- The original fourth-power cutoff follows from the stronger linear
budget after one further threshold depending only on the fixed `c`. -/
theorem eventually_uniform_polynomial_cutoffs (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → (D : ℝ)^4 ≤ Real.log n →
      let k := n / (D*c)
      1 ≤ k ∧ 1000 ≤ Real.log k ∧
        64000 ≤ (k : ℝ)^(2/5 : ℝ) ∧ 2 ≤ (k : ℝ)^(9/10 : ℝ) ∧
        65536*(D : ℝ)^3 < (k : ℝ)^(1/2 : ℝ) ∧
        (n.primeCounting : ℝ) ≤ (k : ℝ)/1000 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop
    ((8000*(c : ℝ))^2)
  filter_upwards [eventually_uniform_polynomial_cutoffs_linear c hc, hlog]
    with n hcut hlarge
  change (8000*(c : ℝ))^2 ≤ Real.log (n : ℝ) at hlarge
  intro D hD hDfour
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDtwo : (D : ℝ)^2 ≤ Real.log n :=
    (pow_le_pow_right₀ hD1 (by decide : 2 ≤ 4)).trans hDfour
  have hscale : 8000*(c : ℝ)*(D : ℝ) ≤ Real.log n := by
    nlinarith [sq_nonneg (8000*(c : ℝ)-(D : ℝ))]
  exact hcut D hD hscale

end Laguerre
