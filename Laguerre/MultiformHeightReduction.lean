import Laguerre.MultiformProperRank
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Height reduction from multiform subgroup bounds

A coarse form of the primitive-basis product bound is sufficient for
fixed-rank induction. The derivative binomial absorbs all powers of the
degree scale except the rank defect; the remaining logarithmic parameter
can be absorbed into a fixed larger logarithmic exponent.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module Work.BW
open scoped Classical

theorem pow_le_choose_mul_factorial {H : ℝ} (hH : 0≤H) (T k : ℕ)
    (hHT : H≤T) : H^k≤(((T+k).choose k : ℕ) : ℝ)*(k.factorial : ℝ) := by
  have hh := Nat.pow_le_choose (α:=ℝ) k (T+k)
  have he : T+k+1-k=T+1 := by omega
  rw [he] at hh
  have hfac : (0 : ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hm := (div_le_iff₀ hfac).mp hh
  apply le_trans _ hm
  exact pow_le_pow_left₀ hH (hHT.trans (by exact_mod_cast Nat.le_succ T)) _

/-- Coarse height-product reduction. The exact grid gain is discarded;
this costs at most two fixed powers of the logarithmic parameter later. -/
theorem short_basis_product_le_coarse {r q ρ : ℕ}
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hρ : ρ≤r) (hell : (restriction c M).rank≤ρ)
    (ε : Bool) {H h D0 Z : ℝ} (hH : 0<H) (hh : 1≤h)
    (hD0 : D0≤H*h) (hZ : 0≤Z) (S T : ℕ) (hHT : H≤T)
    (hbound : (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1)*Z ≤
      shortBasisFactor r ρ*((r+1).factorial : ℝ)*(if ε then 1 else D0)*H^ρ) :
    Z≤shortBasisFactor r ρ*((r+1).factorial : ℝ)^2*h*H^(ρ-(restriction c M).rank) := by
  let ell := (restriction c M).rank
  let C := shortBasisFactor r ρ*((r+1).factorial : ℝ)
  have hC : 0≤C := by unfold C shortBasisFactor; positivity
  have hdrop : (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*Z ≤
      C*(if ε then 1 else D0)*H^ρ := by
    apply le_trans _ hbound
    have hh' : (1 : ℝ)≤S+1 := by have := Nat.cast_nonneg (α:=ℝ) S; linarith
    have hm := mul_le_mul_of_nonneg_left hh'
      (show 0≤(((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*Z by positivity)
    nlinarith only [hm]
  have hpρ : H^ρ=H^ell*H^(ρ-ell) := by rw [←pow_add,Nat.add_sub_of_le hell]
  have hfac (k : ℕ) (hk : k≤r+1) : (k.factorial : ℝ)≤(r+1).factorial := by
    exact_mod_cast Nat.factorial_le hk
  cases ε with
  | true =>
      rw [(ellW_directions c M).1] at hdrop
      simp only [↓reduceIte,mul_one] at hdrop
      have hp := mul_le_mul_of_nonneg_right (pow_le_choose_mul_factorial hH.le T ell hHT) hZ
      have hm := mul_le_mul_of_nonneg_left hdrop
        (show 0≤(ell.factorial : ℝ) by positivity)
      have hhZ : H^ell*Z≤H^ell*(C*(ell.factorial : ℝ)*H^(ρ-ell)) := by
        rw [hpρ] at hm
        nlinarith only [hp,hm]
      have hcancel := (_root_.mul_le_mul_iff_right₀ (pow_pos hH ell)).mp hhZ
      apply hcancel.trans
      have hfact := hfac ell (by dsimp only [ell]; omega)
      have hf1 := mul_le_mul_of_nonneg_left hfact hC
      have hf2 := mul_le_mul_of_nonneg_left hh
        (show 0≤C*((r+1).factorial : ℝ) by positivity)
      have hb : C*(ell.factorial : ℝ)≤C*((r+1).factorial : ℝ)*h := by nlinarith only [hf1,hf2]
      have hb' := mul_le_mul_of_nonneg_right hb (pow_pos hH (ρ-ell)).le
      simpa only [C,ell,pow_two,mul_assoc] using hb'
  | false =>
      rw [(ellW_directions c M).2] at hdrop
      simp only [Bool.false_eq_true,↓reduceIte] at hdrop
      have hp := mul_le_mul_of_nonneg_right (pow_le_choose_mul_factorial hH.le T (ell+1) hHT) hZ
      have hm := mul_le_mul_of_nonneg_left hdrop
        (show 0≤((ell+1).factorial : ℝ) by positivity)
      have hd := mul_le_mul_of_nonneg_left hD0
        (show 0≤((ell+1).factorial : ℝ)*C*H^ρ by positivity)
      have hhZ : H^(ell+1)*Z≤H^(ell+1)*(C*((ell+1).factorial : ℝ)*h*H^(ρ-ell)) := by
        rw [hpρ] at hm hd
        rw [pow_succ] at hp ⊢
        nlinarith only [hp,hm,hd]
      have hcancel := (_root_.mul_le_mul_iff_right₀ (pow_pos hH (ell+1))).mp hhZ
      apply hcancel.trans
      have hfact := hfac (ell+1) (by dsimp only [ell]; omega)
      have hb := mul_le_mul_of_nonneg_left hfact (show 0≤C*h*H^(ρ-ell) by positivity)
      simpa only [C,ell,pow_two,mul_assoc,mul_left_comm,mul_comm] using hb

/-- Taking a positive integral root preserves a polynomial upper bound. -/
theorem geometric_root_le_of_pow_bound {n : ℕ} (hn : 1≤n)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x≤y^n) :
    x^(1/(n : ℝ))≤y := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by omega : n≠0)).mp
  simpa only [one_div,Real.rpow_inv_natCast_pow hx (by omega : n≠0)] using hxy

/-- A single extra parameter factor in a height product costs at most
one parameter factor after taking the relevant root. -/
theorem geometric_root_le_of_coarse_product {n : ℕ} (hn : 1≤n)
    {Z C H h : ℝ} (hZ : 0≤Z) (hC : 1≤C) (hH : 0≤H) (hh : 1≤h)
    (hbound : Z≤C*h*H^n) : Z^(1/(n : ℝ))≤C*H*h := by
  apply geometric_root_le_of_pow_bound hn hZ (by positivity)
  apply hbound.trans
  have hCh : 1≤C*h := one_le_mul_of_one_le_of_one_le hC hh
  have hp : C*h≤(C*h)^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hCh hn
  have hm := mul_le_mul_of_nonneg_right hp (pow_nonneg hH n)
  simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using hm

/-- The integer degree scale has at most one extra logarithmic parameter
factor relative to the original geometric-mean height. -/
theorem height_scale_le_geometric_mean {t : ℕ} (ht : 1≤t)
    {H Ω V h : ℝ} (hH : 0≤H) (hΩ : 0≤Ω) (hV : 1≤V) (hh : 1≤h)
    (hbound : H^t≤V*Ω*h) : H≤V*Ω^(1/(t : ℝ))*h := by
  have hroot : H≤(V*Ω*h)^(1/(t : ℝ)) := by
    apply (pow_le_pow_iff_left₀ hH (Real.rpow_nonneg (by positivity) _) (by omega : t≠0)).mp
    simpa only [one_div,Real.rpow_inv_natCast_pow (show 0≤V*Ω*h by positivity) (by omega : t≠0)] using hbound
  apply hroot.trans
  apply geometric_root_le_of_pow_bound ht (by positivity) (by positivity)
  have hVh : 1≤V*h := one_le_mul_of_one_le_of_one_le hV hh
  have hp : V*h≤(V*h)^t := by
    simpa only [pow_one] using pow_le_pow_right₀ hVh ht
  have hm := mul_le_mul_of_nonneg_right hp hΩ
  have he : (Ω^(1/(t : ℝ)))^t=Ω := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow hΩ (by omega : t≠0)
  simpa only [mul_pow,he,mul_assoc,mul_comm,mul_left_comm] using hm

end Laguerre.Multiform
