import Laguerre.MultiformExtrapolation
import BakerWustholz.BWPublic011

/-!
# Interpolation geometry for the scalar dyadic argument

Integer and odd-integer grids are treated with a freely chosen outer radius.
A target may be a half-integer, so its separation from the grid is retained
explicitly. The product estimates are the proved Blaschke estimates of the
vendored analytic development.
-/

noncomputable section
namespace Laguerre.Slab
open Finset Work.BW Laguerre.Multiform
open scoped Classical

theorem real_target_grid_extrapolation_contradiction
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (x : ℝ) (hxL : |x| ≤ L)
    (hsep : ∀ l : ℤ, |l| ≤ S → (1/2 : ℝ) ≤ |x-l|)
    (U V G : ℝ)
    (hvalue : Real.exp (-G) ≤ ‖f x‖)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+2*Real.log 2 < (Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1)) + V+G+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2) : False := by
  let Z : Finset ℤ := Finset.Icc (-(S : ℤ)) S
  have hL : 0 < L := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have hR : 0 < R := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hZmem (l : ℤ) (hl : l ∈ Z) : |l| ≤ S := by
    have hh := Finset.mem_Icc.mp hl
    exact abs_le.mpr hh
  have hZcard : (Z.card : ℝ) = 2*S+1 := by
    have hc : Z.card = 2*S+1 := by
      simp only [Z,Int.card_Icc]
      omega
    exact_mod_cast hc
  have hgeom (l : ℤ) (hl : l ∈ Z) : ((|l| : ℤ) : ℝ)+(1/4 : ℝ) < R := by
    have hh : ((|l| : ℤ) : ℝ) ≤ S := by exact_mod_cast hZmem l hl
    linarith
  have hdist (l : ℤ) (hl : l ∈ Z) : (1/2 : ℝ) ≤ ‖(x : ℂ)-l‖ := by
    simpa only [←Complex.ofReal_intCast,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] using hsep l (hZmem l hl)
  have hUrel (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ ‖f x‖*Real.exp (U+G) := by
    calc
      _ ≤ Real.exp U := hU z hz
      _ = Real.exp (-G)*Real.exp (U+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hVrel (l : ℤ) (hl : l ∈ Z) (m : ℕ) (hm : m ≤ Tp) :
      ‖taylorC f m l‖ ≤ ‖f x‖*Real.exp (V+G) := by
    calc
      _ ≤ Real.exp V := hV l (hZmem l hl) m hm
      _ = Real.exp (-G)*Real.exp (V+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hprod (z : ℂ) : (∏ l ∈ Z, bfac R l z^(Tp+1)) = (bprod R S z)^(Tp+1) := by
    rw [Finset.prod_pow]
    rfl
  have hb : ‖bprod R S (x : ℂ)‖ ≤ (L/R)^(2*S+1) := by
    have hh := (bprod_real_le R S (by linarith) x (by linarith : |x| ≤ R)).1
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact div_le_div_of_nonneg_right (max_le hxL (by linarith)) hR.le
  have hW : ‖∏ l ∈ Z, bfac R l (x : ℂ)^(Tp+1)‖ ≤
      Real.exp (-((Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))) := by
    rw [hprod,norm_pow]
    calc
      _ ≤ ((L/R)^(2*S+1))^(Tp+1) := pow_le_pow_left₀ (norm_nonneg _) hb _
      _ = Real.exp (-((Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))) := by
        have he : L/R = Real.exp (-Real.log (R/L)) := by
          rw [Real.exp_neg,Real.exp_log (div_pos hR hL),inv_div]
        rw [he,←Real.exp_nat_mul,←Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hY (l : ℤ) (hl : l ∈ Z) (z : ℂ) (hz : ‖z-l‖ = (1/4 : ℝ)) :
      ‖∏ l' ∈ Z, bfac R l' (x : ℂ)^(Tp+1)‖ ≤
      ‖∏ l' ∈ Z, bfac R l' z^(Tp+1)‖ *
        Real.exp ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) := by
    have hh := bprod_ratio24 R (1/4) (by norm_num) (by norm_num) S hS
      (by linarith) l (hZmem l hl) z hz x (by linarith)
    have hratio : (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2*(S : ℝ)^2*
        Real.exp (2*S)*(max 1 (|x|/S))^(2*S+1) ≤ gridRatioBound S L := by
      unfold gridRatioBound
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity)
          (max_le_max_left _ (div_le_div_of_nonneg_right hxL hS'.le)) _
      · positivity
    have hh' : ‖bprod R S (x : ℂ)‖ ≤ ‖bprod R S z‖*gridRatioBound S L :=
      hh.trans (mul_le_mul_of_nonneg_left hratio (norm_nonneg _))
    rw [hprod,hprod,norm_pow,norm_pow]
    calc
      _ ≤ (‖bprod R S z‖*gridRatioBound S L)^(Tp+1) :=
        pow_le_pow_left₀ (norm_nonneg _) hh' _
      _ = _ := by
        rw [mul_pow]
        congr 1
        rw [show (Tp : ℝ)+1 = ((Tp+1 : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul,Real.exp_log (gridRatioBound_pos hS L)]
  have h1 : Real.log (R/(R/2))+(U+G)-((Tp+1 : ℝ)*(2*S+1)*Real.log (R/L)) < -Real.log 2 := by
    rw [show R/(R/2) = 2 by field_simp]
    linarith
  have h2 : Real.log ((Z.card : ℝ)*(Tp+1))+Real.log ((1/4 : ℝ)/(1/2-1/4))+(V+G)+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2 := by
    rw [hZcard]
    have hh : Real.log ((1/4 : ℝ)/(1/2-1/4)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hz := extrap_core f hf R (1/4) (1/2) (R/2) (by norm_num) (by norm_num)
    Z hgeom Tp (x : ℂ) (by linarith : 0<R/2)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (show |x|+R/2 ≤ R by linarith))
    (by norm_num) hdist (U+G) (V+G) ((Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))
    ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) hUrel hVrel hW hY h1 h2
  rw [hz,norm_zero] at hvalue
  exact (not_le_of_gt (Real.exp_pos _)) hvalue


/-- Circle-product ratio for the odd integer grid of even radius. -/
def oddGridRatioBound (S : ℕ) (L : ℝ) : ℝ :=
  (4*Real.pi*(1/4 : ℝ))⁻¹ * (1-(1/4 : ℝ)/2)⁻¹^2 * (S : ℝ)^2 *
    Real.exp S * (max 1 (L/S))^S

theorem oddGridRatioBound_pos {S : ℕ} (hS : 2 ≤ S) (L : ℝ) :
    0 < oddGridRatioBound S L := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  unfold oddGridRatioBound
  positivity

theorem real_target_odd_grid_extrapolation_contradiction
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 2 ≤ S) (hSeven : Even S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (x : ℝ) (hxL : |x| ≤ L)
    (hsep : ∀ l : ℤ, Odd l → |l| ≤ S → (1/2 : ℝ) ≤ |x-l|)
    (U V G : ℝ)
    (hvalue : Real.exp (-G) ≤ ‖f x‖)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, Odd l → |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+2*Real.log 2 < (Tp+1 : ℝ)*(S)*Real.log (R/L))
    (hinner : Real.log ((S : ℝ)*(Tp+1)) + V+G+
      (Tp+1 : ℝ)*Real.log (oddGridRatioBound S L) < -Real.log 2) : False := by
  let Z : Finset ℤ := (Finset.Icc (-(S : ℤ)) S).filter Odd
  have hL : 0 < L := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have hR : 0 < R := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hZmem (l : ℤ) (hl : l ∈ Z) : |l| ≤ S := by
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
    exact abs_le.mpr hh
  have hZodd (l : ℤ) (hl : l ∈ Z) : Odd l := (Finset.mem_filter.mp hl).2
  have hZcard : (Z.card : ℝ) = S := by
    exact_mod_cast card_filter_odd_Icc hSeven
  have hgeom (l : ℤ) (hl : l ∈ Z) : ((|l| : ℤ) : ℝ)+(1/4 : ℝ) < R := by
    have hh : ((|l| : ℤ) : ℝ) ≤ S := by exact_mod_cast hZmem l hl
    linarith
  have hdist (l : ℤ) (hl : l ∈ Z) : (1/2 : ℝ) ≤ ‖(x : ℂ)-l‖ := by
    simpa only [←Complex.ofReal_intCast,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] using hsep l (hZodd l hl) (hZmem l hl)
  have hUrel (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ ‖f x‖*Real.exp (U+G) := by
    calc
      _ ≤ Real.exp U := hU z hz
      _ = Real.exp (-G)*Real.exp (U+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hVrel (l : ℤ) (hl : l ∈ Z) (m : ℕ) (hm : m ≤ Tp) :
      ‖taylorC f m l‖ ≤ ‖f x‖*Real.exp (V+G) := by
    calc
      _ ≤ Real.exp V := hV l (hZodd l hl) (hZmem l hl) m hm
      _ = Real.exp (-G)*Real.exp (V+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hprod (z : ℂ) : (∏ l ∈ Z, bfac R l z^(Tp+1)) = (bprodOdd R S z)^(Tp+1) := by
    rw [Finset.prod_pow]
    rfl
  have hb : ‖bprodOdd R S (x : ℂ)‖ ≤ (L/R)^(S) := by
    have hh := (bprod_real_le R S (by linarith) x (by linarith : |x| ≤ R)).2 hSeven
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact div_le_div_of_nonneg_right (max_le hxL (by linarith)) hR.le
  have hW : ‖∏ l ∈ Z, bfac R l (x : ℂ)^(Tp+1)‖ ≤
      Real.exp (-((Tp+1 : ℝ)*(S)*Real.log (R/L))) := by
    rw [hprod,norm_pow]
    calc
      _ ≤ ((L/R)^(S))^(Tp+1) := pow_le_pow_left₀ (norm_nonneg _) hb _
      _ = Real.exp (-((Tp+1 : ℝ)*(S)*Real.log (R/L))) := by
        have he : L/R = Real.exp (-Real.log (R/L)) := by
          rw [Real.exp_neg,Real.exp_log (div_pos hR hL),inv_div]
        rw [he,←Real.exp_nat_mul,←Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hY (l : ℤ) (hl : l ∈ Z) (z : ℂ) (hz : ‖z-l‖ = (1/4 : ℝ)) :
      ‖∏ l' ∈ Z, bfac R l' (x : ℂ)^(Tp+1)‖ ≤
      ‖∏ l' ∈ Z, bfac R l' z^(Tp+1)‖ *
        Real.exp ((Tp+1 : ℝ)*Real.log (oddGridRatioBound S L)) := by
    have hh := even_step_Y_bprod_ratio25 R (1/4) (by norm_num) (by norm_num) S hS hSeven
      (by linarith) l (hZodd l hl) (hZmem l hl) z hz x (by linarith)
    have hratio : (4*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ)/2)⁻¹^2*(S : ℝ)^2*
        Real.exp S*(max 1 (|x|/S))^(S) ≤ oddGridRatioBound S L := by
      unfold oddGridRatioBound
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity)
          (max_le_max_left _ (div_le_div_of_nonneg_right hxL hS'.le)) _
      · positivity
    have hh' : ‖bprodOdd R S (x : ℂ)‖ ≤ ‖bprodOdd R S z‖*oddGridRatioBound S L :=
      hh.trans (mul_le_mul_of_nonneg_left hratio (norm_nonneg _))
    rw [hprod,hprod,norm_pow,norm_pow]
    calc
      _ ≤ (‖bprodOdd R S z‖*oddGridRatioBound S L)^(Tp+1) :=
        pow_le_pow_left₀ (norm_nonneg _) hh' _
      _ = _ := by
        rw [mul_pow]
        congr 1
        rw [show (Tp : ℝ)+1 = ((Tp+1 : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul,Real.exp_log (oddGridRatioBound_pos hS L)]
  have h1 : Real.log (R/(R/2))+(U+G)-((Tp+1 : ℝ)*(S)*Real.log (R/L)) < -Real.log 2 := by
    rw [show R/(R/2) = 2 by field_simp]
    linarith
  have h2 : Real.log ((Z.card : ℝ)*(Tp+1))+Real.log ((1/4 : ℝ)/(1/2-1/4))+(V+G)+
      (Tp+1 : ℝ)*Real.log (oddGridRatioBound S L) < -Real.log 2 := by
    rw [hZcard]
    have hh : Real.log ((1/4 : ℝ)/(1/2-1/4)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hz := extrap_core f hf R (1/4) (1/2) (R/2) (by norm_num) (by norm_num)
    Z hgeom Tp (x : ℂ) (by linarith : 0<R/2)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (show |x|+R/2 ≤ R by linarith))
    (by norm_num) hdist (U+G) (V+G) ((Tp+1 : ℝ)*(S)*Real.log (R/L))
    ((Tp+1 : ℝ)*Real.log (oddGridRatioBound S L)) hUrel hVrel hW hY h1 h2
  rw [hz,norm_zero] at hvalue
  exact (not_le_of_gt (Real.exp_pos _)) hvalue


theorem real_target_grid_discrete_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (x : ℝ) (hxL : |x| ≤ L)
    (hsep : ∀ l : ℤ, |l| ≤ S → (1/2 : ℝ) ≤ |x-l|)
    (g : ℂ) (U V G : ℝ)
    (hgap : g ≠ 0 → Real.exp (-G) ≤ ‖g‖)
    (hclose : ‖f x-g‖ ≤ Real.exp (-G)/2)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+3*Real.log 2 < (Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1))+V+G+Real.log 2+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2) : g = 0 := by
  by_contra hne
  have hvalue : Real.exp (-(G+Real.log 2)) ≤ ‖f x‖ := by
    have he : Real.exp (-(G+Real.log 2)) = Real.exp (-G)/2 := by
      rw [neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num)]
      ring
    rw [he]
    have htriangle : ‖g‖ ≤ ‖f x-g‖+‖f x‖ := by
      calc
        ‖g‖ = ‖(g-f x)+f x‖ := by rw [sub_add_cancel]
        _ ≤ ‖g-f x‖+‖f x‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    linarith [hgap hne]
  apply real_target_grid_extrapolation_contradiction f hf S Tp hS L hSL R hRL x hxL hsep
    U V (G+Real.log 2) hvalue hU hV
  · linarith
  · linarith

theorem real_target_odd_grid_discrete_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 2 ≤ S) (hSeven : Even S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (x : ℝ) (hxL : |x| ≤ L)
    (hsep : ∀ l : ℤ, Odd l → |l| ≤ S → (1/2 : ℝ) ≤ |x-l|)
    (g : ℂ) (U V G : ℝ)
    (hgap : g ≠ 0 → Real.exp (-G) ≤ ‖g‖)
    (hclose : ‖f x-g‖ ≤ Real.exp (-G)/2)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, Odd l → |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+3*Real.log 2 < (Tp+1 : ℝ)*(S)*Real.log (R/L))
    (hinner : Real.log ((S : ℝ)*(Tp+1))+V+G+Real.log 2+
      (Tp+1 : ℝ)*Real.log (oddGridRatioBound S L) < -Real.log 2) : g = 0 := by
  by_contra hne
  have hvalue : Real.exp (-(G+Real.log 2)) ≤ ‖f x‖ := by
    have he : Real.exp (-(G+Real.log 2)) = Real.exp (-G)/2 := by
      rw [neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num)]
      ring
    rw [he]
    have htriangle : ‖g‖ ≤ ‖f x-g‖+‖f x‖ := by
      calc
        ‖g‖ = ‖(g-f x)+f x‖ := by rw [sub_add_cancel]
        _ ≤ ‖g-f x‖+‖f x‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    linarith [hgap hne]
  apply real_target_odd_grid_extrapolation_contradiction f hf S Tp hS hSeven L hSL R hRL x hxL hsep
    U V (G+Real.log 2) hvalue hU hV
  · linarith
  · linarith

/-- A half-integer with odd numerator stays at distance at least one half
from every integer, including integers inside the interpolation interval. -/
theorem odd_half_integer_separation (s : ℤ) (hs : Odd s) (l : ℤ) :
    (1/2 : ℝ)≤|(s:ℝ)/2-l| := by
  have hne : s-2*l≠0 := by
    rcases hs with ⟨k,hk⟩
    omega
  have hh : (1:ℝ)≤|((s-2*l:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have heq : (s:ℝ)/2-l=((s-2*l:ℤ):ℝ)/2 := by push_cast; ring
  rw [heq,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem integer_separation_of_ne (s l : ℤ) (hne : s≠l) :
    (1/2 : ℝ)≤|(s:ℝ)-l| := by
  have hh : (1:ℝ)≤|((s-l:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  push_cast at hh
  linarith

theorem oddGridRatioBound_le_gridRatioBound {S : ℕ} (L : ℝ) :
    oddGridRatioBound S L≤gridRatioBound S L := by
  have hc : (4*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ)/2)⁻¹^2≤
      (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2 := by
    have hπ := Real.pi_pos
    field_simp
    nlinarith
  have hb : 1≤max 1 (L/S) := le_max_left _ _
  have hp := pow_le_pow_right₀ hb (show S≤2*S+1 by omega)
  unfold oddGridRatioBound gridRatioBound
  apply mul_le_mul
  · apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    · apply Real.exp_le_exp.mpr
      have : (0:ℝ)≤S := Nat.cast_nonneg _
      linarith
    · positivity
    · positivity
  · exact hp
  · positivity
  · positivity

theorem log_oddGridRatioBound_le_four_mul {S : ℕ} (hS : 2≤S)
    {L : ℝ} (hSL : (S:ℝ)≤L) : Real.log (oddGridRatioBound S L)≤4*L := by
  exact (Real.log_le_log (oddGridRatioBound_pos hS L)
    (oddGridRatioBound_le_gridRatioBound L)).trans
    (log_gridRatioBound_le_four_mul (by omega) hSL)

end Laguerre.Slab
