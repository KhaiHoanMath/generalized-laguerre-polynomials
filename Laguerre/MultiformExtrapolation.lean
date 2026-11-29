import BakerWustholz.BWPublic009

/-!
# Signed-grid analytic extrapolation

The general Baker–Wüstholz contour interpolation theorem is specialized to
an integer grid with circles of radius one quarter and a target disk of
twice the interpolation radius. Explicit Blaschke-product estimates remove
all geometric side conditions. A rationally discrete target value must
vanish when the entire interpolation function is sufficiently close to it.

The analytic growth, Taylor bounds, and numerical inequalities remain
explicit hypotheses to be supplied by the auxiliary-polynomial argument.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Work.BW
open scoped Classical

/-- An explicit circle-product ratio for the signed integer grid. -/
def gridRatioBound (S : ℕ) (L : ℝ) : ℝ :=
  (2*Real.pi*(1/4 : ℝ))⁻¹ * (1-(1/4 : ℝ))⁻¹^2 * (S : ℝ)^2 *
    Real.exp (2*S) * (max 1 (L/S))^(2*S+1)

theorem gridRatioBound_pos {S : ℕ} (hS : 1 ≤ S) (L : ℝ) :
    0 < gridRatioBound S L := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  unfold gridRatioBound
  positivity

/-- An entire function with a separated nonzero value at a new integer
cannot have simultaneously small Taylor coefficients on a signed grid
and small boundary growth. All geometric product estimates are explicit. -/
theorem integer_grid_extrapolation_contradiction
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (s : ℤ) (hsL : |(s : ℝ)| ≤ L) (hsS : (S : ℝ) < |(s : ℝ)|)
    (U V G : ℝ)
    (hvalue : Real.exp (-G) ≤ ‖f s‖)
    (hU : ∀ z : ℂ, ‖z‖ = 2*L → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+2*Real.log 2 < (Tp+1 : ℝ)*(2*S+1)*Real.log 2)
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1)) + V+G+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2) : False := by
  let Z : Finset ℤ := Finset.Icc (-(S : ℤ)) S
  have hL : 0 < L := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hZmem (l : ℤ) (hl : l ∈ Z) : |l| ≤ S := by
    have hh := Finset.mem_Icc.mp hl
    exact abs_le.mpr hh
  have hZcard : (Z.card : ℝ) = 2*S+1 := by
    have hc : Z.card = 2*S+1 := by
      simp only [Z,Int.card_Icc]
      omega
    exact_mod_cast hc
  have hgeom (l : ℤ) (hl : l ∈ Z) : ((|l| : ℤ) : ℝ)+(1/4 : ℝ) < 2*L := by
    have hh : ((|l| : ℤ) : ℝ) ≤ S := by exact_mod_cast hZmem l hl
    linarith
  have hdist (l : ℤ) (hl : l ∈ Z) : (1 : ℝ) ≤ ‖(s : ℂ)-l‖ := by
    have hne : s-l ≠ 0 := by
      intro hz
      have he : s = l := sub_eq_zero.mp hz
      have hh : |(s : ℝ)| ≤ S := by
        rw [he]
        exact_mod_cast hZmem l hl
      linarith
    have hh : (1 : ℝ) ≤ |((s-l : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [←Int.cast_sub,Complex.norm_intCast]
    exact hh
  have hUrel (z : ℂ) (hz : ‖z‖ = 2*L) : ‖f z‖ ≤ ‖f s‖*Real.exp (U+G) := by
    calc
      _ ≤ Real.exp U := hU z hz
      _ = Real.exp (-G)*Real.exp (U+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hVrel (l : ℤ) (hl : l ∈ Z) (m : ℕ) (hm : m ≤ Tp) :
      ‖taylorC f m l‖ ≤ ‖f s‖*Real.exp (V+G) := by
    calc
      _ ≤ Real.exp V := hV l (hZmem l hl) m hm
      _ = Real.exp (-G)*Real.exp (V+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hprod (z : ℂ) : (∏ l ∈ Z, bfac (2*L) l z^(Tp+1)) = (bprod (2*L) S z)^(Tp+1) := by
    rw [Finset.prod_pow]
    rfl
  have hb : ‖bprod (2*L) S (s : ℂ)‖ ≤ (1/2 : ℝ)^(2*S+1) := by
    have hh := (bprod_real_le (2*L) S (by linarith) (s : ℝ) (by linarith : |(s : ℝ)| ≤ 2*L)).1
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (div_le_iff₀ (by linarith : 0 < 2*L)).mpr (by
      have hm : max |(s : ℝ)| (S : ℝ) ≤ L := max_le hsL (by linarith)
      nlinarith)
  have hW : ‖∏ l ∈ Z, bfac (2*L) l (s : ℂ)^(Tp+1)‖ ≤
      Real.exp (-((Tp+1 : ℝ)*(2*S+1)*Real.log 2)) := by
    rw [hprod,norm_pow]
    calc
      _ ≤ ((1/2 : ℝ)^(2*S+1))^(Tp+1) := pow_le_pow_left₀ (norm_nonneg _) hb _
      _ = Real.exp (-((Tp+1 : ℝ)*(2*S+1)*Real.log 2)) := by
        have he : (1/2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
        rw [he,←Real.exp_nat_mul,←Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hY (l : ℤ) (hl : l ∈ Z) (z : ℂ) (hz : ‖z-l‖ = (1/4 : ℝ)) :
      ‖∏ l' ∈ Z, bfac (2*L) l' (s : ℂ)^(Tp+1)‖ ≤
      ‖∏ l' ∈ Z, bfac (2*L) l' z^(Tp+1)‖ *
        Real.exp ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) := by
    have hh := bprod_ratio24 (2*L) (1/4) (by norm_num) (by norm_num) S hS
      (by linarith) l (hZmem l hl) z hz (s : ℝ) (by linarith)
    have hratio : (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2*(S : ℝ)^2*
        Real.exp (2*S)*(max 1 (|(s : ℝ)|/S))^(2*S+1) ≤ gridRatioBound S L := by
      unfold gridRatioBound
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity)
          (max_le_max_left _ (div_le_div_of_nonneg_right hsL hS'.le)) _
      · positivity
    have hh' : ‖bprod (2*L) S (s : ℂ)‖ ≤ ‖bprod (2*L) S z‖*gridRatioBound S L :=
      hh.trans (mul_le_mul_of_nonneg_left hratio (norm_nonneg _))
    rw [hprod,hprod,norm_pow,norm_pow]
    calc
      _ ≤ (‖bprod (2*L) S z‖*gridRatioBound S L)^(Tp+1) :=
        pow_le_pow_left₀ (norm_nonneg _) hh' _
      _ = _ := by
        rw [mul_pow]
        congr 1
        rw [show (Tp : ℝ)+1 = ((Tp+1 : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul,Real.exp_log (gridRatioBound_pos hS L)]
  have h1 : Real.log (2*L/L)+(U+G)-((Tp+1 : ℝ)*(2*S+1)*Real.log 2) < -Real.log 2 := by
    rw [mul_div_cancel_right₀ _ hL.ne']
    linarith
  have h2 : Real.log ((Z.card : ℝ)*(Tp+1))+Real.log ((1/4 : ℝ)/(1-1/4))+(V+G)+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2 := by
    rw [hZcard]
    have hh : Real.log ((1/4 : ℝ)/(1-1/4)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hz := extrap_core f hf (2*L) (1/4) 1 L (by norm_num) (by norm_num)
    Z hgeom Tp (s : ℂ) hL (by simpa only [Complex.norm_intCast] using (show |(s : ℝ)|+L ≤ 2*L by linarith))
    (by norm_num) hdist (U+G) (V+G) ((Tp+1 : ℝ)*(2*S+1)*Real.log 2)
    ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) hUrel hVrel hW hY h1 h2
  rw [hz,norm_zero] at hvalue
  exact (not_le_of_gt (Real.exp_pos _)) hvalue

/-- A coarse bound suffices for the multiform construction: the logarithm
of the circle-product ratio grows at most linearly in the target radius. -/
theorem log_gridRatioBound_le_four_mul {S : ℕ} (hS : 1 ≤ S)
    {L : ℝ} (hSL : (S : ℝ) ≤ L) : Real.log (gridRatioBound S L) ≤ 4*L := by
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := by linarith
  have hL : 0 < L := lt_of_lt_of_le hS0 hSL
  have hr : 1 ≤ L/S := (le_div_iff₀ hS0).mpr (by simpa using hSL)
  have hr0 : 0 < L/S := by positivity
  have hp : 0 < (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2 := by positivity
  have hp4 : (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2 ≤ 4 := by
    have hπ := Real.pi_gt_three
    have hπ0 := Real.pi_pos
    field_simp
    nlinarith
  have hlogp : Real.log ((2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2) ≤ 2 := by
    have hh := Real.log_le_log hp hp4
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    rw [hlog4] at hh
    linarith
  have hlogS := Real.log_le_sub_one_of_pos hS0
  have hlogr := Real.log_le_sub_one_of_pos hr0
  have hlogr0 := Real.log_nonneg hr
  have hSr : (S : ℝ)*Real.log (L/S) ≤ L-S := by
    have hh := mul_le_mul_of_nonneg_left hlogr hS0.le
    have he : (S : ℝ)*(L/S-1) = L-S := by field_simp
    exact hh.trans_eq he
  have hexp : Real.log (gridRatioBound S L) =
      Real.log ((2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2)+
      2*Real.log S+2*S+(2*S+1)*Real.log (L/S) := by
    unfold gridRatioBound
    rw [max_eq_right hr,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul hp.ne' (pow_ne_zero _ hS0.ne'),Real.log_exp,Real.log_pow,Real.log_pow]
    push_cast
    ring
  rw [hexp]
  have hlast : (2*(S : ℝ)+1)*Real.log (L/S) ≤ 3*(L-S) := by
    have hh := mul_le_mul_of_nonneg_right (show 2*(S : ℝ)+1 ≤ 3*S by linarith) hlogr0
    nlinarith only [hh,hSr]
  nlinarith only [hlogp,hlogS,hlast,hSL]

/-- Extrapolation forces a discrete target value to vanish when its
perturbation is smaller than half the available arithmetic gap. -/
theorem integer_grid_discrete_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (s : ℤ) (hsL : |(s : ℝ)| ≤ L) (hsS : (S : ℝ) < |(s : ℝ)|)
    (g : ℂ) (U V G : ℝ)
    (hgap : g ≠ 0 → Real.exp (-G) ≤ ‖g‖)
    (hclose : ‖f s-g‖ ≤ Real.exp (-G)/2)
    (hU : ∀ z : ℂ, ‖z‖ = 2*L → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+3*Real.log 2 < (Tp+1 : ℝ)*(2*S+1)*Real.log 2)
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1))+V+G+Real.log 2+
      4*(Tp+1 : ℝ)*L < -Real.log 2) : g = 0 := by
  by_contra hne
  have hvalue : Real.exp (-(G+Real.log 2)) ≤ ‖f s‖ := by
    have he : Real.exp (-(G+Real.log 2)) = Real.exp (-G)/2 := by
      rw [neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num)]
      ring
    rw [he]
    have htriangle : ‖g‖ ≤ ‖f s-g‖+‖f s‖ := by
      calc
        ‖g‖ = ‖(g-f s)+f s‖ := by rw [sub_add_cancel]
        _ ≤ ‖g-f s‖+‖f s‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    linarith [hgap hne]
  apply integer_grid_extrapolation_contradiction f hf S Tp hS L hSL s hsL hsS
    U V (G+Real.log 2) hvalue hU hV
  · linarith
  · have hratio := log_gridRatioBound_le_four_mul hS (by linarith : (S : ℝ) ≤ L)
    have hm := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (Tp+1 : ℝ) by positivity)
    nlinarith only [hinner,hm]

/-- An independent outer radius retains the full logarithmic damping of the
Blaschke product. This version is useful for thin exponential slabs. -/
theorem integer_grid_extrapolation_contradiction_radius
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (s : ℤ) (hsL : |(s : ℝ)| ≤ L) (hsS : (S : ℝ) < |(s : ℝ)|)
    (U V G : ℝ)
    (hvalue : Real.exp (-G) ≤ ‖f s‖)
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
  have hdist (l : ℤ) (hl : l ∈ Z) : (1 : ℝ) ≤ ‖(s : ℂ)-l‖ := by
    have hne : s-l ≠ 0 := by
      intro hz
      have he : s = l := sub_eq_zero.mp hz
      have hh : |(s : ℝ)| ≤ S := by
        rw [he]
        exact_mod_cast hZmem l hl
      linarith
    have hh : (1 : ℝ) ≤ |((s-l : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [←Int.cast_sub,Complex.norm_intCast]
    exact hh
  have hUrel (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ ‖f s‖*Real.exp (U+G) := by
    calc
      _ ≤ Real.exp U := hU z hz
      _ = Real.exp (-G)*Real.exp (U+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hVrel (l : ℤ) (hl : l ∈ Z) (m : ℕ) (hm : m ≤ Tp) :
      ‖taylorC f m l‖ ≤ ‖f s‖*Real.exp (V+G) := by
    calc
      _ ≤ Real.exp V := hV l (hZmem l hl) m hm
      _ = Real.exp (-G)*Real.exp (V+G) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
  have hprod (z : ℂ) : (∏ l ∈ Z, bfac R l z^(Tp+1)) = (bprod R S z)^(Tp+1) := by
    rw [Finset.prod_pow]
    rfl
  have hb : ‖bprod R S (s : ℂ)‖ ≤ (L/R)^(2*S+1) := by
    have hh := (bprod_real_le R S (by linarith) (s : ℝ) (by linarith : |(s : ℝ)| ≤ R)).1
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact div_le_div_of_nonneg_right (max_le hsL (by linarith)) hR.le
  have hW : ‖∏ l ∈ Z, bfac R l (s : ℂ)^(Tp+1)‖ ≤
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
      ‖∏ l' ∈ Z, bfac R l' (s : ℂ)^(Tp+1)‖ ≤
      ‖∏ l' ∈ Z, bfac R l' z^(Tp+1)‖ *
        Real.exp ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) := by
    have hh := bprod_ratio24 R (1/4) (by norm_num) (by norm_num) S hS
      (by linarith) l (hZmem l hl) z hz (s : ℝ) (by linarith)
    have hratio : (2*Real.pi*(1/4 : ℝ))⁻¹*(1-(1/4 : ℝ))⁻¹^2*(S : ℝ)^2*
        Real.exp (2*S)*(max 1 (|(s : ℝ)|/S))^(2*S+1) ≤ gridRatioBound S L := by
      unfold gridRatioBound
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity)
          (max_le_max_left _ (div_le_div_of_nonneg_right hsL hS'.le)) _
      · positivity
    have hh' : ‖bprod R S (s : ℂ)‖ ≤ ‖bprod R S z‖*gridRatioBound S L :=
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
  have h2 : Real.log ((Z.card : ℝ)*(Tp+1))+Real.log ((1/4 : ℝ)/(1-1/4))+(V+G)+
      (Tp+1 : ℝ)*Real.log (gridRatioBound S L) < -Real.log 2 := by
    rw [hZcard]
    have hh : Real.log ((1/4 : ℝ)/(1-1/4)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hz := extrap_core f hf R (1/4) 1 (R/2) (by norm_num) (by norm_num)
    Z hgeom Tp (s : ℂ) (by linarith : 0<R/2)
      (by simpa only [Complex.norm_intCast] using (show |(s : ℝ)|+R/2 ≤ R by linarith))
    (by norm_num) hdist (U+G) (V+G) ((Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))
    ((Tp+1 : ℝ)*Real.log (gridRatioBound S L)) hUrel hVrel hW hY h1 h2
  rw [hz,norm_zero] at hvalue
  exact (not_le_of_gt (Real.exp_pos _)) hvalue


/-- Discrete-value extrapolation with a freely chosen outer radius. -/
theorem integer_grid_discrete_zero_radius
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S Tp : ℕ) (hS : 1 ≤ S) (L : ℝ) (hSL : (S : ℝ)+1 ≤ L)
    (R : ℝ) (hRL : 2*L ≤ R)
    (s : ℤ) (hsL : |(s : ℝ)| ≤ L) (hsS : (S : ℝ) < |(s : ℝ)|)
    (g : ℂ) (U V G : ℝ)
    (hgap : g ≠ 0 → Real.exp (-G) ≤ ‖g‖)
    (hclose : ‖f s-g‖ ≤ Real.exp (-G)/2)
    (hU : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp U)
    (hV : ∀ l : ℤ, |l| ≤ S → ∀ m ≤ Tp, ‖taylorC f m l‖ ≤ Real.exp V)
    (houter : U+G+3*Real.log 2 < (Tp+1 : ℝ)*(2*S+1)*Real.log (R/L))
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1))+V+G+Real.log 2+
      4*(Tp+1 : ℝ)*L < -Real.log 2) : g = 0 := by
  by_contra hne
  have hvalue : Real.exp (-(G+Real.log 2)) ≤ ‖f s‖ := by
    have he : Real.exp (-(G+Real.log 2)) = Real.exp (-G)/2 := by
      rw [neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num)]
      ring
    rw [he]
    have htriangle : ‖g‖ ≤ ‖f s-g‖+‖f s‖ := by
      calc
        ‖g‖ = ‖(g-f s)+f s‖ := by rw [sub_add_cancel]
        _ ≤ ‖g-f s‖+‖f s‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    linarith [hgap hne]
  apply integer_grid_extrapolation_contradiction_radius f hf S Tp hS L hSL R hRL s hsL hsS
    U V (G+Real.log 2) hvalue hU hV
  · linarith
  · have hratio := log_gridRatioBound_le_four_mul hS (by linarith : (S : ℝ) ≤ L)
    have hm := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (Tp+1 : ℝ) by positivity)
    nlinarith only [hinner,hm]


end Laguerre.Multiform
