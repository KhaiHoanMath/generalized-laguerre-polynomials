import Laguerre.MultiformRationalBases
import Laguerre.IntegerKernelProjection

/-!
# The square rational multiform base case

The square case of the simultaneous estimate is elementary. A positive
rational different from one has a logarithm separated from zero by its
height. An invertible integer matrix has determinant of absolute value
at least one. Its adjugate transfers this separation to one of the forms.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Height
open scoped Classical

theorem exp_neg_height_le_log_of_one_lt {a : ℚ} (ha : 1 < a) :
    Real.exp (-logHeight₁ a) ≤ Real.log (a : ℝ) := by
  have ha0 : 0 < a := by linarith
  have haR : (1 : ℝ) < a := by exact_mod_cast ha
  have haR0 : (0 : ℝ) < a := by linarith
  have hn : 0 < a.num := Rat.num_pos.mpr ha0
  have hnR : (0 : ℝ) < a.num := by exact_mod_cast hn
  have hdR : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hnd : (a.den : ℤ) < a.num := by
    have hh : (a.den : ℝ) < a.num := by
      rw [Rat.cast_def] at haR
      exact (one_lt_div hdR).mp haR
    exact_mod_cast hh
  have hgap : (1 : ℝ) ≤ (a.num : ℝ)-(a.den : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ a.num-(a.den : ℤ) by omega)
  have hnumAbs : (a.num.natAbs : ℝ) = (a.num : ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hnR]
  have hdnum : a.den ≤ a.num.natAbs := by
    have hh : (a.den : ℝ) ≤ a.num.natAbs := by rw [hnumAbs]; linarith
    exact_mod_cast hh
  have he : Real.exp (-logHeight₁ a) = 1/(a.num : ℝ) := by
    rw [Rat.logHeight₁_eq_log_max,max_eq_left hdnum,hnumAbs,Real.exp_neg,
      Real.exp_log hnR,one_div]
  rw [he]
  calc
    _ ≤ ((a.num : ℝ)-(a.den : ℝ))/(a.num : ℝ) :=
      div_le_div_of_nonneg_right hgap hnR.le
    _ = 1-(a : ℝ)⁻¹ := by rw [Rat.cast_def,inv_div]; field_simp
    _ ≤ Real.log (a : ℝ) := Real.one_sub_inv_le_log_of_pos haR0

theorem exp_neg_height_le_abs_log {a : ℚ} (ha : 0 < a) (hne : a ≠ 1) :
    Real.exp (-logHeight₁ a) ≤ |Real.log (a : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi : (1 : ℚ) < a⁻¹ := (one_lt_inv₀ ha).mpr hlt
    have hh := exp_neg_height_le_log_of_one_lt hi
    rw [Height.logHeight₁_inv,Rat.cast_inv,Real.log_inv] at hh
    exact hh.trans (neg_le_abs _)
  · exact (exp_neg_height_le_log_of_one_lt hgt).trans (le_abs_self _)

/-- One height is no larger than the geometric mean of all heights. -/
theorem exists_height_le_geometric_mean {r : ℕ} (hr : 1 ≤ r)
    (A : Fin r → ℝ) (hA : ∀ i, 0 < A i) :
    ∃ i, A i ≤ (∏ j,A j)^(1/(r : ℝ)) := by
  let R : ℝ := (∏ j,A j)^(1/(r : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos (Finset.prod_pos (fun j _ => hA j)) _
  have he : R^r = ∏ j,A j := by
    simpa only [R,one_div] using
      Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun j _ => (hA j).le)) (by omega : r ≠ 0)
  by_contra! hh
  have hp : (∏ _j : Fin r,R) < ∏ j,A j :=
    Finset.prod_lt_prod (fun j _ => hR) (fun j _ => (hh j).le)
      ⟨⟨0,by omega⟩,Finset.mem_univ _,hh _⟩
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,he] at hp
  exact lt_irrefl _ hp

/-- An inverse integer matrix has polynomially bounded coordinates,
using the lower bound one for its nonzero determinant. -/
theorem square_integer_coordinates_bound {r : ℕ}
    (b : Matrix (Fin r) (Fin r) ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hcoeff : ∀ i j, |(b i j : ℝ)| ≤ B)
    (x : Fin r → ℝ) (hsmall : ∀ i, |∑ j,(b i j : ℝ)*x j| ≤ δ) :
    ∀ j, |x j| ≤ (r : ℝ)*(r.factorial : ℝ)*B^r*δ := by
  let MQ : Matrix (Fin r) (Fin r) ℚ := b.map (Int.castRingHom ℚ)
  let MR : Matrix (Fin r) (Fin r) ℝ := b.map (Int.castRingHom ℝ)
  have hq : MQ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det MQ).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hb)).ne_zero
  have hdetne : b.det ≠ 0 := by
    intro hz
    exact hq (by rw [show MQ.det = (b.det : ℚ) from
      ((Int.castRingHom ℚ).map_det b).symm,hz,Int.cast_zero])
  have hdet : (1 : ℝ) ≤ |(b.det : ℝ)| := by exact_mod_cast Int.one_le_abs hdetne
  have he : MR.det = (b.det : ℝ) := ((Int.castRingHom ℝ).map_det b).symm
  intro j
  have hh := IntegerKernel.cramer_real_bound b hB hcoeff hδ (MR *ᵥ x) hsmall j
  change |MR.cramer (MR *ᵥ x) j| ≤ _ at hh
  rw [cramer_mulVec_eq,Pi.smul_apply,smul_eq_mul,he,abs_mul] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hdet).trans hh

/-- The square positive-rational case, valid in every positive dimension.
The deliberately generous rank-dependent constant also covers small heights. -/
theorem square_rational_logarithm_estimate {r : ℕ} (hr : 1 ≤ r)
    (a : Fin r → ℚ) (ha : ∀ j, 0 < a j)
    (hind : LinearIndependent ℚ (fun j => Real.log (a j : ℝ)))
    (b : Matrix (Fin r) (Fin r) ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    (A : Fin r → ℝ) (B : ℝ) (hA : ∀ j, 2 ≤ A j) (hB : 4 ≤ B)
    (hheight : ∀ j, logHeight₁ (a j) ≤ A j)
    (hcoeff : ∀ i j, |(b i j : ℝ)| ≤ B) :
    ∃ i : Fin r,
      Real.exp (-(((r : ℝ)*(r.factorial : ℝ)+r+2)*
        (∏ j,A j)^(1/(r : ℝ))*Real.log (B*∏ j,A j))) <
          |∑ j,(b i j : ℝ)*Real.log (a j : ℝ)| := by
  let Ω : ℝ := ∏ j,A j
  let R : ℝ := Ω^(1/(r : ℝ))
  let T : ℝ := Real.log (B*Ω)
  let J : ℝ := (r : ℝ)*(r.factorial : ℝ)
  let C : ℝ := J+r+2
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hJ : 0 < J := mul_pos hrR (by exact_mod_cast Nat.factorial_pos r)
  have hΩ : 1 ≤ Ω := Finset.one_le_prod (fun j _ => by linarith [hA j])
  have hΩ0 : 0 < Ω := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hΩ (by positivity)
  have hR0 : 0 < R := by linarith
  have hT : 1 ≤ T := by
    apply (Real.le_log_iff_exp_le (mul_pos hB0 hΩ0)).mpr
    exact Real.exp_one_lt_three.le.trans
      (by nlinarith [le_mul_of_one_le_right hB0.le hΩ])
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogBT : Real.log B ≤ T :=
    Real.log_le_log hB0 (le_mul_of_one_le_right hB0.le hΩ)
  obtain ⟨j,hj⟩ := exists_height_le_geometric_mean hr A (fun j => by linarith [hA j])
  change A j ≤ R at hj
  have hne : a j ≠ 1 := by
    intro he
    exact hind.ne_zero j (by simp only [he,Rat.cast_one,Real.log_one])
  have hgap : Real.exp (-R) ≤ |Real.log (a j : ℝ)| :=
    (Real.exp_le_exp.mpr (neg_le_neg ((hheight j).trans hj))).trans
      (exp_neg_height_le_abs_log (ha j) hne)
  have hRT : 1 ≤ R*T := one_le_mul_of_one_le_of_one_le hR hT
  have hRbudget : R ≤ R*T := le_mul_of_one_le_right hR0.le hT
  have hJbudget : Real.log J ≤ J*R*T :=
    (Real.log_le_self hJ.le).trans (by nlinarith only [mul_le_mul_of_nonneg_left hRT hJ.le])
  have hrbudget : (r : ℝ)*Real.log B ≤ (r : ℝ)*R*T := by
    have hle : Real.log B ≤ R*T := hlogBT.trans (le_mul_of_one_le_left (by linarith) hR)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle hrR.le
  have hbudget : R+Real.log J+(r : ℝ)*Real.log B < C*R*T := by
    dsimp [C]
    nlinarith only [hRbudget,hJbudget,hrbudget,hRT]
  have hsmallprod : J*B^r*Real.exp (-(C*R*T)) < Real.exp (-R) := by
    calc
      _ = Real.exp (Real.log J+(r : ℝ)*Real.log B-C*R*T) := by
        rw [Real.exp_sub,Real.exp_add,Real.exp_log hJ,Real.exp_nat_mul,Real.exp_log hB0,
          Real.exp_neg,div_eq_mul_inv]
      _ < Real.exp (-R) := Real.exp_lt_exp.mpr (by linarith only [hbudget])
  by_contra! hsmall
  have hupper := square_integer_coordinates_bound b hb hB1 (Real.exp_pos _).le hcoeff
    (fun j => Real.log (a j : ℝ)) hsmall j
  change |Real.log (a j : ℝ)| ≤ J*B^r*Real.exp (-(C*R*T)) at hupper
  exact (not_lt_of_ge (hgap.trans hupper)) hsmallprod

end Laguerre.Multiform
