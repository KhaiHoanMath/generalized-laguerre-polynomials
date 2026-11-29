import Laguerre.MultiformSystems
import Laguerre.MultiformColumnReduction

/-!
# Unbalanced-height descent for rational logarithmic systems.

These estimates retain the literal coefficient and height data of the reduced
rational system used in the simultaneous logarithm rank induction.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Height
open scoped Classical

theorem RationalLogSystem.form_count_le_rank {r t : ℕ} (S : RationalLogSystem r t) : t≤r := by
  have hh := S.rows_independent.fintype_card_le_finrank
  simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] using hh

theorem RationalLogSystem.height_le_product {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) :
    S.heights j≤S.heightProduct := by
  have hp : 1≤∏ k∈(Finset.univ.erase j),S.heights k :=
    Finset.one_le_prod (fun k _ => by linarith [S.heights_ge_two k])
  have hm := le_mul_of_one_le_left (show 0≤S.heights j by linarith [S.heights_ge_two j]) hp
  simpa only [Finset.prod_erase_mul (Finset.univ : Finset (Fin r)) S.heights
    (Finset.mem_univ j),RationalLogSystem.heightProduct] using hm

/-- The one-form case has no unbalanced coordinate above its product scale. -/
theorem RationalLogSystem.height_le_geometricHeight_one {r : ℕ}
    (S : RationalLogSystem r 1) (j : Fin r) : S.heights j≤S.geometricHeight := by
  simpa only [RationalLogSystem.geometricHeight,Nat.cast_one,div_one,Real.rpow_one]
    using S.height_le_product j

/-- Removing a sufficiently large height gives an exact smaller system,
with a universal logarithm and form-amplification factor three. -/
theorem exists_column_reduced_rational_system {r t : ℕ}
    (S : RationalLogSystem (r+1) (t+1)) (ht : 1≤t)
    (j₀ : Fin (r+1)) (hlarge : S.geometricHeight≤S.heights j₀) :
    ∃ S' : RationalLogSystem r t,
      S'.geometricHeight≤S.geometricHeight ∧
      S'.logParameter≤3*S.logParameter ∧
      ∀ δ : ℝ,0≤δ → (∀ i,|S.form i|≤δ) →
        ∀ i,|S'.form i|≤Real.exp (3*S.logParameter)*δ := by
  have hB1 : 1≤S.coeffBound := by linarith [S.coeffBound_ge_four]
  have hB0 : 0<S.coeffBound := by linarith [S.coeffBound_ge_four]
  obtain ⟨b,hb,hcoeff,hsmall⟩ := exists_integer_column_reduction S.coeff S.rows_independent
    hB1 S.coeff_bound j₀
  let S' : RationalLogSystem r t := {
    bases := fun j => S.bases (j₀.succAbove j)
    bases_pos := fun j => S.bases_pos _
    logs_independent := logarithms_independent_remove_column S.bases S.logs_independent j₀
    coeff := b
    rows_independent := hb
    heights := fun j => S.heights (j₀.succAbove j)
    coeffBound := 2*S.coeffBound^2
    heights_ge_two := fun j => S.heights_ge_two _
    coeffBound_ge_four := by nlinarith [S.coeffBound_ge_four]
    height_bound := fun j => S.height_bound _
    coeff_bound := hcoeff }
  have hprod : S.heights j₀*S'.heightProduct=S.heightProduct := by
    unfold RationalLogSystem.heightProduct
    rw [Fin.prod_univ_succAbove _ j₀]
  have hΩ : S'.heightProduct≤S.heightProduct := by
    rw [←hprod]
    exact le_mul_of_one_le_left S'.heightProduct_pos.le (by linarith [S.heights_ge_two j₀])
  have hlogΩ := Real.log_le_log S'.heightProduct_pos hΩ
  have hlogB0 := Real.log_nonneg hB1
  have hlogΩ0 := Real.log_nonneg S.heightProduct_ge_one
  have hlog2B : Real.log 2≤Real.log S.coeffBound :=
    Real.log_le_log (by norm_num) (by linarith [S.coeffBound_ge_four])
  have hlogold : S.logParameter=Real.log S.coeffBound+Real.log S.heightProduct :=
    Real.log_mul hB0.ne' S.heightProduct_pos.ne'
  have hlognew : S'.logParameter=Real.log 2+2*Real.log S.coeffBound+Real.log S'.heightProduct := by
    change Real.log ((2*S.coeffBound^2)*S'.heightProduct)=_
    rw [Real.log_mul (by positivity) S'.heightProduct_pos.ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ hB0.ne'),Real.log_pow]
    norm_num
  have hlog : S'.logParameter≤3*S.logParameter := by
    rw [hlognew,hlogold]
    linarith
  have hamp : 2*S.coeffBound≤Real.exp (3*S.logParameter) := by
    have hbexp := S.coeffBound_le_exp_logParameter
    have hlog1 := S.logParameter_ge_one
    have h2 : (2 : ℝ)≤Real.exp S.logParameter := by
      have he := Real.add_one_le_exp S.logParameter
      linarith
    have he2 : Real.exp S.logParameter*Real.exp S.logParameter=Real.exp (2*S.logParameter) := by
      rw [←Real.exp_add]; congr 1; ring
    calc
      _ ≤ Real.exp S.logParameter*Real.exp S.logParameter := mul_le_mul h2 hbexp hB0.le (Real.exp_pos _).le
      _ = _ := he2
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨S',?_,hlog,?_⟩
  · exact geometric_mean_remove_large_height ht S.heights
      (fun j => by linarith [S.heights_ge_two j]) j₀ hlarge
  · intro δ hδ hforms i
    have hh := hsmall (fun j => Real.log (S.bases j : ℝ)) δ hδ hforms i
    exact hh.trans (mul_le_mul_of_nonneg_right hamp hδ)

/-- The unbalanced branch satisfies the exact reduced-system inequalities
used by strong rank induction, with the universal constant three. -/
theorem unbalanced_rational_rank_reduction {r t : ℕ}
    (S : RationalLogSystem r t) (ht : 2≤t)
    (j : Fin r) (hlarge : S.geometricHeight≤S.heights j)
    (δ : ℝ) (hδ : 0≤δ) (hsmall : ∀ i,|S.form i|≤δ) :
    ∃ (ρ d : ℕ) (S' : RationalLogSystem ρ d),
      1≤ρ ∧ ρ<r ∧ 1≤d ∧ d≤ρ ∧
      S'.geometricHeight≤3*S.geometricHeight*S.logParameter^2 ∧
      S'.logParameter≤3*S.logParameter ∧
      ∀ i,|S'.form i|≤Real.exp (3*S.logParameter)*δ := by
  have htr := S.form_count_le_rank
  cases r with
  | zero => omega
  | succ r =>
      cases t with
      | zero => omega
      | succ t =>
          obtain ⟨S',hroot,hlog,hforms⟩ := exists_column_reduced_rational_system S (by omega) j hlarge
          refine ⟨r,t,S',by omega,by omega,by omega,by omega,?_,hlog,hforms δ hδ hsmall⟩
          apply hroot.trans
          have hx := S.geometricHeight_ge_one
          have hy := S.logParameter_ge_one
          have hp : 1≤S.logParameter^2 := one_le_pow₀ hy
          nlinarith

/-- A height strictly larger than the geometric scale cannot occur in a
one-form system; hence unbalanced descent always leaves a positive form rank. -/
theorem two_le_form_count_of_large_height {r t : ℕ}
    (S : RationalLogSystem r t) (ht : 1≤t) (j : Fin r)
    (hlarge : S.geometricHeight<S.heights j) : 2≤t := by
  by_contra hn
  have he : t=1 := by omega
  subst t
  exact (not_lt_of_ge (S.height_le_geometricHeight_one j)) hlarge

end Laguerre.Multiform
