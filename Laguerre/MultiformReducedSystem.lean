import Laguerre.MultiformSystems
import Laguerre.MultiformHeightReduction
import Laguerre.MultiformQuotientForms

/-!
# Reduced positive rational logarithmic systems

The primitive character basis from the zero estimate defines a new family
of positive rational bases. A bounded integral annihilator supplies the new
forms. This module packages their exact heights, coefficient bounds, and
transfer of smallness in the data used by the rank induction.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module Work.BW
open scoped Classical


/-- Every entry of an integer character matrix is bounded by the product
of its weighted row heights. -/
theorem character_entry_le_height_product {r ρ : ℕ}
    (A : Fin r → ℝ) (hA : ∀ i,2≤A i) (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (j : Fin ρ) (i : Fin r) :
    |(M j i : ℝ)|≤∏ k,weightedRowHeight A (M k) := by
  have hrow (k : Fin ρ) : 2≤weightedRowHeight A (M k) :=
    weightedRowHeight_ge_two A hA (M k) (by
      intro hz
      exact hM.ne_zero k (by simp only [hz,Pi.zero_apply,Int.cast_zero]; rfl))
  calc
    _ ≤ A i*|(M j i : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [hA i])
    _ ≤ weightedRowHeight A (M j) := by
      exact Finset.single_le_sum (f:=fun k => A k*|(M j k : ℝ)|)
        (fun k _ => mul_nonneg (by linarith [hA k]) (abs_nonneg _)) (Finset.mem_univ i)
    _ ≤ _ := by
      have hp : 1≤∏ k∈(Finset.univ.erase j),weightedRowHeight A (M k) :=
        Finset.one_le_prod (fun k _ => by linarith [hrow k])
      have hm := le_mul_of_one_le_left (show 0≤weightedRowHeight A (M j) by linarith [hrow j]) hp
      simpa only [Finset.prod_erase_mul (Finset.univ : Finset (Fin ρ))
        (fun k => weightedRowHeight A (M k)) (Finset.mem_univ j)] using hm

/-- The precise coefficient bound for the reconstructed quotient forms. -/
def quotientCoefficientBound (r ell : ℕ) (W V : ℝ) : ℝ :=
  (ell.factorial : ℝ)*(max 1 ((r : ℝ)*W*V))^ell

/-- The explicit loss in transferring small original forms to a quotient. -/
def quotientFormLoss (t ρ : ℕ) (B G V : ℝ) : ℝ :=
  (t : ℝ)*((t : ℝ)*(t.factorial : ℝ)*B^t*((ρ : ℝ)*G*V))

/-- A short character basis and its annihilator give a new honest rational
logarithmic system. The bases, heights, coefficient bound, and form loss are
all retained explicitly for the smaller-rank induction. -/
theorem exists_reduced_rational_system {r t q ρ : ℕ}
    (S : RationalLogSystem r t) (p : Fin t → Fin r)
    (hdet : (IntegerKernel.minor S.coeff p).det≠0)
    (c : Fin q → Fin r → ℤ) {W : ℝ}
    (hc : ∀ k i,|(c k i : ℝ)|≤W)
    (hspan : ∀ j : {j : Fin r // j∉Set.range p},
      (fun i => (IntegerKernel.direction S.coeff p j.val i : ℚ))∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    let ell := (restriction c M).rank
    let V := ∏ j,weightedRowHeight S.heights (M j)
    let G := quotientCoefficientBound r ell W V
    ∃ S' : RationalLogSystem ρ (ρ-ell),
      S'.bases=(fun j => rationalMonomial S.bases (M j)) ∧
      S'.heights=(fun j => weightedRowHeight S.heights (M j)) ∧
      S'.heightProduct=V ∧ S'.coeffBound=max 4 G ∧
      ∀ δ : ℝ,(∀ i,|S.form i|≤δ) → ∀ j,
        |S'.form j|≤quotientFormLoss t ρ S.coeffBound G V*δ := by
  let ell := (restriction c M).rank
  let V := ∏ j,weightedRowHeight S.heights (M j)
  let G := quotientCoefficientBound r ell W V
  have hrow (j : Fin ρ) : 2≤weightedRowHeight S.heights (M j) :=
    weightedRowHeight_ge_two S.heights S.heights_ge_two (M j) (by
      intro hz
      exact hM.ne_zero j (by simp only [hz,Pi.zero_apply,Int.cast_zero]; rfl))
  have hV : 0≤V := Finset.prod_nonneg (fun j _ => by linarith [hrow j])
  have hentry (j i) : |(M j i : ℝ)|≤V :=
    character_entry_le_height_product S.heights S.heights_ge_two M hM j i
  obtain ⟨γ,hγ,hker,hγbound⟩ := exists_bounded_restriction_kernel c M hV hc hentry
  have hG : 0≤G := by unfold G quotientCoefficientBound; positivity
  have hB : 0≤S.coeffBound := by linarith [S.coeffBound_ge_four]
  let S' : RationalLogSystem ρ (ρ-ell) := {
    bases := fun j => rationalMonomial S.bases (M j)
    bases_pos := fun j => rationalMonomial_pos S.bases S.bases_pos (M j)
    logs_independent := rationalMonomial_logs_independent S.bases S.bases_pos S.logs_independent M hM
    coeff := γ
    rows_independent := hγ
    heights := fun j => weightedRowHeight S.heights (M j)
    coeffBound := max 4 G
    heights_ge_two := hrow
    coeffBound_ge_four := le_max_left _ _
    height_bound := fun j => logHeight_rationalMonomial_le S.bases S.heights S.height_bound (M j)
    coeff_bound := fun j k => (hγbound j k).trans (le_max_right _ _) }
  refine ⟨S',rfl,rfl,rfl,rfl,?_⟩
  intro δ hsmall j
  have hcoord := quotientCoordinates_bound S.coeff p M (γ j)
    (show 1≤S.coeffBound by linarith [S.coeffBound_ge_four]) hG hV S.coeff_bound hentry (hγbound j)
  have hh := quotient_form_abs_le S.coeff p hdet c M hspan (γ j) (hker j)
    (by positivity) hcoord (fun i => Real.log (S.bases i : ℝ)) hsmall
  simpa only [S',RationalLogSystem.form,log_rationalMonomial S.bases S.bases_pos,
    quotientFormLoss,mul_assoc] using hh

end Laguerre.Multiform
