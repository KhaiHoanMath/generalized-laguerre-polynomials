import Laguerre.MultiformInduction
import Laguerre.WeakIntegralLogarithms

/-!
# The finite-rank eight-form interface from rational rank reduction

Positive natural bases are positive rationals whose absolute logarithmic
height is their real logarithm. The rational-system estimate therefore
specializes directly to the eight-form arithmetic interface. Uniformity
over ranks at most 33 gives the fixed logarithmic exponent 132.

The general rank-reduction theorem remains an explicit premise here;
the subsequent construction supplies that premise.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset
open scoped Classical

/-- Specialization of a rational logarithmic estimate to positive
natural bases, with no enlargement of the coefficient or exponent. -/
theorem RationalMultiformEstimate.natural_bases {r t E : ℕ} {C : ℝ}
    (h : RationalMultiformEstimate r t C E)
    (a : Fin r → ℕ) (ha : ∀ j,0<a j)
    (hind : LinearIndependent ℚ (fun j => Real.log (a j : ℝ)))
    (b : Fin t → Fin r → ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    (A : Fin r → ℝ) (B : ℝ) (hA : ∀ j,2≤A j) (hB : 4≤B)
    (hheight : ∀ j,Real.log (a j : ℝ)≤A j)
    (hcoeff : ∀ i j,|(b i j : ℝ)|≤B) :
    ∃ i : Fin t,
      Real.exp (-(C*(∏ j,A j)^(1/(t : ℝ))*(Real.log (B*∏ j,A j))^E)) <
        |∑ j,(b i j : ℝ)*Real.log (a j : ℝ)| := by
  let S : RationalLogSystem r t := {
    bases := fun j => (a j : ℚ)
    bases_pos := fun j => by exact_mod_cast ha j
    logs_independent := by simpa only [Rat.cast_natCast] using hind
    coeff := b
    rows_independent := hb
    heights := A
    coeffBound := B
    heights_ge_two := hA
    coeffBound_ge_four := hB
    height_bound := fun j => by
      let : NeZero (a j) := ⟨(ha j).ne'⟩
      rw [Rat.logHeight₁_natCast]
      exact hheight j
    coeff_bound := hcoeff }
  simpa only [S,RationalLogSystem.form,RationalLogSystem.geometricHeight,
    RationalLogSystem.logParameter,RationalLogSystem.heightProduct,Rat.cast_natCast]
    using h S

/-- The genuine rank-reduction theorem supplies one uniform eight-form
estimate at all ranks needed by the nearby-node construction. -/
theorem exists_weak_integral_eight_of_rank_reduction
    (hred : ∀ r t,1≤t → t<r → ∃ K : ℝ,1≤K ∧ RationalRankReduction r t K) :
    ∃ C : ℝ,0<C ∧ Laguerre.WeakIntegralEightLogarithmEstimate C 132 := by
  obtain ⟨C,hC,hest⟩ := rational_multiform_estimates_up_to_of_rank_reduction hred 33
  refine ⟨C,hC,?_⟩
  intro r hr h33 a ha hind b hb A B hA hB hheight hcoeff
  exact (hest r h33 8 (by norm_num) (by omega)).natural_bases
    a ha hind b hb A B hA hB hheight hcoeff

end Laguerre.Multiform
