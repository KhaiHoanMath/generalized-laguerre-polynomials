import Laguerre.FullJetCoordinates
import Laguerre.FullJetParityCancellation

/-!
# The explicit polynomial numerator reconstructed from a jet annihilator

The complementary coefficients define one genuine polynomial in the
centered root coordinate and the original parameter. Its weighted
degree is at most `n-2`; distinct complementary coordinates give
distinct monomials, so a nonzero dual vector gives a nonzero numerator.
The same finite sum supplies the actual formal paired cancellation.
-/

noncomputable section
set_option maxRecDepth 3000
namespace Laguerre.JetDuality
open Polynomial Finset Matrix
open scoped Classical PowerSeries

variable {K : Type*} [Field K] {b D : ℕ}

theorem dual_weighted_monomial_injective (hD : Even D) :
    Function.Injective (fun r : {r : FullRow b D // ¬GoodRow r}=>
      (dualRootPower r,dualParameterPower r)) := by
  intro r s h
  have ha := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  dsimp only at ha hj
  apply dual_monomial_injective
  apply Prod.ext ha
  change dualClearingPower r=dualClearingPower s
  have hr := dual_weight_identity hD r
  have hs := dual_weight_identity hD s
  omega

/-- Polynomial numerator in centered root coordinate `Z` and parameter
`S`, with the outer polynomial variable representing `Z`. -/
def dualNumerator (y : {r : FullRow b D // ¬GoodRow r}→K) : (K[X])[X] :=
  ∑r,Polynomial.C (Polynomial.C (y r)*Polynomial.X^dualParameterPower r)*
    Polynomial.X^dualRootPower r

theorem dualNumerator_coefficient (hD : Even D)
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (r : {r : FullRow b D // ¬GoodRow r}) :
    ((dualNumerator y).coeff (dualRootPower r)).coeff (dualParameterPower r)=y r := by
  simp only [dualNumerator,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,
      Polynomial.coeff_C_mul_X_pow,if_pos rfl]
  · intro s hs hsr
    by_cases ha : dualRootPower r=dualRootPower s
    · have hj : dualParameterPower r≠dualParameterPower s := by
        intro hj
        exact hsr ((dual_weighted_monomial_injective hD (Prod.ext ha hj)).symm)
      rw [Polynomial.coeff_C_mul_X_pow,if_pos ha,
        Polynomial.coeff_C_mul_X_pow,if_neg hj]
    · rw [Polynomial.coeff_C_mul_X_pow,if_neg ha]
      simp
  · simp

theorem dualNumerator_ne_zero (hD : Even D)
    {y : {r : FullRow b D // ¬GoodRow r}→K} (hy : y≠0) : dualNumerator y≠0 := by
  intro he
  apply hy
  funext r
  have hh := dualNumerator_coefficient hD y r
  rw [he] at hh
  simpa using hh.symm

theorem dualNumerator_natDegree_lt (hb : 0<b)
    (y : {r : FullRow b D // ¬GoodRow r}→K) : (dualNumerator y).natDegree<2*b := by
  by_cases hy : dualNumerator y=0
  · simp [hy,hb]
  · rw [Polynomial.natDegree_lt_iff_degree_lt hy,Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [dualNumerator,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Polynomial.coeff_C_mul_X_pow,if_neg (by have := dualRootPower_lt r; omega)]

/-- The numerator after the scaling powers have been cleared. -/
def clearedDualNumerator (y : {r : FullRow b D // ¬GoodRow r}→K)
    (t : Fin (2*b)→K⟦X⟧) (i : Fin (2*b)) : K⟦X⟧ :=
  ∑r,PowerSeries.C (y r)*PowerSeries.X^dualClearingPower r*t i^dualRootPower r

def dualSeries (y : {r : FullRow b D // ¬GoodRow r}→K)
    (t u : Fin (2*b)→K⟦X⟧) (i : Fin (2*b)) : K⟦X⟧ :=
  ∑r,PowerSeries.C (y r)*fullJetDualColumn t u r i

theorem dualSeries_eq_cleared_mul
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (t u : Fin (2*b)→K⟦X⟧) (i : Fin (2*b)) :
    dualSeries y t u i=clearedDualNumerator y t i*u i := by
  simp only [dualSeries,clearedDualNumerator,fullJetDualColumn,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem clearedDualNumerator_eq_dualSeries_mul
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (t u δ : Fin (2*b)→K⟦X⟧) (hu : ∀i,δ i*u i=1) (i : Fin (2*b)) :
    clearedDualNumerator y t i=dualSeries y t u i*δ i := by
  rw [dualSeries_eq_cleared_mul,mul_assoc,mul_comm (u i),hu,mul_one]

theorem fullJetPairing_dualSeries
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (z : Fin (2*b)→K) (t u : Fin (2*b)→K⟦X⟧) (s : FullRow b D) :
    fullJetPairing z (dualSeries y t u) s=(fullJetDualMatrix z t u).mulVec y s := by
  simp only [fullJetPairing,dualSeries,map_sum,PowerSeries.coeff_C_mul,
    Matrix.mulVec,dotProduct,fullJetDualMatrix,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem fullJetDualColumn_reflection (hD : Even D)
    (e : Fin (2*b)≃Fin (2*b)) (t u : Fin (2*b)→K⟦X⟧)
    (ht : ∀i,t (e i)= -PowerSeries.rescale (-1) (t i))
    (hu : ∀i,u (e i)= -PowerSeries.rescale (-1) (u i))
    (r : {r : FullRow b D // ¬GoodRow r}) (i : Fin (2*b)) :
    fullJetDualColumn t u r (e i)=
      -PowerSeries.rescale (-1) (fullJetDualColumn t u r i) := by
  have hp : (-1:K⟦X⟧)^dualRootPower r=(-1)^dualClearingPower r := by
    conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
    conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
    congr 1
    have he := Nat.even_iff.mp (dual_totalDegree_even hD r)
    omega
  simp only [fullJetDualColumn,ht,hu,map_mul,map_pow,PowerSeries.rescale_neg_one_X]
  rw [neg_pow (PowerSeries.rescale (-1) (t i)),neg_pow (PowerSeries.X : K⟦X⟧),hp]
  ring

theorem dualSeries_reflection (hD : Even D)
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (e : Fin (2*b)≃Fin (2*b)) (t u : Fin (2*b)→K⟦X⟧)
    (ht : ∀i,t (e i)= -PowerSeries.rescale (-1) (t i))
    (hu : ∀i,u (e i)= -PowerSeries.rescale (-1) (u i))
    (i : Fin (2*b)) :
    dualSeries y t u (e i)= -PowerSeries.rescale (-1) (dualSeries y t u i) := by
  simp only [dualSeries,map_sum,map_mul,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [fullJetDualColumn_reflection hD e t u ht hu]
  have hc : PowerSeries.rescale (-1) (PowerSeries.C (y r))=PowerSeries.C (y r) := by
    ext k
    simp only [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    split_ifs with hk
    · subst k; simp
    · simp
  rw [hc]
  ring

/-- All opposite-root polynomial pair numerators have the large formal
zero forced by a full-row annihilator supported on odd orders. -/
theorem clearedDualNumerator_paired_divisibility [CharZero K]
    (hD : Even D) (z : Fin (2*b)→K) (hz : Function.Injective z)
    (e : Fin (2*b)≃Fin (2*b)) (he : ∀i,z (e i)= -z i)
    (t u δ : Fin (2*b)→K⟦X⟧)
    (ht : ∀i,t (e i)= -PowerSeries.rescale (-1) (t i))
    (hu : ∀i,u (e i)= -PowerSeries.rescale (-1) (u i))
    (hδ : ∀i,δ i*u i=1)
    (y : {r : FullRow b D // ¬GoodRow r}→K)
    (hrow : ∀r : FullRow b D,Even r.1.val→(fullJetDualMatrix z t u).mulVec y r=0)
    (i : Fin (2*b)) :
    PowerSeries.X^(D+3)∣clearedDualNumerator y t i*δ (e i)+
      clearedDualNumerator y t (e i)*δ i := by
  have href := dualSeries_reflection hD y e t u ht hu
  have hzodd := odd_coefficient_zero_of_even_pairings hD z hz e he
    (dualSeries y t u) href (by
      intro r hr
      rw [fullJetPairing_dualSeries]
      exact hrow r hr)
  apply X_pow_dvd_paired_numerator (dualSeries y t u i) (dualSeries y t u (e i))
    _ _ _ _ (clearedDualNumerator_eq_dualSeries_mul y t u δ hδ i)
      (clearedDualNumerator_eq_dualSeries_mul y t u δ hδ (e i))
  exact X_pow_dvd_paired_sum hD _ _ (href i) (fun k hk ho=>hzodd k hk ho i)

end Laguerre.JetDuality
