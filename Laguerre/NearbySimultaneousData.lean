import Laguerre.NearbyLogHeights

/-!
# Quantitative simultaneous-form data from the arithmetic witness

The basis is an independent subfamily of the original list. Its rank is
between 8 and 33; the coefficient rows have rank 8; their reduced
rational numerators and denominators satisfy the same explicit bound.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

structure NearbySimultaneousData {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) where
  rank : ℕ
  rank_lower : 8≤rank
  rank_upper : rank≤33
  basisIndex : Fin rank→W.LogIndex
  basisIndex_injective : Function.Injective basisIndex
  basis_independent : LinearIndependent ℚ
    (fun j=>Real.log (W.logBase (basisIndex j)))
  coefficient : Fin 8→Fin rank→ℚ
  coefficient_independent : LinearIndependent ℚ coefficient
  coefficient_height : ∀i j,
    |((coefficient i j).num:ℝ)|≤5*(n:ℝ)*(rank.factorial:ℝ)*(4*Real.log s)^rank ∧
    ((coefficient i j).den:ℝ)≤5*(n:ℝ)*(rank.factorial:ℝ)*(4*Real.log s)^rank
  represents : ∀i,W.logForm i=
    ∑j,(coefficient i j:ℝ)*Real.log (W.logBase (basisIndex j))

/-- The arithmetic data supply the full-rank forms and quantitative
height coordinates without any transcendence estimate. -/
theorem WeightedNearbyPowerData.exists_simultaneousData {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 3≤n) (hs : 0<s)
    (hL : 2*Real.log n≤Real.log s) (hH : H≤Real.log s) :
    Nonempty (NearbySimultaneousData W) := by
  obtain ⟨r,a,ha,hr,hind,D,c,hD,hDb,hcb,hrep⟩ :=
    exists_bounded_nat_log_coordinates W.logBase (W.logBase_pos hs)
      (W.logBase_factorization_le hn hs hL hH)
  have hn1 : 1≤n := by omega
  have hB : (1:ℝ)≤5*n := by
    have : (1:ℝ)≤n := by exact_mod_cast hn1
    linarith
  have heach (i:Fin 8) := bounded_log_form_coordinates
    (fun t=>Real.log (W.logBase t)) (fun j=>Real.log (W.logBase (a j)))
    D c hD hDb hB hcb hrep (W.logCoefficient i) (W.logCoefficient_mass_le hn1 i)
  choose b hb hbrep using heach
  have hrepr (i:Fin 8) : W.logForm i=
      ∑j,(b i j:ℝ)*Real.log (W.logBase (a j)) := by
    rw [W.logForm_eq_original_sum]
    exact hbrep i
  have hrow : LinearIndependent ℚ b := W.coefficient_rows_linearIndependent hs
    (fun j=>Real.log (W.logBase (a j))) b (fun i=>by simpa only [Rat.smul_def] using hrepr i)
  have hrlo : 8≤r := by
    have h := hrow.fintype_card_le_finrank
    simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] using h
  refine ⟨⟨r,hrlo,hr.trans W.logIndex_card_le,a,ha,hind,b,hrow,?_,hrepr⟩⟩
  intro i j
  simpa only [mul_assoc] using hb i j

end Laguerre
