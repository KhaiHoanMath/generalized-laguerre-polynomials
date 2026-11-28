import Laguerre.NearbySimultaneousData

/-!
# The full nearby logarithmic basis has rank at least nine

The coordinate construction spans all original bases, including the
reference node. Consequently it spans all nine independent node
logarithms, a little more information than the eight form rows alone.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- The simultaneous data may be chosen with rank at least nine.
This uses the full-span property of the bounded coordinate construction. -/
theorem WeightedNearbyPowerData.exists_simultaneousData_rank_nine
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3 ≤ n) (hs : 0 < s)
    (hL : 2 * Real.log n ≤ Real.log s) (hH : H ≤ Real.log s) :
    ∃ D : NearbySimultaneousData W, 9 ≤ D.rank := by
  obtain ⟨r, a, ha, hr, hind, D, c, hD, hDb, hcb, hrep⟩ :=
    exists_bounded_nat_log_coordinates W.logBase (W.logBase_pos hs)
      (W.logBase_factorization_le hn hs hL hH)
  have hn1 : 1 ≤ n := by omega
  have hB : (1 : ℝ) ≤ 5 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have heach (i : Fin 8) := bounded_log_form_coordinates
    (fun t => Real.log (W.logBase t)) (fun j => Real.log (W.logBase (a j)))
    D c hD hDb hB hcb hrep (W.logCoefficient i) (W.logCoefficient_mass_le hn1 i)
  choose b hb hbrep using heach
  have hrepr (i : Fin 8) : W.logForm i =
      ∑ j, (b i j : ℝ) * Real.log (W.logBase (a j)) := by
    rw [W.logForm_eq_original_sum]
    exact hbrep i
  have hrow : LinearIndependent ℚ b := W.coefficient_rows_linearIndependent hs
    (fun j => Real.log (W.logBase (a j))) b
    (fun i => by simpa only [Rat.smul_def] using hrepr i)
  let e : Fin r → ℚ := fun j => (c (.inl ()) j : ℚ) / (D : ℚ)
  have href : Real.log (W.node 0) =
      ∑ j, (e j : ℝ) * Real.log (W.logBase (a j)) := by
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    apply (mul_left_cancel₀ hDR)
    rw [Finset.mul_sum]
    calc
      _ = ∑ j, (c (.inl ()) j : ℝ) * Real.log (W.logBase (a j)) := hrep (.inl ())
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, Rat.cast_div, Rat.cast_intCast]
        field_simp
  let z : Fin 9 → Fin r → ℚ := Fin.cons e (fun i j => b i j + e j)
  have hz (i : Fin 9) : Real.log (W.node i) =
      ∑ j, (z i j : ℝ) * Real.log (W.logBase (a j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact href
    · simp only [z, Fin.cons_succ, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      have hh := hrepr i
      dsimp only [WeightedNearbyPowerData.logForm] at hh
      linarith only [hh, href]
  have hnode : LinearIndependent ℚ (fun i => Real.log (W.node i)) :=
    log_linearIndependent_of_power_products W.node
      (fun i => hs.trans_le (W.node_lower i)) W.independent
  have hzind : LinearIndependent ℚ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro q hq i
    apply Fintype.linearIndependent_iff.mp hnode q ?_ i
    simp_rw [hz, Rat.smul_def, Finset.mul_sum, ← mul_assoc, ← Rat.cast_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, ← Rat.cast_sum]
    have hj := congrFun hq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [hj, Rat.cast_zero, zero_mul]
  have hrnine : 9 ≤ r := by
    have hh := hzind.fintype_card_le_finrank
    simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using hh
  refine ⟨⟨r, by omega, hr.trans W.logIndex_card_le, a, ha, hind, b, hrow, ?_, hrepr⟩,
    hrnine⟩
  intro i j
  simpa only [mul_assoc] using hb i j


end Laguerre
