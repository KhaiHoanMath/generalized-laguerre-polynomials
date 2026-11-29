import BakerWustholz.BWPublic004

/-!
# Primitive integer auxiliary coefficients from Siegel's lemma

The checked Baker--Wüstholz development contains a sharp number-field Siegel
lemma for an arbitrary finite rational linear system. This module specializes it
to a primitive integer vector, preserves its projective-height bound, and turns
that bound into a bound on every coefficient. With at least twice as many
unknowns as equations and row heights at most `H`, the coefficients are at most
`exp (H + log N)`, where `N` is the number of unknowns.

These statements provide the linear-algebra step in an auxiliary-polynomial
construction. They do not assume or assert a simultaneous logarithm estimate.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators

/-- The existing sharp number-field Siegel lemma, specialized to primitive integer coefficients. -/
theorem exists_primitive_integer_kernel_logHeight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι < Fintype.card κ) (a : ι → κ → ℚ) :
    ∃ z : κ → ℤ, Finset.univ.gcd z = 1 ∧
      (∀ i, ∑ j, a i j * (z j : ℚ) = 0) ∧
      Height.logHeight (fun j => (z j : ℚ)) ≤
        (1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
          ∑ i, ((1 / 2) * Real.log (Fintype.card κ) + Height.logHeight (a i)) := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx, hker, hheight⟩ := Work.BW.siegel_fintype hcard a
  let y : κ → ℤ := fun j => Rat.ringOfIntegersEquiv (x j)
  have hy : y ≠ 0 := by
    intro hzero
    apply hx
    funext j
    apply Rat.ringOfIntegersEquiv.injective
    simpa [y] using congrFun hzero j
  have hcast : (fun j => (y j : ℚ)) = fun j => (x j : ℚ) := by
    funext j
    simp [y]
  obtain ⟨z, hyz, hz⟩ := Finset.extract_gcd y (s := Finset.univ) Finset.univ_nonempty
  have hg : Finset.univ.gcd y ≠ 0 := by
    intro hg
    apply hy
    funext j
    simpa using (Finset.gcd_eq_zero_iff.mp hg j (Finset.mem_univ j))
  have hgq : ((Finset.univ.gcd y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg
  have hyzq : (fun j => (y j : ℚ)) =
      ((Finset.univ.gcd y : ℤ) : ℚ) • (fun j => (z j : ℚ)) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hyz j (Finset.mem_univ j)
  refine ⟨z, hz, ?_, ?_⟩
  · intro i
    apply (mul_eq_zero.mp (show ((Finset.univ.gcd y : ℤ) : ℚ) *
      (∑ j, a i j * (z j : ℚ)) = 0 from ?_)).resolve_left hgq
    have hi := hker i
    have hcoord (j : κ) : (x j : ℚ) =
        ((Finset.univ.gcd y : ℤ) : ℚ) * (z j : ℚ) :=
      (congrFun hcast j).symm.trans (congrFun hyzq j)
    simp_rw [hcoord] at hi
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] using hi
  · have heq : Height.logHeight (fun j => (z j : ℚ)) =
        Height.logHeight (fun j => (x j : ℚ)) := by
      rw [← hcast, hyzq, Height.logHeight_smul_eq_logHeight _ hgq]
    rw [heq]
    simpa using hheight


/-- A primitive integer vector has every coefficient bounded by the exponential
of its projective logarithmic height. -/
theorem abs_intCast_le_exp_logHeight_of_gcd_eq_one
    {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℤ)
    (hz : Finset.univ.gcd z = 1) (j : κ) :
    |(z j : ℝ)| ≤ Real.exp (Height.logHeight (fun k => (z k : ℚ))) := by
  classical
  have hj : |z j| ≤ ⨆ k, |z k| := Finite.le_ciSup_of_le j le_rfl
  calc
    |(z j : ℝ)| ≤ ((⨆ k, |z k| : ℤ) : ℝ) := by exact_mod_cast hj
    _ = Height.mulHeight (fun k => (z k : ℚ)) := by
      simpa [Function.comp_def] using (Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz).symm
    _ = Real.exp (Height.logHeight (fun k => (z k : ℚ))) := by
      rw [Height.logHeight_eq_log_mulHeight, Real.exp_log (Height.mulHeight_pos _)]

/-- Sharp rational Siegel bound with a primitive, nonzero integer kernel vector
and an explicit bound on each coefficient. -/
theorem exists_primitive_integer_kernel_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι < Fintype.card κ) (a : ι → κ → ℚ) :
    ∃ z : κ → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      (∀ i, ∑ j, a i j * (z j : ℚ) = 0) ∧
      (∀ j, |(z j : ℝ)| ≤ Real.exp
        ((1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
          ∑ i, ((1 / 2) * Real.log (Fintype.card κ) + Height.logHeight (a i)))) := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z, hz, hker, hheight⟩ := exists_primitive_integer_kernel_logHeight hcard a
  have hz0 : z ≠ 0 := by
    intro h
    have hg : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr (fun j _ => congrFun h j)
    omega
  refine ⟨z, hz0, hz, hker, fun j => ?_⟩
  exact (abs_intCast_le_exp_logHeight_of_gcd_eq_one z hz j).trans
    (Real.exp_le_exp.mpr hheight)

/-- A convenient auxiliary-polynomial form: when at most half the unknowns are
used as equations, uniformly bounded row heights give uniformly bounded
primitive integer coefficients. -/
theorem exists_primitive_integer_kernel_bound_of_half_card
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hpos : 0 < Fintype.card κ)
    (hhalf : 2 * Fintype.card ι ≤ Fintype.card κ)
    (a : ι → κ → ℚ) {H : ℝ} (hH : 0 ≤ H)
    (hheight : ∀ i, Height.logHeight (a i) ≤ H) :
    ∃ z : κ → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      (∀ i, ∑ j, a i j * (z j : ℚ) = 0) ∧
      (∀ j, |(z j : ℝ)| ≤ Real.exp (H + Real.log (Fintype.card κ))) := by
  classical
  have hcard : Fintype.card ι < Fintype.card κ := by omega
  obtain ⟨z, hz0, hz, hker, hbound⟩ := exists_primitive_integer_kernel_bound hcard a
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hpos
  have hlog : 0 ≤ Real.log (Fintype.card κ) := Real.log_nonneg hN
  have hden : 0 < (Fintype.card κ : ℝ) - Fintype.card ι := by
    exact sub_pos.mpr (by exact_mod_cast hcard)
  have hmn : (Fintype.card ι : ℝ) ≤ (Fintype.card κ : ℝ) - Fintype.card ι := by
    have hh : (2 : ℝ) * Fintype.card ι ≤ Fintype.card κ := by exact_mod_cast hhalf
    linarith
  let C : ℝ := (1 / 2) * Real.log (Fintype.card κ) + H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : (∑ i, ((1 / 2) * Real.log (Fintype.card κ) + Height.logHeight (a i))) ≤
      (Fintype.card ι : ℝ) * C := by
    calc
      _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => add_le_add le_rfl (hheight i))
      _ = _ := by simp
  have hexp : (1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
      (∑ i, ((1 / 2) * Real.log (Fintype.card κ) + Height.logHeight (a i))) ≤
      H + Real.log (Fintype.card κ) := by
    calc
      _ = (∑ i, ((1 / 2) * Real.log (Fintype.card κ) + Height.logHeight (a i))) /
          ((Fintype.card κ : ℝ) - Fintype.card ι) := by ring
      _ ≤ ((Fintype.card ι : ℝ) * C) /
          ((Fintype.card κ : ℝ) - Fintype.card ι) := div_le_div_of_nonneg_right hsum hden.le
      _ ≤ C := (div_le_iff₀ hden).2 (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmn hC)
      _ ≤ H + Real.log (Fintype.card κ) := by dsimp [C]; linarith
  exact ⟨z, hz0, hz, hker, fun j => (hbound j).trans (Real.exp_le_exp.mpr hexp)⟩

end Laguerre
