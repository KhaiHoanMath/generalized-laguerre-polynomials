import Mathlib.Algebra.Ring.Action.Field
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

/-!
# Actual inertia on the local valuation ring

An automorphism stabilizing a height-one prime preserves its normalized
discrete valuation: it preserves every power of the prime, first giving
equality on the Dedekind domain and then on its fraction field.

An element of the actual ideal inertia subgroup acts trivially modulo the
maximal ideal of the local valuation ring. To pass from global integers to
local integral elements, approximate by a global integer and apply the
ultrametric inequality to the three resulting differences.

The statements apply in particular to `R = 𝓞 L`, `K = L`, and
`G = Gal(L/ℚ)` with the canonical actions. Neither preservation of the
valuation nor triviality on local residues is assumed.
-/

namespace Laguerre.Newton

open IsDedekindDomain MulAction
open scoped Pointwise

section IntegralValuation

variable {R G : Type*} [CommRing R] [IsDedekindDomain R] [Group G]
  [MulSemiringAction G R] (w : HeightOneSpectrum R)

private theorem intValuation_smul_le_of_stabilizer
    (g : stabilizer G w.asIdeal) (a : R) :
    w.intValuation ((g : G) • a) ≤ w.intValuation a := by
  by_cases ha : a = 0
  · simp [ha]
  · let n := multiplicity w.asIdeal (Ideal.span {a})
    have haVal : w.intValuation a = WithZero.exp (-(n : ℤ)) :=
      w.intValuation_eq_exp_neg_multiplicity ha
    rw [haVal, w.intValuation_le_pow_iff_mem]
    have haMem : a ∈ w.asIdeal ^ n :=
      (w.intValuation_le_pow_iff_mem a n).mp haVal.le
    have hgMem := Ideal.smul_mem_pointwise_smul (g : G) a (w.asIdeal ^ n) haMem
    have hg : (g : G) • w.asIdeal = w.asIdeal := g.property
    simpa only [smul_pow', hg] using hgMem

/-- Stabilizing a prime preserves its normalized discrete valuation on
the original Dedekind domain. -/
theorem intValuation_smul_of_stabilizer
    (g : stabilizer G w.asIdeal) (a : R) :
    w.intValuation ((g : G) • a) = w.intValuation a := by
  apply le_antisymm (intValuation_smul_le_of_stabilizer w g a)
  simpa only [Subgroup.coe_inv, inv_smul_smul] using
    intValuation_smul_le_of_stabilizer w g⁻¹ ((g : G) • a)

end IntegralValuation

section FractionField

variable {R K G : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Group G]
  [MulSemiringAction G R] [MulSemiringAction G K] [SMulDistribClass G R K]
  (w : HeightOneSpectrum R)

/-- The actual prime stabilizer acts by isometries for the prime's
normalized valuation on the fraction field. -/
theorem valuation_smul_of_stabilizer
    (g : stabilizer G w.asIdeal) (z : K) :
    w.valuation K ((g : G) • z) = w.valuation K z := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
  rw [smul_div₀', ← algebraMap.coe_smul', ← algebraMap.coe_smul']
  simp only [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_smul_of_stabilizer w g]

/-- Actual ideal inertia preserves the normalized valuation. -/
theorem valuation_smul_of_inertia (g : w.asIdeal.inertia G) (z : K) :
    w.valuation K (g • z) = w.valuation K z :=
  valuation_smul_of_stabilizer w
    ⟨(g : G), Ideal.inertia_le_stabilizer w.asIdeal g.property⟩ z

/-- Actual ideal inertia acts trivially on the residue of every element
integral for the local valuation, including fractions of global integers. -/
theorem valuation_inertia_sub_lt_one (g : w.asIdeal.inertia G) {z : K}
    (hz : w.valuation K z ≤ 1) :
    w.valuation K (g • z - z) < 1 := by
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer hz
    (1 : (WithZero (Multiplicative ℤ))ˣ)
  have ha' : w.valuation K (algebraMap R K a - z) < 1 := ha
  have h₁ : w.valuation K (g • (z - algebraMap R K a)) < 1 := by
    rw [valuation_smul_of_inertia w g, Valuation.map_sub_swap]
    exact ha'
  have hmem : (g : G) • a - a ∈ w.asIdeal := by
    simpa only [Submodule.mem_toAddSubgroup] using g.property a
  have h₂ : w.valuation K (g • algebraMap R K a - algebraMap R K a) < 1 := by
    change w.valuation K ((g : G) • algebraMap R K a - algebraMap R K a) < 1
    rw [← algebraMap.coe_smul', ← map_sub]
    exact (w.valuation_lt_one_iff_mem _).mpr hmem
  simpa only [smul_sub, sub_add_sub_cancel] using
    (w.valuation K).map_add_lt ((w.valuation K).map_add_lt h₁ h₂) ha'

end FractionField

section NumberField

open NumberField

/-- The actual inertia group of a height-one prime of a Galois number
field has order equal to the prime's ramification index over `ℤ`. -/
theorem card_numberField_inertia_eq_ramificationIdx
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia Gal(L/ℚ)) = w.asIdeal.ramificationIdx ℤ := by
  let v : HeightOneSpectrum ℤ := w.under ℤ
  have : w.asIdeal.LiesOver v.asIdeal := by
    change w.asIdeal.LiesOver (w.asIdeal.under ℤ)
    infer_instance
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    .of_isFractionRing _ _ _ ℚ L
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) v.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/ℚ)]

end NumberField

end Laguerre.Newton
