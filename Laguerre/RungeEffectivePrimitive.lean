import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Tactic

/-!
# Integral primitive equations for fixed-field covers

A finite separable extension of the fraction field of an integral domain
has an integral primitive generator. Clearing the denominators of one
primitive element preserves the field it generates. If the domain is
integrally closed, the generator's monic minimal polynomial over that
domain is also its irreducible equation over the fraction field.

For Runge's method the intended domain is `ℤ[T]`: this produces the
integer-coefficient cover equation required by the auxiliary and
resultant arguments, rather than assuming such an equation in advance.
-/

namespace Laguerre.RungeEffective

open Polynomial IntermediateField Module
open scoped IntermediateField

variable (R F L : Type*) [CommRing R] [IsDomain R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
  [IsScalarTower R F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- Clearing a nonzero base denominator preserves the primitive field. -/
theorem exists_integral_primitive_generator :
    ∃ a : L, IsIntegral R a ∧ IntermediateField.adjoin F {a} = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F L
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors R) a (Algebra.IsIntegral.isIntegral (R := F) a)
  let b : L := (m : R) • a
  have hb : IsIntegral R b := by simpa only [Submonoid.smul_def] using hm
  have hmF : algebraMap R F (m : R) ≠ 0 := by
    intro hz
    exact nonZeroDivisors.ne_zero m.2 (IsFractionRing.to_map_eq_zero_iff.mp hz)
  have hbform : b = (algebraMap R F (m : R)) • a := by
    simp only [b, Algebra.smul_def]
    rw [IsScalarTower.algebraMap_apply R F L]
  refine ⟨b, hb, ?_⟩
  apply top_unique
  rw [← ha]
  apply IntermediateField.adjoin_simple_le_iff.mpr
  have hmem := (IntermediateField.adjoin F {b}).toSubalgebra.smul_mem
    (IntermediateField.mem_adjoin_simple_self F b) (algebraMap R F (m : R))⁻¹
  change a ∈ (IntermediateField.adjoin F {b}).toSubalgebra
  simpa only [hbform, smul_smul, inv_mul_cancel₀ hmF, one_smul] using hmem

/-- The integral generator has a monic integer-ring equation of exactly
the cover degree, irreducible after passage to the fraction field. -/
theorem exists_integral_primitive_equation [IsIntegrallyClosed R] :
    ∃ (a : L) (P : R[X]), IsIntegral R a ∧
      IntermediateField.adjoin F {a} = ⊤ ∧ P.Monic ∧ aeval a P = 0 ∧
      Irreducible (P.map (algebraMap R F)) ∧ P.natDegree = Module.finrank F L := by
  obtain ⟨a, ha, hgen⟩ := exists_integral_primitive_generator R F L
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' F ha
  have haF : IsIntegral F a := ha.tower_top
  refine ⟨a, minpoly R a, ha, hgen, minpoly.monic ha, minpoly.aeval R a, ?_, ?_⟩
  · rw [← hmap]
    exact minpoly.irreducible haF
  · have hdeg := IntermediateField.adjoin.finrank haF
    rw [hgen] at hdeg
    have htop : Module.finrank F (⊤ : IntermediateField F L) = Module.finrank F L :=
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    rw [htop, hmap, (minpoly.monic ha).natDegree_map] at hdeg
    exact hdeg.symm

end Laguerre.RungeEffective

namespace Laguerre.RungeEffective

open Polynomial

section RationalFunctionCoefficients

variable (R F : Type*) [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

/-- The natural coefficient embedding of integer-ring polynomials into
the rational function field of its fraction field. -/
noncomputable abbrev polynomialFractionAlgebra : Algebra R[X] (RatFunc F) :=
  letI : Algebra R[X] F[X] := Polynomial.algebra R F
  inferInstance

attribute [local instance] Polynomial.algebra in
/-- Passing first to rational coefficients and then to rational functions
is the fraction field of the original polynomial ring. -/
theorem isFractionRing_polynomial_ratFunc :
    letI := polynomialFractionAlgebra R F
    IsFractionRing R[X] (RatFunc F) := by
  let := polynomialFractionAlgebra R F
  let : IsScalarTower R[X] F[X] (RatFunc F) := inferInstance
  let M : Submonoid R[X] := (nonZeroDivisors R).map Polynomial.C
  let : IsLocalization M F[X] := Polynomial.isLocalization (nonZeroDivisors R) F
  have hloc := IsLocalization.localization_localization_isLocalization_of_has_all_units
    M (nonZeroDivisors F[X]) (RatFunc F)
    (fun _ hu ↦ hu.mem_nonZeroDivisors)
  have hpre : (nonZeroDivisors F[X]).comap (algebraMap R[X] F[X]) =
      nonZeroDivisors R[X] := by
    ext P
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    change P.map (algebraMap R F) ≠ 0 ↔ P ≠ 0
    exact Polynomial.map_ne_zero_iff (IsFractionRing.injective R F)
  change IsLocalization (nonZeroDivisors R[X]) (RatFunc F)
  simpa only [hpre] using hloc

end RationalFunctionCoefficients

end Laguerre.RungeEffective
