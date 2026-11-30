import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Effective elimination of integral points after Runge cancellation

Once an integral Runge auxiliary vanishes, the cover equation and the
auxiliary have a common zero. Their resultant is then a polynomial in the
integral parameter alone. A nonzero integer root divides the trailing
coefficient of that polynomial, so its absolute value is bounded by the
absolute value of a completely explicit coefficient.

The argument also accepts a directly verified Bezout identity. It proves
the parameter bound from polynomial data; no boundedness or decidability
of an integral-point set is assumed.
-/

namespace Laguerre.RungeEffective

open Polynomial
open scoped Polynomial

/-- A bound for every integer root, including zero. -/
def integerRootBound (p : ℤ[X]) : ℕ := p.trailingCoeff.natAbs

/-- Nonzero integer roots divide the first nonzero coefficient. -/
theorem isRoot_dvd_trailingCoeff {p : ℤ[X]} {t : ℤ} (ht : p.IsRoot t)
    (ht0 : t ≠ 0) : t ∣ p.trailingCoeff := by
  let q := p /ₘ (X - C 0) ^ p.rootMultiplicity 0
  have he : t ^ p.rootMultiplicity 0 * q.eval t = 0 := by
    have h := congrArg (Polynomial.eval t) (p.pow_mul_divByMonic_rootMultiplicity_eq 0)
    simpa [q, ht.eq_zero] using h
  have hq : q.IsRoot t := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht0)
  have hq0 : q.coeff 0 = p.trailingCoeff := by
    simpa [q, coeff_zero_eq_eval_zero] using
      (Polynomial.eval_divByMonic_eq_trailingCoeff_comp (p := p) (t := (0 : ℤ)))
  exact hq0 ▸ hq.dvd_coeff_zero

theorem natAbs_le_integerRootBound {p : ℤ[X]} (hp : p ≠ 0) {t : ℤ}
    (ht : p.IsRoot t) : t.natAbs ≤ integerRootBound p := by
  by_cases ht0 : t = 0
  · simp [ht0, integerRootBound]
  exact Int.natAbs_le_of_dvd_ne_zero (isRoot_dvd_trailingCoeff ht ht0)
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp)

/-- A finite, directly executable search for the integer roots of a
nonzero polynomial. -/
def integerRootSearch (p : ℤ[X]) : Finset ℤ :=
  ((Finset.range (2 * integerRootBound p + 1)).image
    (fun k : ℕ ↦ (k : ℤ) - integerRootBound p)).filter (fun t ↦ p.eval t = 0)

theorem mem_integerRootSearch {p : ℤ[X]} (hp : p ≠ 0) (t : ℤ) :
    t ∈ integerRootSearch p ↔ p.IsRoot t := by
  simp only [integerRootSearch, Finset.mem_filter, IsRoot.def]
  constructor
  · exact fun h ↦ h.2
  · intro ht
    have h := natAbs_le_integerRootBound hp ht
    have ha : (t.natAbs : ℤ) ≤ (integerRootBound p : ℤ) := by exact_mod_cast h
    rw [Int.natCast_natAbs] at ha
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    refine ⟨Finset.mem_image.mpr ⟨(t + integerRootBound p).toNat, ?_, ?_⟩, ht⟩
    · simp only [Finset.mem_range]
      omega
    · omega

/-- Evaluating a Bezout elimination identity at a common zero produces
an actual zero of the univariate elimination polynomial. -/
theorem isRoot_of_bezout_identity (F P U V : ℤ[X][X]) (E : ℤ[X])
    (hbezout : F * U + P * V = C E) (t y : ℤ)
    (hF : F.evalEval t y = 0) (hP : P.evalEval t y = 0) : E.IsRoot t := by
  have h := congrArg (Polynomial.evalEval t y) hbezout
  simpa only [IsRoot.def, evalEval_add, evalEval_mul, evalEval_C, hF, hP, zero_mul, zero_add]
    using h.symm

/-- A nonzero elimination polynomial supplies a concrete parameter bound. -/
theorem parameter_bound_of_bezout_identity (F P U V : ℤ[X][X]) (E : ℤ[X])
    (hE : E ≠ 0) (hbezout : F * U + P * V = C E) (t y : ℤ)
    (hF : F.evalEval t y = 0) (hP : P.evalEval t y = 0) :
    t.natAbs ≤ integerRootBound E :=
  natAbs_le_integerRootBound hE
    (isRoot_of_bezout_identity F P U V E hbezout t y hF hP)

/-- The resultant vanishes at every integral common zero. Its degree
parameters are fixed before specialization, so degree drops cause no gap. -/
theorem resultant_isRoot_of_common_zero (F P : ℤ[X][X])
    (hdegree : F.natDegree ≠ 0 ∨ P.natDegree ≠ 0) (t y : ℤ)
    (hF : F.evalEval t y = 0) (hP : P.evalEval t y = 0) :
    (F.resultant P).IsRoot t := by
  obtain ⟨U, V, _, _, hbezout⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant F P le_rfl le_rfl hdegree
  exact isRoot_of_bezout_identity F P U V _ hbezout t y hF hP

/-- Resultant elimination yields an explicit finite interval containing
the integral parameter of every common zero. -/
theorem parameter_bound_of_resultant (F P : ℤ[X][X])
    (hdegree : F.natDegree ≠ 0 ∨ P.natDegree ≠ 0)
    (hresultant : F.resultant P ≠ 0) (t y : ℤ)
    (hF : F.evalEval t y = 0) (hP : P.evalEval t y = 0) :
    t.natAbs ≤ integerRootBound (F.resultant P) :=
  natAbs_le_integerRootBound hresultant
    (resultant_isRoot_of_common_zero F P hdegree t y hF hP)

/-- An auxiliary of smaller degree cannot contain an irreducible cover
equation as a factor. Consequently its elimination polynomial is nonzero.
The coefficient embedding can be the actual rational function field. -/
theorem resultant_ne_zero_of_irreducible_map {K : Type*} [Field K]
    (φ : ℤ[X] →+* K) (hφ : Function.Injective φ) (F P : ℤ[X][X])
    (hF : Irreducible (F.map φ)) (hP : P ≠ 0) (hdeg : P.natDegree < F.natDegree) :
    F.resultant P ≠ 0 := by
  have hPm : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hP
  have hcop : IsCoprime (F.map φ) (P.map φ) := by
    apply hF.coprime_iff_not_dvd.mpr
    intro hdiv
    have hle := Polynomial.natDegree_le_of_dvd hdiv hPm
    rw [Polynomial.natDegree_map_eq_of_injective hφ,
      Polynomial.natDegree_map_eq_of_injective hφ] at hle
    omega
  have hres := Polynomial.resultant_ne_zero (F.map φ) (P.map φ) hcop
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.resultant_map_map] at hres
  exact fun hzero ↦ hres (by simp [hzero])

end Laguerre.RungeEffective
