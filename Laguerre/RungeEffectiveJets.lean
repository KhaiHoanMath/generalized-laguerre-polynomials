import Laguerre.RungeEffectiveKernel
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Finite Laurent-jet construction of a Runge auxiliary

For a local parameter `v`, write the cover coordinates as
`T = v⁻ᵉ` and `Y = v⁻ᵏ f(v)`. If the coefficients of `f` belong to a
number field of degree `q`, cancelling the first `N+1` coefficients of a
normalized polynomial imposes at most `q*(N+1)` rational linear equations.

The dimension inequality `e*q < d` gives an explicit rectangle of
monomials with more coefficients than equations. The integral kernel
construction supplies a nonzero auxiliary of degree less than `d` in `Y`.
This is the finite linear-algebra part of Runge's method, following the
vanishing-function construction in Beukers--Tengely, Section 3:
https://shrek.unideb.hu/~tengely/BTRunge.pdf

No existence of integral-point bounds is an input. Applying these lemmas
to a particular cover still requires its actual coefficient field and a
quantitative convergence estimate for the local expansions.
-/

namespace Laguerre.RungeEffective

open Polynomial Matrix Module
open scoped Polynomial PowerSeries

/-- A sufficient degree in the parameter for the Runge rectangle. -/
def auxiliaryParameterDegree (k d q : ℕ) : ℕ := q * (k * (d - 1) + 1)

/-- A common pole order for the monomials in that rectangle. -/
def auxiliaryPoleOrder (e k d q : ℕ) : ℕ :=
  e * auxiliaryParameterDegree k d q + k * (d - 1)

/-- A proper arithmetic infinity orbit leaves strictly more unknowns
than principal-part conditions. -/
theorem jet_constraints_lt_unknowns {e k d q : ℕ} (h : e * q < d) :
    (auxiliaryPoleOrder e k d q + 1) * q <
      (auxiliaryParameterDegree k d q + 1) * d := by
  let M := auxiliaryParameterDegree k d q
  have hd : 0 < d := by omega
  have hmul : (e * q + 1) * M ≤ d * M :=
    Nat.mul_le_mul_right M (by omega)
  have heq : (auxiliaryPoleOrder e k d q + 1) * q = (e * q + 1) * M := by
    dsimp [auxiliaryPoleOrder, M, auxiliaryParameterDegree]
    ring
  rw [heq]
  calc
    (e * q + 1) * M ≤ d * M := hmul
    _ < (M + 1) * d := by nlinarith

section JetMatrix

variable {K : Type*} [Field K] [Algebra ℚ K]
variable {q c N : ℕ}

/-- Rational coordinates of a finite collection of power-series jets. -/
noncomputable def jetMatrix (b : Basis (Fin q) ℚ K) (B : Fin c → K⟦X⟧)
    (N : ℕ) : Matrix (Fin ((N + 1) * q)) (Fin c) ℚ :=
  fun row col ↦
    b.repr (PowerSeries.coeff (finProdFinEquiv.symm row).1 (B col))
      (finProdFinEquiv.symm row).2

/-- The integral linear combination of the normalized monomials. -/
noncomputable def jetCombination (B : Fin c → K⟦X⟧) (z : Fin c → ℤ) : K⟦X⟧ :=
  ∑ j, (z j : ℚ) • B j

/-- A kernel vector really cancels the power-series coefficients; the
rational coordinate matrix introduces no additional assumption. -/
theorem coeff_jetCombination_eq_zero (b : Basis (Fin q) ℚ K)
    (B : Fin c → K⟦X⟧) (z : Fin c → ℤ)
    (hz : jetMatrix b B N *ᵥ (fun j ↦ (z j : ℚ)) = 0)
    (ν : ℕ) (hν : ν ≤ N) :
    PowerSeries.coeff ν (jetCombination B z) = 0 := by
  apply b.repr.injective
  ext i
  have h := congrFun hz (finProdFinEquiv (⟨ν, by omega⟩, i))
  simpa [jetMatrix, Matrix.mulVec, dotProduct, jetCombination,
    PowerSeries.coeff_smul, Finset.sum_apply, mul_comm] using h

/-- Explicit integral coefficients cancel any prescribed finite jet
system with fewer rational conditions than unknowns. -/
theorem exists_nonzero_integral_jet_cancellation (b : Basis (Fin q) ℚ K)
    (B : Fin c → K⟦X⟧) (hsize : (N + 1) * q < c) :
    ∃ z : Fin c → ℤ, z ≠ 0 ∧
      ∀ ν ≤ N, PowerSeries.coeff ν (jetCombination B z) = 0 := by
  let z := rationalIntegralKernelVector (jetMatrix b B N) hsize
  obtain ⟨hne, hker⟩ := rationalIntegralKernelVector_spec (jetMatrix b B N) hsize
  exact ⟨z, hne, coeff_jetCombination_eq_zero b B z hker⟩

end JetMatrix

section PolynomialRectangle

/-- The bivariate polynomial with the supplied rectangular coefficients. -/
noncomputable def rectanglePolynomial (M d : ℕ) (z : Fin ((M + 1) * d) → ℤ) :
    ℤ[X][X] :=
  ∑ i : Fin (M + 1), ∑ j : Fin d,
    Polynomial.monomial j.val
      (Polynomial.monomial i.val (z (finProdFinEquiv (i, j))))

theorem rectanglePolynomial_coeff (M d : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (i : Fin (M + 1)) (j : Fin d) :
    ((rectanglePolynomial M d z).coeff j.val).coeff i.val =
      z (finProdFinEquiv (i, j)) := by
  simp [rectanglePolynomial, Polynomial.coeff_monomial, ← Fin.ext_iff]

theorem rectanglePolynomial_ne_zero (M d : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (hz : z ≠ 0) : rectanglePolynomial M d z ≠ 0 := by
  intro hp
  apply hz
  funext col
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective col
  have h := rectanglePolynomial_coeff M d z i j
  rw [hp] at h
  simpa using h.symm

theorem rectanglePolynomial_degree_lt (M d : ℕ) (z : Fin ((M + 1) * d) → ℤ) :
    (rectanglePolynomial M d z).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  simp only [rectanglePolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro k _
  exact Polynomial.coeff_monomial_of_ne _ (by omega)

end PolynomialRectangle

section RungeRectangle

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The normalized local monomial for `T^i Y^j`, where
`T = v⁻ᵉ` and `Y = v⁻ᵏ f(v)`. -/
noncomputable def normalizedMonomialSeries (f : K⟦X⟧) (e k M d : ℕ) :
    Fin ((M + 1) * d) → K⟦X⟧ := fun col ↦
  let ij := finProdFinEquiv.symm col
  PowerSeries.X ^ (e * M + k * (d - 1) - (e * ij.1.val + k * ij.2.val)) * f ^ ij.2.val

theorem monomial_pole_order_le (e k M d : ℕ) (i : Fin (M + 1)) (j : Fin d) :
    e * i.val + k * j.val ≤ e * M + k * (d - 1) := by
  have hi : i.val ≤ M := by omega
  have hj : j.val ≤ d - 1 := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left e hi) (Nat.mul_le_mul_left k hj)

/-- A proper infinity orbit produces a nonzero integral auxiliary with
smaller `Y`-degree and a completely cancelled principal part.

Here `q` is the degree of the actual local coefficient field, not the
degree of an arbitrarily larger splitting field. -/
theorem exists_integral_Runge_auxiliary {q e k d : ℕ}
    (b : Basis (Fin q) ℚ K) (f : K⟦X⟧) (hsize : e * q < d) :
    let M := auxiliaryParameterDegree k d q
    let N := auxiliaryPoleOrder e k d q
    ∃ z : Fin ((M + 1) * d) → ℤ,
      rectanglePolynomial M d z ≠ 0 ∧
      (rectanglePolynomial M d z).natDegree < d ∧
      ∀ ν ≤ N, PowerSeries.coeff ν
        (jetCombination (normalizedMonomialSeries f e k M d) z) = 0 := by
  dsimp only
  obtain ⟨z, hz, hjet⟩ := exists_nonzero_integral_jet_cancellation b
    (normalizedMonomialSeries f e k (auxiliaryParameterDegree k d q) d)
    (jet_constraints_lt_unknowns hsize)
  have hp := rectanglePolynomial_ne_zero _ _ z hz
  exact ⟨z, hp, (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
    (rectanglePolynomial_degree_lt _ _ z), hjet⟩

end RungeRectangle

end Laguerre.RungeEffective
