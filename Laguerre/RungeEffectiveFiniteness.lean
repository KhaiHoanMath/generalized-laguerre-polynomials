import Laguerre.RungeEffectiveElimination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Finiteness from a finite collection of decaying Runge auxiliaries

For every sufficiently large integral parameter, every integral point
lies on one of finitely many branches. On each branch an integral
auxiliary tends to zero. Its value is therefore eventually zero at
integral points. The nonzero resultant then bounds the parameter.

This theorem is qualitative in the supplied limits and branch coverage.
It does not turn an unspecified convergence threshold into an executable
bound; explicit analytic certificates are handled separately.
-/

namespace Laguerre.RungeEffective

open Polynomial Filter
open scoped Topology

/-- Integer bivariate evaluation agrees with evaluation after embedding
the coordinates and coefficients into the complex numbers. -/
theorem complex_eval₂_eq_integer_evalEval (P : ℤ[X][X]) (t y : ℤ) :
    P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (y : ℂ) =
      ((P.evalEval t y : ℤ) : ℂ) := by
  rw [← Polynomial.eval₂_evalRingHom]
  change P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (y : ℂ) =
    (Int.castRingHom ℂ) (P.eval₂ (Polynomial.evalRingHom t) y)
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro z
    simp
  · simp

/-- An integer of complex norm less than one is zero. -/
theorem integer_eq_zero_of_complex_norm_lt_one (a : ℤ) (h : ‖(a : ℂ)‖ < 1) : a = 0 := by
  have hcast : (a.natAbs : ℝ) < 1 := by simpa using h
  have hnat : a.natAbs < 1 := by exact_mod_cast hcast
  exact Int.natAbs_eq_zero.mp (by omega)

section FiniteBranches

variable {ι K : Type*} [Finite ι] [Field K]

/-- Finite analytic branch coverage and actual decay of the integral
auxiliaries rule out integral points above some parameter bound. -/
theorem exists_bound_of_finite_branches
    (φ : ℤ[X] →+* K) (hφ : Function.Injective φ)
    (F : ℤ[X][X]) (hF : Irreducible (F.map φ))
    (Q : ι → ℤ[X][X]) (hQ : ∀ i, Q i ≠ 0)
    (hdeg : ∀ i, (Q i).natDegree < F.natDegree)
    (f : ι → ℕ → ℂ)
    (hcover : ∀ᶠ t : ℕ in atTop, ∀ y : ℤ, F.evalEval (t : ℤ) y = 0 →
      ∃ i, f i t = (y : ℂ))
    (hdecay : ∀ i, Tendsto
      (fun t : ℕ ↦ (Q i).eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (f i t)) atTop (𝓝 0)) :
    ∃ B : ℕ, ∀ t > B, ¬ ∃ y : ℤ, F.evalEval (t : ℤ) y = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let E : ι → ℤ[X] := fun i ↦ F.resultant (Q i)
  let R := Finset.univ.sup (fun i ↦ integerRootBound (E i))
  have hsmall : ∀ᶠ t : ℕ in atTop, ∀ i,
      ‖(Q i).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (f i t)‖ < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hdecay i).norm.eventually_lt_const (by simp)
  have hev : ∀ᶠ t : ℕ in atTop, ¬ ∃ y : ℤ, F.evalEval (t : ℤ) y = 0 := by
    filter_upwards [hcover, hsmall, eventually_gt_atTop R] with t hct hst ht
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := hct y hy
    have hQi : (Q i).evalEval (t : ℤ) y = 0 := by
      apply integer_eq_zero_of_complex_norm_lt_one
      have hnorm := hst i
      rw [hi] at hnorm
      rw [← complex_eval₂_eq_integer_evalEval]
      simpa only [Int.cast_natCast] using hnorm
    have hE : E i ≠ 0 :=
      resultant_ne_zero_of_irreducible_map φ hφ F (Q i) hF (hQ i) (hdeg i)
    have htR := parameter_bound_of_resultant F (Q i)
      (Or.inl (by have := hdeg i; omega)) hE (t : ℤ) y hy hQi
    have hiR : integerRootBound (E i) ≤ R :=
      Finset.le_sup (f := fun i ↦ integerRootBound (E i)) (Finset.mem_univ i)
    simp only [Int.natAbs_natCast] at htR
    exact (not_lt_of_ge (htR.trans hiR)) ht
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  exact ⟨B, fun t ht ↦ hB t ht.le⟩

/-- The set of integral parameters with an integral point is finite. -/
theorem finite_integral_parameters_of_finite_branches
    (φ : ℤ[X] →+* K) (hφ : Function.Injective φ)
    (F : ℤ[X][X]) (hF : Irreducible (F.map φ))
    (Q : ι → ℤ[X][X]) (hQ : ∀ i, Q i ≠ 0)
    (hdeg : ∀ i, (Q i).natDegree < F.natDegree)
    (f : ι → ℕ → ℂ)
    (hcover : ∀ᶠ t : ℕ in atTop, ∀ y : ℤ, F.evalEval (t : ℤ) y = 0 →
      ∃ i, f i t = (y : ℂ))
    (hdecay : ∀ i, Tendsto
      (fun t : ℕ ↦ (Q i).eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (f i t)) atTop (𝓝 0)) :
    Set.Finite {t : ℕ | ∃ y : ℤ, F.evalEval (t : ℤ) y = 0} := by
  obtain ⟨B, hB⟩ := exists_bound_of_finite_branches φ hφ F hF Q hQ hdeg f hcover hdecay
  apply (Finset.finite_toSet (Finset.range (B + 1))).subset
  intro t ht
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  exact hB t (by omega) ht

end FiniteBranches

end Laguerre.RungeEffective
