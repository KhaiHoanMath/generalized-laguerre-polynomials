import Laguerre.RungeLaguerreGerms
import Laguerre.RungeEffectiveFiniteness
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive integral parameters approaching the infinity branches

The actual substitution `v=1/sqrt(t)` sends positive integral parameters
to the punctured analytic neighborhood and satisfies `v⁻²=t` exactly.
It transports branch coverage and Runge decay to the hypotheses of the
integral-parameter finiteness theorem.
-/

noncomputable section
namespace Laguerre.RungeInfinity

open Polynomial Filter RungeAnalytic RungeEffective
open scoped Topology LaurentSeries

def inverseSqrtParameter (t : ℕ) : ℂ := ((Real.sqrt (t : ℝ))⁻¹ : ℝ)

theorem inverseSqrtParameter_ne_zero {t : ℕ} (ht : 0 < t) : inverseSqrtParameter t ≠ 0 := by
  have hreal : 0 < (t : ℝ) := by exact_mod_cast ht
  simp only [inverseSqrtParameter, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact ne_of_gt (Real.sqrt_pos.mpr hreal)

@[simp] theorem inverseSqrtParameter_inverse_square (t : ℕ) :
    (inverseSqrtParameter t)⁻¹ ^ 2 = (t : ℂ) := by
  simp only [inverseSqrtParameter, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg t), Complex.ofReal_natCast]

theorem inverseSqrtParameter_tendsto :
    Tendsto inverseSqrtParameter atTop (𝓝[≠] (0 : ℂ)) := by
  have hr : Tendsto (fun t : ℕ => (Real.sqrt (t : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Tendsto inverseSqrtParameter atTop (𝓝 (0 : ℂ)) := by
    change Tendsto (Complex.ofReal ∘ fun t : ℕ => (Real.sqrt (t : ℝ))⁻¹)
      atTop (𝓝 (0 : ℂ))
    convert Complex.continuous_ofReal.continuousAt.tendsto.comp hr using 1
    simp only [Complex.ofReal_zero]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
  exact inverseSqrtParameter_ne_zero ht

theorem parameterFunctions_at_integer (t : ℕ) :
    (Pi.evalRingHom (fun _ : ℂ => ℂ) (inverseSqrtParameter t)).comp parameterFunctions =
      Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) := by
  rw [parameterFunctions_eval, inverseSqrtParameter_inverse_square]

/-- The actual finite analytic factorization covers every sufficiently
large integral point of the cover equation. -/
theorem eventual_integer_root_coverage {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (F : ℤ[X][X]) (r : ι → GenericField n)
    (hfactor : F.map (integerParameterMap (GenericField n)) =
      ∏ i, (X - C (r i)))
    (f : ι → ℂ → ℂ) (hf : ∀ i, Represents (splittingEmbedding hn (r i)) (f i)) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℤ, F.evalEval (t : ℤ) y = 0 →
      ∃ i, f i (inverseSqrtParameter t) = (y : ℂ) := by
  have he := inverseSqrtParameter_tendsto.eventually
    (eventual_root_coverage hn F r hfactor f hf)
  filter_upwards [he] with t ht
  intro y hy
  apply ht (y : ℂ)
  rw [inverseSqrtParameter_inverse_square, Polynomial.eval_map]
  simpa [complex_eval₂_eq_integer_evalEval, hy]

theorem integer_polynomial_tendsto_zero_atTop {n : ℕ} (hn : 0 < n)
    (x : GenericField n) {f : ℂ → ℂ}
    (hf : Represents (splittingEmbedding hn x) f) (P : ℤ[X][X])
    (hv : infinityValuation hn (P.eval₂ (integerParameterMap (GenericField n)) x) < 1) :
    Tendsto (fun t : ℕ => P.eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t : ℂ))
      (f (inverseSqrtParameter t))) atTop (𝓝 0) := by
  have ht := (integer_polynomial_tendsto_zero hn x hf P hv).comp inverseSqrtParameter_tendsto
  convert ht using 1
  funext t
  change _ = (Pi.evalRingHom (fun _ : ℂ => ℂ) (inverseSqrtParameter t))
    (P.eval₂ parameterFunctions f)
  rw [Polynomial.hom_eval₂, parameterFunctions_at_integer]
  rfl

end Laguerre.RungeInfinity
