import Laguerre.AppellFibers
import Laguerre.AppellBivariateDegrees
import Laguerre.PolynomialScaleSeparation

/-!
# Uniform Appell trace separation for growing scales

The two integral obstruction determinants remain nonzero uniformly for
all sufficiently large degrees and all nonexceptional integer scales
2 <= c <= n^(1/3472). Applying the existing
four-fiber calculation gives uniform separation for every rational trace
and every proper rational degree parameter.

Reciprocity bounds each determinant's parameter degree by 1736. The proof
treats the two determinants separately and tolerates specialization degree
drops. `AppellIrreducibilityRational` supplies the convolution and arithmetic
inputs and proves irreducibility of the actual rational-parameter family.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial
attribute [local irreducible] obstruction

private def doubleEval (n c : ℤ) : ℤ[X][X] →+* ℤ :=
  (evalRingHom n).comp (Polynomial.mapRingHom (evalRingHom c))

private theorem doubleEval_apply (n c : ℤ) (P : ℤ[X][X]) :
    doubleEval n c P = (P.map (evalRingHom c)).eval n := rfl

private theorem doubleEval_X (n c : ℤ) : doubleEval n c (X : ℤ[X][X]) = n := by
  simp only [doubleEval,RingHom.comp_apply,Polynomial.coe_mapRingHom,
    Polynomial.map_X,Polynomial.coe_evalRingHom,eval_X]

private theorem doubleEval_CX (n c : ℤ) : doubleEval n c (C (X : ℤ[X])) = c := by
  simp only [doubleEval,RingHom.comp_apply,Polynomial.coe_mapRingHom,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C,eval_X]

private theorem doubleEval_obstruction (n c : ℤ) (P Q : ℤ[X][X]) (k l : ℕ) :
    doubleEval n c (obstruction P Q k l) =
      obstruction (doubleEval n c P) (doubleEval n c Q) k l :=
  map_obstruction (doubleEval n c) P Q k l

private theorem doubleEval_obstruction_X_CX (n c : ℤ) (k l : ℕ) :
    doubleEval n c (obstruction (X : ℤ[X][X]) (C (X : ℤ[X])) k l) =
      obstruction n c k l :=
  (doubleEval_obstruction n c X (C X) k l).trans
    (congrArg₂ (fun N C : ℤ => obstruction N C k l)
      (doubleEval_X n c) (doubleEval_CX n c))

private def degreeScaleObstruction (k l : ℕ) : ℤ[X][X] :=
  obstruction (X : ℤ[X][X]) (C (X : ℤ[X])) k l

private theorem degreeScaleObstruction_eval (k l : ℕ) (n c : ℤ) :
    ((degreeScaleObstruction k l).map (evalRingHom c)).eval n =
      obstruction n c k l :=
  (doubleEval_apply n c (obstruction (X : ℤ[X][X]) (C (X : ℤ[X])) k l)).symm.trans
    (doubleEval_obstruction_X_CX n c k l)

private theorem eventually_obstruction_explicit_scale (k l : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      1 ≤ c → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) → obstruction (11 : ℤ) c k l ≠ 0 →
        obstruction (n : ℤ) c k l ≠ 0 := by
  have hdegree (i : ℕ) : ((degreeScaleObstruction k l).coeff i).natDegree ≤ 1736 :=
    obstruction_bivariate_coefficient_degree k l i
  obtain ⟨N,hN⟩ := exists_uniform_scale_nonvanishing_of_degree_bound
    (degreeScaleObstruction k l) 1736 (by decide) hdegree
  norm_num only [Nat.cast_ofNat, show (2 : ℝ)*1736=3472 by norm_num] at hN
  refine ⟨N,?_⟩
  intro n hn c hc hscale htest
  have hzero : (degreeScaleObstruction k l).map (evalRingHom c) ≠ 0 := by
    intro hz
    apply htest
    rw [← degreeScaleObstruction_eval,hz,eval_zero]
  have h := hN n hn c hc hscale hzero
  rwa [degreeScaleObstruction_eval] at h

/-- Both obstruction determinants are nonzero uniformly up to the
explicit scale `n^(1/3472)`, outside the proved finite exceptional set. -/
theorem eventually_obstructions_explicit_scale :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      obstruction (n : ℤ) c 2 3 ≠ 0 ∧ obstruction (n : ℤ) c 1 2 ≠ 0 := by
  obtain ⟨N₀,hN₀⟩ := eventually_obstruction_explicit_scale 2 3
  obtain ⟨N₁,hN₁⟩ := eventually_obstruction_explicit_scale 1 2
  refine ⟨max N₀ N₁,?_⟩
  intro n hn c hc htest hscale
  exact ⟨hN₀ n (by omega) c (by omega) hscale (fun h => htest ⟨hc,Or.inl h⟩),
    hN₁ n (by omega) c (by omega) hscale (fun h => htest ⟨hc,Or.inr h⟩)⟩

/-- Existential-exponent interface retained for the explicit obstruction bound. -/
theorem eventually_obstructions_growing_scale :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^η →
      obstruction (n : ℤ) c 2 3 ≠ 0 ∧ obstruction (n : ℤ) c 1 2 ≠ 0 :=
  ⟨1/3472,by norm_num,eventually_obstructions_explicit_scale⟩

/-- The actual rational four-fiber condition holds uniformly throughout
the explicit scale range `2≤c≤n^(1/3472)`, with no trace-separation premise. -/
theorem eventually_four_fibers_explicit_scale :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ z d : ℚ, 0 < d → d < n →
        ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
          fiberValue n c z d i ≠ 0 ∧ fiberValue n c z d j ≠ 0 := by
  obtain ⟨N,hN⟩ := eventually_obstructions_explicit_scale
  refine ⟨max N 6,?_⟩
  intro n hn c hc htest hscale z d hd hdn
  have hnN : N ≤ n := (le_max_left ..).trans hn
  have hn6 : 6 ≤ n := (le_max_right ..).trans hn
  obtain ⟨h0,h1⟩ := hN n hnN c hc htest hscale
  have transfer (k l : ℕ) (h : obstruction (n : ℤ) c k l ≠ 0) :
      obstruction (n : ℚ) c k l ≠ 0 := by
    have he := map_obstruction (Int.castRingHom ℚ) (n : ℤ) c k l
    have hcast : ((obstruction (n : ℤ) c k l : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
    simpa only [Int.cast_natCast] using (he ▸ hcast)
  simpa only [Int.cast_natCast] using four_fiber_separation (n : ℤ) c
    (by exact_mod_cast hn6) hc z d hd (by exact_mod_cast hdn)
    (transfer 2 3 h0) (transfer 1 2 h1)

/-- Existential-exponent interface retained for the exact four-fiber theorem. -/
theorem eventually_four_fibers_growing_scale :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^η →
      ∀ z d : ℚ, 0 < d → d < n →
        ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
          fiberValue n c z d i ≠ 0 ∧ fiberValue n c z d j ≠ 0 :=
  ⟨1/3472,by norm_num,eventually_four_fibers_explicit_scale⟩

end Laguerre.Appell
