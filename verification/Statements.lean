import Laguerre

/-!
# Public theorem contracts

These examples check the intended mathematical types independently of the
axiom traversal. In particular, the unrestricted arithmetic statement has
only two logarithmic-form inputs, while the measure statement has none.
-/

open Laguerre Polynomial Set Filter MeasureTheory
open scoped Topology ContDiff
attribute [local instance] Measure.Subtype.measureSpace

example (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  uniform_from_two_logarithmic_estimates hMat hSL

example : HermiteOddJetSurjectivity := hermiteOddJetSurjectivity

example : CoarseIntegralHermiteJetInterpolation := coarseIntegralHermiteJetInterpolation

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log (s : ℝ)≤(Real.log n)^6 →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_polylog_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    (s : ℝ)≤(n : ℝ)^(Real.log (Real.log n)/14) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_superpolynomial_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_subexponential_parameter_arithmetic

example (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → Odd n → 0<s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  odd_degree_uniform_from_matveev hMat

example {n : ℕ} (hn : 2≤n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s)) :
    ∃ w : ℂ, ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ)-1)),
      aeval w (Hermite.hermite n)=0 ∧ w.re=0 ∧
      aeval |w.im| (Polynomial.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ)) atTop (𝓝 w) ∧
      (fun s : ℝ => f s+(s : ℂ)-w*(Real.sqrt s : ℂ))
        =O[atTop] (fun _ => (1 : ℂ)) ∧
      IsFiniteMeasure μ ∧ μ ≪ volume ∧
      μ {t | (t : ℝ)=0}=0 ∧
      μ univ=ENNReal.ofReal (((n : ℝ)-1)/3+w.im^2/6) ∧
      (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess μ s) ∧
      (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess ν s) → ν=μ) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      (∀ s : ℝ, 0<s → ∀ r : ℕ,
        0<(-1 : ℝ)^r*iteratedDeriv (r+1) (fun s : ℝ => ‖f s‖-s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖f s‖-s) :=
  root_modulus_theorem hn hf hr

#check Laguerre.padeTable_uniform_from_two_logarithmic_estimates
#check Laguerre.exists_exact_reducible_pairs_of_matveev
#print axioms Laguerre.uniform_from_two_logarithmic_estimates
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.hermiteOddJetSurjectivity
#print axioms Laguerre.exists_polylog_parameter_arithmetic

#print axioms Laguerre.exists_subexponential_parameter_arithmetic
#print axioms Laguerre.odd_degree_uniform_from_matveev
