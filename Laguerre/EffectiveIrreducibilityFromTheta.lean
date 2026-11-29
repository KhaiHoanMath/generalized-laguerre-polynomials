import Laguerre.EffectiveSmallParameter
import Laguerre.EffectiveLargeParameter

/-! A closed uniform irreducibility cutoff conditional only on a numerical
Chebyshev estimate. The scalar logarithm estimate used by the final
endpoint is the actual proved theorem, with its natural coefficient. -/

namespace Laguerre.EffectiveCutoff
open Real

/-- Uniform irreducibility with every cutoff specified, retaining the
scalar estimate and the numerical theta estimate as explicit inputs. -/
theorem uniform_irreducible_of_scalar_and_theta {C T L n s : ℕ} (k : ℕ)
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate (C : ℝ) k)
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 50000002≤L)
    (hn : max (max 2 ((11+nearbyHeightConstant C k 192)^16)) (3^L)≤n)
    (hs : 0<s) : Irreducible (H n (s : ℚ)) := by
  have hsmall : 3^L≤n := (le_max_right _ _).trans hn
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hsmall
  have hlog := log_ge_of_three_pow hsmall
  have hLreal : (50000002 : ℝ)≤L := by exact_mod_cast hL
  apply irreducible_from_two_estimates n s hn0 hs (by linarith)
  · exact fun hsize=>small_parameter_irreducible_of_theta_bound hθ hT hL hsmall hs hsize
  · intro hred
    by_contra! hlarge
    exact hred (integral_large_parameter_of_scalar k hC hEstimate n s
      ((le_max_left _ _).trans hn) hs hlarge)

/-- Closed uniform irreducibility threshold, parameterized by the
logarithmic starting point of the numerical theta certificate. -/
def uniformIrreducibilityCutoff (T : ℕ) : ℕ :=
  max (max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16))
    (smallParameterCutoff T)

/-- The only remaining premise is the stated numerical theta estimate;
every scalar, geometric, factor, and cutoff input is supplied internally. -/
theorem uniform_irreducible_explicit_of_theta {T n s : ℕ}
    (hθ : ThetaLogSquareBound T)
    (hn : max (max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16))
      (3^(max (T+1) 50000002))≤n)
    (hs : 0<s) : Irreducible (H n (s : ℚ)) :=
  uniform_irreducible_of_scalar_and_theta 4
    (le_trans (by decide) Slab.scalarNaturalCoefficient_ge_two)
    Slab.exponential_prime_logarithm_estimate_nat hθ (le_max_left _ _) (le_max_right _ _)
    hn hs

/-- A literal all-parameter irreducibility cutoff at `T = 2,000,000`, with
the numerical theta estimate retained as an explicit input to this component theorem. -/
theorem uniform_irreducible_explicit_of_theta_2000000 {n s : ℕ}
    (hθ : ThetaLogSquareBound 2000000)
    (hn : max (max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16))
      (3^50000002)≤n)
    (hs : 0<s) : Irreducible (H n (s : ℚ)) :=
  uniform_irreducible_of_scalar_and_theta 4
    (le_trans (by decide) Slab.scalarNaturalCoefficient_ge_two)
    Slab.exponential_prime_logarithm_estimate_nat hθ (by decide) (by decide) hn hs

end Laguerre.EffectiveCutoff
