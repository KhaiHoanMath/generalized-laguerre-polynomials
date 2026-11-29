import Laguerre.EffectiveIrreducibilityFromTheta
import Laguerre.EffectivePrimitivity
import Laguerre.EffectivePrimitiveGalois

/-! A closed natural arithmetic cutoff from a single numerical Chebyshev
certificate. All logarithm, root, factor and finite-group estimates are
supplied by the actual proved theorems in the imported development. -/

namespace Laguerre.EffectiveCutoff
open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A natural expression for the entire uniform degree cutoff, as a
function of the logarithmic starting point of the Chebyshev certificate. -/
def uniformArithmeticCutoff (T : ℕ) : ℕ :=
  max (uniformIrreducibilityCutoff T)
    (max (primitiveCutoff T) (primitiveAlternatingCutoff T))

/-- The only premise is the displayed numerical Chebyshev estimate.
Every degree and every positive integral parameter satisfy the actual
arithmetic conclusion at the named natural cutoff. -/
theorem uniformFrom_explicit_of_theta {T : ℕ} (hθ : ThetaLogSquareBound T) :
    UniformFrom (uniformArithmeticCutoff T) := by
  intro n s hn hs
  have hi := uniform_irreducible_explicit_of_theta hθ ((le_max_left _ _).trans hn) hs
  have hrest := (le_max_right _ _).trans hn
  have hp := galois_primitive_explicit hθ ((le_max_left _ _).trans hrest) hs hi
  exact ⟨hi,primitive_containsAlternating_explicit hθ
    ((le_max_right _ _).trans hrest) hs hi hp⟩

end Laguerre.EffectiveCutoff
