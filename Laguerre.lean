import Laguerre.TheoremOneOne
import Laguerre.RootModulusSharpMain
import Laguerre.LowDegreeArithmetic
import Laguerre.GenericGalois
import Laguerre.EffectiveRungeGroups
import Laguerre.RungeArithmeticFixedField

/-!
# Main results for generalized Laguerre polynomials

* `TheoremOneOne`: effective uniform irreducibility and alternating
  containment, exact reducibility search, the exponential Padé table,
  and symmetric Galois image in degrees congruent to 2 or 3 modulo 4.
* `RootModulusSharpMain`: the root-modulus representation, density,
  exact support, Hermite mass, and strict derivative and mass bounds.
* `LowDegreeArithmetic`: degrees one through four, including the exact
  quartic Pell criterion.
* `GenericGalois`: the full generic symmetric action in characteristic zero.
* `EffectiveRungeGroups` and `RungeArithmeticFixedField`: the proved group
  and arithmetic prime-fiber steps toward the remaining Galois-exception
  part of Corollary 1.2; an effective Runge bound is still required.

Every project proof module belongs to the transitive import closure of
these endpoints. `verification/Statements.lean` checks their literal types.
-/
