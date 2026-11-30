import Laguerre.TheoremOneOne
import Laguerre.CorollaryOneTwo
import Laguerre.RootModulusSharpMain
import Laguerre.LowDegreeArithmetic
import Laguerre.GenericGalois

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
* `CorollaryOneTwo`: finiteness of the actual Galois exceptions and of
  the combined arithmetic exceptions, with every specialization, infinity,
  local Runge, and analytic coverage step proved. Exact executable
  membership tests and bounded rows are supplied; a computable global
  Runge parameter cutoff remains unfinished.

Every project proof module belongs to the transitive import closure of
these endpoints. `verification/Statements.lean` checks their literal types.
-/
