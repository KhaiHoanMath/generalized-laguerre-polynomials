import Laguerre.MatrixEnergy

/-!
# Prime norms on a number field

The hypotheses bundled in `PrimeNorms` are realized by embedding the finite
extension into an algebraic closure of each p-adic field. This makes the
valuation choices in the energy theorem available without extra assumptions.
-/

noncomputable section
namespace Laguerre.Adelic

namespace PrimeNorms

variable (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

/-- A choice of the usual normalized prime norms on any finite extension of ℚ. -/
def canonical : PrimeNorms E where
  norm := extendedPrimeNorm E
  nonneg p x := by
    let : Fact p.val.Prime := ⟨p.property⟩
    exact norm_nonneg ((IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl p.val) x)
  nonarchimedean p x y := by
    let : Fact p.val.Prime := ⟨p.property⟩
    let e : E →ₐ[ℚ] PadicAlgCl p.val := IsAlgClosed.lift
    change ‖e (x+y)‖ ≤ max ‖e x‖ ‖e y‖
    rw [map_add]
    exact PadicAlgCl.isNonarchimedean p.val _ _
  on_rat := extendedPrimeNorm_rat

@[simp] theorem canonical_norm (p : Nat.Primes) (x : E) :
    (canonical E).norm p x = extendedPrimeNorm E p x := rfl

/-- The canonical bundled valuation agrees with the normalized valuation
already used in the product-formula development. -/
@[simp] theorem canonical_place (p : Nat.Primes) :
    (canonical E).place p = normalizedValuation E p := rfl

end PrimeNorms

end Laguerre.Adelic
