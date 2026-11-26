import Laguerre.InertiaOrbit
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Elementary bridges for actual inertia actions

Injective equivariant maps preserve orbit cardinalities. A prime ideal
above `(p)` has residue characteristic `p`. These facts connect the
number-field inertia denominator theorem to the actual polynomial root
action without replacing either action by an abstract model.
-/

noncomputable section
namespace Laguerre
open MulAction Polynomial Ideal IsDedekindDomain

/-- An injective equivariant map preserves the cardinality of each orbit. -/
theorem orbit_ncard_eq_of_injective_equivariant {G α β : Type*} [Monoid G]
    [MulAction G α] [MulAction G β] (f : α → β) (hf : Function.Injective f)
    (hequiv : ∀ g : G, ∀ x : α, f (g • x) = g • f x) (x : α) :
    (MulAction.orbit G x).ncard = (MulAction.orbit G (f x)).ncard := by
  have himage : f '' MulAction.orbit G x = MulAction.orbit G (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨g,rfl⟩,rfl⟩
      rw [hequiv]
      exact MulAction.mem_orbit (f x) g
    · rintro ⟨g,rfl⟩
      exact ⟨g • x,MulAction.mem_orbit x g,hequiv g x⟩
  rw [←himage,Set.ncard_image_of_injective _ hf]

/-- The orbit of a splitting-field root as a root subtype has the same
cardinality as its orbit in the ambient splitting field. -/
theorem splitting_root_orbit_ncard {K : Type*} [Field K] (f : K[X])
    (I : Subgroup f.Gal) (x : f.rootSet f.SplittingField) :
    (MulAction.orbit I x).ncard =
      (MulAction.orbit I (x : f.SplittingField)).ncard := by
  apply orbit_ncard_eq_of_injective_equivariant Subtype.val Subtype.val_injective
  intro g y
  rfl

/-- Any prime ideal above the rational prime ideal `(p)` has residue
characteristic `p`. -/
theorem residue_charP_of_liesOver {B : Type*} [CommRing B]
    {p : ℕ} (hp : p.Prime) (P : Ideal B) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : CharP (B ⧸ P) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  have hmem : (p:B) ∈ P := by
    simpa using
      (Ideal.mem_of_liesOver P (Ideal.span {(p:ℤ)}) (p:ℤ)).mp
        (Ideal.subset_span (Set.mem_singleton (p:ℤ)))
  simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem

end Laguerre
