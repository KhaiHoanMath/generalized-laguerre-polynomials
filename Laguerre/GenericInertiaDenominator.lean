import Laguerre.PerfectInertiaOrbit
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Actual inertia denominators over a characteristic-zero parameter ring

This specializes the perfect-residue argument to the integral closure of
`F[S]` in an arbitrary finite Galois extension of `F(S)`. The inertia fixed
field and its integral closure, together with both perfect residue fields,
are constructed internally. No number-field or finite-residue assumption
is made.
-/

noncomputable section
namespace Laguerre
open Polynomial IsDedekindDomain MulAction Ideal Finset
open scoped Classical Pointwise

variable (F L:Type*) [Field F] [CharZero F] [Field L]
  [Algebra (RatFunc F) L] [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L]

local instance : IsDedekindDomain (integralClosure F[X] L) :=
  integralClosure.isDedekindDomain F[X] (RatFunc F) L
local instance : IsFractionRing (integralClosure F[X] L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension F[X] (RatFunc F) L _
local instance : Module.Finite F[X] (integralClosure F[X] L) :=
  IsIntegralClosure.finite F[X] (RatFunc F) L _
local instance : Module.IsTorsionFree F[X] (integralClosure F[X] L) := by
  let : Module.IsTorsionFree F[X] L := .trans_faithfulSMul F[X] (RatFunc F) L
  exact IsIntegralClosure.isTorsionFree F[X] L

/-- A finite set invariant under actual parameter-prime inertia has
the predicted slope denominator. The unramified fixed-field model is
constructed in the proof rather than included in the hypotheses. -/
theorem generic_inertia_invariant_set_denominator
    (w:HeightOneSpectrum (integralClosure F[X] L)) (S:Finset L) (N e:ℕ)
    (hstable:∀σ:w.asIdeal.inertia Gal(L/RatFunc F),∀x:L,x∈S↔σ • x∈S)
    (hvalue:∀x∈S,(w.valuation L x)^N=
      WithZero.exp (-((e*w.asIdeal.ramificationIdx F[X]:ℕ):ℤ))) :
    N∣e*S.card := by
  let A:=F[X]
  let K:=RatFunc F
  let B:=integralClosure A L
  let I:=w.asIdeal.inertia Gal(L/K)
  let E:IntermediateField K L:=FixedPoints.intermediateField I
  let R:=integralClosure A E
  have : IsGaloisGroup I E L:=IsGaloisGroup.subgroup Gal(L/K) K L I
  let φ:R→ₐ[A]B:=(E.val.restrictScalars A).mapIntegralClosure
  let : Algebra R B:=φ.toRingHom.toAlgebra
  let : Algebra R L:=((algebraMap E L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L:=IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B L:=IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have : IsScalarTower A R B:=IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    exact φ.commutes x)
  have : IsFractionRing R E:=IsIntegralClosure.isFractionRing_of_finite_extension A K E R
  have : IsDedekindDomain R:=integralClosure.isDedekindDomain A K E
  have : Module.Finite A R:=IsIntegralClosure.finite A K E R
  have : Module.Finite R B:=Module.Finite.right A R B
  have : Module.IsTorsionFree R B:=by
    rw [Module.isTorsionFree_iff_faithfulSMul]
    apply Algebra.IsAlgebraic.faithfulSMul_tower_top A
  let p:HeightOneSpectrum A:=w.under A
  let u:HeightOneSpectrum R:=w.under R
  have : w.asIdeal.LiesOver p.asIdeal:=inferInstanceAs
    (w.asIdeal.LiesOver (w.asIdeal.under A))
  have : w.asIdeal.LiesOver u.asIdeal:=inferInstanceAs
    (w.asIdeal.LiesOver (w.asIdeal.under R))
  let : Algebra F p.asIdeal.ResidueField:=
    ((algebraMap A p.asIdeal.ResidueField).comp (Polynomial.C:F→+*A)).toAlgebra
  have : CharZero p.asIdeal.ResidueField:=Algebra.charZero_of_charZero F _
  let : Algebra F u.asIdeal.ResidueField:=
    ((algebraMap R u.asIdeal.ResidueField).comp
      ((algebraMap A R).comp (Polynomial.C:F→+*A))).toAlgebra
  have : CharZero u.asIdeal.ResidueField:=Algebra.charZero_of_charZero F _
  exact perfect_inertia_invariant_set_denominator A K L w p E R
    (aEL:=inferInstanceAs (Algebra E L))
    (aRE:=inferInstanceAs (Algebra R E))
    (aRL:=inferInstanceAs (Algebra R L)) u S N e hstable hvalue

/-- Every actual inertia orbit over the parameter ring satisfies the
same denominator divisibility. -/
theorem generic_inertia_orbit_denominator
    (w:HeightOneSpectrum (integralClosure F[X] L)) (x:L) (N e:ℕ)
    (hvalue:∀y∈MulAction.orbit (w.asIdeal.inertia Gal(L/RatFunc F)) x,
      (w.valuation L y)^N=WithZero.exp (-((e*w.asIdeal.ramificationIdx F[X]:ℕ):ℤ))) :
    N∣e*(MulAction.orbit (w.asIdeal.inertia Gal(L/RatFunc F)) x).ncard := by
  let O:=MulAction.orbit (w.asIdeal.inertia Gal(L/RatFunc F)) x
  have hO:O.Finite:=Finite.finite_mulAction_orbit x
  rw [Set.ncard_eq_toFinset_card O hO]
  apply generic_inertia_invariant_set_denominator F L w hO.toFinset N e
  · intro σ y
    simp only [Set.Finite.mem_toFinset]
    constructor
    · exact MulAction.mem_orbit_of_mem_orbit σ
    · intro hy
      simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit σ⁻¹ hy
  · intro y hy
    exact hvalue y (hO.mem_toFinset.mp hy)

end Laguerre
