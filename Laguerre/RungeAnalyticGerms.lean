import Laguerre.RungeAnalyticEvaluation
import Mathlib.Order.Filter.Germ.Basic

/-!
# Realizing convergent Laurent fields by actual function germs

The uniqueness of a convergent Laurent realization makes passage to
punctured analytic germs a ring homomorphism. Polynomial identities over
these germs hold on a common punctured neighborhood, coefficient by
coefficient, and hence hold for every value of the polynomial variable
there. This uniformity is needed for branch coverage.
-/

noncomputable section
namespace Laguerre.RungeAnalytic

open Filter Polynomial
open scoped Topology LaurentSeries

abbrev PuncturedGerm := Germ (𝓝[≠] (0 : ℂ)) ℂ

def representative (x : convergentLaurent) : ℂ → ℂ :=
  (exists_represents x.property).choose

theorem representative_spec (x : convergentLaurent) :
    Represents x.val (representative x) := (exists_represents x.property).choose_spec

/-- The actual analytic germ of a convergent Laurent series. -/
def realizationHom : convergentLaurent →+* PuncturedGerm where
  toFun x := (representative x : PuncturedGerm)
  map_zero' := by
    change (representative 0 : PuncturedGerm) = ((0 : ℂ → ℂ) : PuncturedGerm)
    exact Germ.coe_eq.mpr (representative_spec 0).zero
  map_one' := by
    change (representative 1 : PuncturedGerm) = ((1 : ℂ → ℂ) : PuncturedGerm)
    exact Germ.coe_eq.mpr ((representative_spec 1).eventuallyEq
      (by simpa using represents_analytic (1 : analyticAtZero)))
  map_add' x y := by
    change (representative (x + y) : PuncturedGerm) =
      ((representative x + representative y : ℂ → ℂ) : PuncturedGerm)
    exact Germ.coe_eq.mpr ((representative_spec (x + y)).eventuallyEq
      ((representative_spec x).add (representative_spec y)))
  map_mul' x y := by
    change (representative (x * y) : PuncturedGerm) =
      ((representative x * representative y : ℂ → ℂ) : PuncturedGerm)
    exact Germ.coe_eq.mpr ((representative_spec (x * y)).eventuallyEq
      ((representative_spec x).mul (representative_spec y)))

theorem realizationHom_eq {x : ℂ⸨X⸩} (hx : x ∈ convergentLaurent)
    {f : ℂ → ℂ} (hf : Represents x f) :
    realizationHom ⟨x, hx⟩ = (f : PuncturedGerm) :=
  Germ.coe_eq.mpr ((representative_spec ⟨x, hx⟩).eventuallyEq hf)

/-- Polynomial identities in function germs hold for all polynomial
arguments on one common punctured neighborhood. -/
theorem polynomial_eq_eventually {p q : (ℂ → ℂ)[X]}
    (he : p.map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) =
      q.map (Germ.coeRingHom (𝓝[≠] (0 : ℂ)))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), p.map (Pi.evalRingHom _ z) = q.map (Pi.evalRingHom _ z) := by
  let N := max p.natDegree q.natDegree
  have hc (i : Fin (N + 1)) : p.coeff i.val =ᶠ[𝓝[≠] (0 : ℂ)] q.coeff i.val := by
    apply Germ.coe_eq.mp
    have h := congrArg (fun r : PuncturedGerm[X] => r.coeff i.val) he
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom] using h
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i : Fin (N + 1),
      p.coeff i.val z = q.coeff i.val z := Filter.eventually_all.mpr hc
  filter_upwards [hall] with z hz
  apply Polynomial.ext
  intro k
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply]
  by_cases hk : k ≤ N
  · exact hz ⟨k, by omega⟩
  · have hp : p.natDegree < k := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_not_ge hk)
    have hq : q.natDegree < k := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge hk)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp, Polynomial.coeff_eq_zero_of_natDegree_lt hq]

end Laguerre.RungeAnalytic
