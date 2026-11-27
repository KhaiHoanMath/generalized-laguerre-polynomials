import Laguerre.ImplicitRootDenominators

/-!
# Coarse denominators for a genuine bivariate polynomial equation

The finite array in the formal rescaling lemma is obtained here directly
from a polynomial. Support bounds and all coefficient integrality are
derived, rather than included as additional hypotheses.
-/

noncomputable section
namespace Laguerre.FormalImplicit
open Polynomial PowerSeries Finset
open scoped PowerSeries

variable {A K : Type*} [CommRing A] [CommRing K]

def bivariatePolynomialEval (P : A[X][X]) (φ : A→+*K) (y v : K⟦X⟧) : K⟦X⟧ :=
  P.eval₂ (Polynomial.eval₂RingHom (PowerSeries.C.comp φ) v) y

theorem bivariatePolynomialEval_eq_sum (P : A[X][X]) (φ : A→+*K)
    {N M : ℕ} (hN : P.natDegree<N) (hM : ∀i<N,(P.coeff i).natDegree<M)
    (y v : K⟦X⟧) :
    bivariatePolynomialEval P φ y v=
      bivariateValue (fun i j => φ ((P.coeff i).coeff j)) N M y v := by
  rw [bivariatePolynomialEval,Polynomial.eval₂_eq_sum_range' _ hN]
  unfold bivariateValue
  apply sum_congr rfl
  intro i hi
  change (P.coeff i).eval₂ (PowerSeries.C.comp φ) v*y^i=_
  rw [Polynomial.eval₂_eq_sum_range' _ (hM i (mem_range.mp hi)),Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  simp only [RingHom.comp_apply]
  ring

/-- A polynomial equation over a subring supplies the explicit denominator
bound whenever its linear coefficient has the stated integral inverse
certificate. This works in commutative rings, including a product of all
complex root coordinates, so one common integral polynomial can serve
all conjugate branches. -/
theorem polynomial_root_coefficient_denominator {K : Type*} [CommRing K]
    (S : Subring K) (P : S[X][X]) {δ η e : K}
    (hδ : δ∈S) (hδη : δ*η=1) (he : e∈S)
    (hzero : (↑((P.coeff 0).coeff 0):K)=0)
    (hlinear : e*(↑((P.coeff 1).coeff 0):K)=δ)
    {y : K⟦X⟧} (hy₀ : PowerSeries.constantCoeff y=0)
    (hy : bivariatePolynomialEval P S.subtype y PowerSeries.X=0)
    {k : ℕ} (hk : 0<k) : δ^(2*k-1)*PowerSeries.coeff k y∈S := by
  classical
  let N := P.natDegree+2
  let M := (range N).sup (fun i => (P.coeff i).natDegree)+1
  have hN : P.natDegree<N := by dsimp [N]; omega
  have hN1 : 1<N := by dsimp [N]; omega
  have hM0 : 0<M := by dsimp [M]; omega
  have hM : ∀i<N,(P.coeff i).natDegree<M := by
    intro i hi
    have hh := Finset.le_sup (f := fun i => (P.coeff i).natDegree) (mem_range.mpr hi)
    dsimp [M]
    omega
  rw [bivariatePolynomialEval_eq_sum P S.subtype hN hM] at hy
  exact root_coefficient_denominator S hδ hδη he hN1 hM0
    (fun i hi j hj => ((P.coeff i).coeff j).property) hzero hlinear hy₀ hy hk

end Laguerre.FormalImplicit
