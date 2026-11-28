import Laguerre.FullJetNumerator
import Laguerre.FiniteMatrixAnnihilator

/-!
# Finite reconstruction of the low-weight numerator

A nonzero left annihilator of the odd jet rows extends by zero to the
full coefficient array. The triangular primal block and the explicit
trace-dual block reconstruct it as a nonzero low-weight numerator.
Reflection then gives high cancellation in every opposite-root pair.
All duality used here is finite matrix algebra.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial Matrix Finset
open scoped Classical PowerSeries

variable {K : Type*} [Field K] [CharZero K] {b D : ℕ}

/-- The exact numerator reconstructed from a full-array annihilator
supported on odd Taylor orders. -/
theorem exists_dual_numerator_of_annihilator
    (hb : 0<b) (hD : Even D)
    (Q : Fin (2*b)→Fin (D+2)→K[X])
    (z : Fin (2*b)→K) (hz : Function.Injective z)
    (t u : Fin (2*b)→K⟦X⟧) (ht : ∀i,PowerSeries.constantCoeff (t i)=z i)
    (P : (K⟦X⟧)[X]) (hP : P.Monic) (hPdeg : P.natDegree=2*b)
    (hroot : ∀i,P.eval (t i)=0)
    (hu : ∀i,P.derivative.eval (t i)*u i=1)
    (hsupport : ∀j k,2*b<j+k→PowerSeries.coeff k (P.coeff j)=0)
    (hQdeg : ∀i k,(Q i k).natDegree<2*b)
    (hQeval : ∀j k i,(Q j k).eval (z i)=PowerSeries.coeff k.val (t i^j.val))
    (hQparity : ∀i k a,a%2≠(i.val+k.val)%2→(Q i k).coeff a=0)
    (e : Fin (2*b)≃Fin (2*b)) (he : ∀i,z (e i)= -z i)
    (hreft : ∀i,t (e i)= -PowerSeries.rescale (-1) (t i))
    (hrefu : ∀i,u (e i)= -PowerSeries.rescale (-1) (u i))
    (ell : FullRow b D→K) (hell : ell≠0)
    (hker : (fullPolynomialJetMatrix Q).transpose.mulVec ell=0)
    (heven : ∀r,Even r.1.val→ell r=0) :
    ∃ y : {r : FullRow b D // ¬GoodRow r}→K,
      y≠0 ∧ (fullJetDualMatrix z t u).mulVec y=ell ∧
        ∀i,PowerSeries.X^(D+3)∣
          clearedDualNumerator y t i*P.derivative.eval (t (e i))+
            clearedDualNumerator y t (e i)*P.derivative.eval (t i) := by
  have hn : 0<2*b := by omega
  have hti : Function.Injective t := by
    intro i j hij
    apply hz
    simpa only [ht] using congrArg PowerSeries.constantCoeff hij
  have heuler (m : ℕ) (hm : m<2*b) :
      (∑i,z i^m*PowerSeries.constantCoeff (u i))=if m=2*b-1 then 1 else 0 := by
    have hh := congrArg PowerSeries.constantCoeff
      (root_moment_low hn P hP hPdeg t u hti hroot hu hm)
    simpa only [map_sum,map_mul,map_pow,ht,apply_ite,map_one,map_zero] using hh
  obtain ⟨y,hy,hyeq⟩ := exists_nonzero_dual_coordinates (@GoodRow b D)
    (fullPolynomialJetMatrix Q) (fullJetDualMatrix z t u)
    (fullPolynomialJetMatrix_good_injective Q
      (coefficient_representative_at_zero hb Q z hz t ht hQdeg hQeval))
    (fullJetDualMatrix_bad_surjective z t u ht heuler)
    (fullJetDualMatrix_orthogonal hD z t u _
      (fullPolynomialJetMatrix_coordinates Q z t hQdeg hQeval hQparity)
      (root_moment_coefficient_eq_zero hn P hP hPdeg t u hti hroot hu hsupport))
    ell hker hell
  refine ⟨y,hy,hyeq,?_⟩
  apply clearedDualNumerator_paired_divisibility hD z hz e he t u
    (fun i=>P.derivative.eval (t i)) hreft hrefu hu y
  intro r hr
  rw [hyeq]
  exact heven r hr

end Laguerre.JetDuality
