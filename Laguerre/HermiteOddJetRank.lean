import Laguerre.ActualHermiteJetCoordinates
import Laguerre.HermiteFormalReflection
import Laguerre.HermiteJetSurjectivity
import Laguerre.FullJetNonvanishing

/-!
# Rank of the actual full odd Hermite jet matrix

The actual integral representatives are normalized into the full
coefficient map. Its finite trace-dual reconstruction produces a
low-weight polynomial numerator from any left annihilator. The final
obstruction is the symmetric ordered-pair product at infinity.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial Complex Matrix Finset
open Interpolation
open scoped Classical PowerSeries

/-- Odd full Taylor rows are exactly the usual odd-order row indices. -/
def oddRowEquiv (b N : ℕ) :
    {r : FullRow b (2*N) // Odd r.1.val}≃(Fin (N+1)×Fin b) where
  toFun r := (⟨r.val.1.val/2,by have := r.val.1.isLt; omega⟩,r.val.2)
  invFun r := ⟨(⟨2*r.1.val+1,by have := r.1.isLt; omega⟩,r.2),⟨r.1.val,rfl⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have hh := r.property
      rcases hh with ⟨k,hk⟩
      dsimp
      omega
    · rfl
  right_inv r := by
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · rfl

theorem oddRowEquiv_oddIndex (n b : ℕ)
    (r : {r : FullRow b (2*n^2) // Odd r.1.val}) :
    (fullOddJetIndex n (oddRowEquiv b (n^2) r).1,
      (oddRowEquiv b (n^2) r).2)=r.val := by
  exact congrArg Subtype.val ((oddRowEquiv b (n^2)).left_inv r)

private theorem formalSeries_cast {n : ℕ} {z w : ℂ}
    (f : HermiteDiskBranch n z) (h : z=w) :
    (h ▸ f).formalSeries=f.formalSeries := by
  cases h
  rfl

/-- The opposite-root permutation has no fixed point in even Hermite
degree, because the origin is not a root of that special fiber. -/
theorem hermite_rootNegationEquiv_ne {b : ℕ}
    (z : Fin (2*b)→ℂ) (hz : Function.Injective z)
    (hroot : ∀i,Hermite.hermiteValue (z i) (2*b)=0)
    (hpair : ∀i,∃r,z r= -z i) (i : Fin (2*b)) :
    rootNegationEquiv z hz hpair i≠i := by
  intro hi
  have he := rootNegationEquiv_apply z hz hpair i
  rw [hi] at he
  have hz₀ := CharZero.eq_neg_self_iff.mp he
  have hh := hroot i
  rw [hz₀] at hh
  exact Hermite.hermiteValue_zero_even_ne b hh

/-- This assembly lemma isolates the already constructed symmetric
pair-product contradiction from the finite coordinate bookkeeping. -/
theorem actualOddJet_surjective_of_pair_obstruction
    {b : ℕ} (hb : 2≤b)
    (z : Fin (2*b)→ℂ) (hz : Function.Injective z)
    (hroot : ∀i,Hermite.hermiteValue (z i) (2*b)=0)
    (hpair : ∀i,∃r,z r= -z i)
    (f : ∀i,HermiteDiskBranch (2*b) (z i))
    (P : Fin (2*b)→Fin (2*(2*b)^2+2)→ℤ[X])
    (hdeg : ∀j k,(P j k).natDegree<2*b)
    (hP : ∀j k i,aeval (z i) (P j k)=
      (hermiteJetDenominator (2*b):ℂ)*(f i).powerCoefficient j.val k.val)
    (hobs : ∀y : {r : FullRow b (2*(2*b)^2) // ¬GoodRow r}→ℂ,y≠0→
      ¬∀i,PowerSeries.X^(2*(2*b)^2+3)∣
        clearedDualNumerator y (fun i=>(f i).formalSeries) i*
          (hermiteFormalPolynomial (2*b)).derivative.eval
            (f (rootNegationEquiv z hz hpair i)).formalSeries+
        clearedDualNumerator y (fun i=>(f i).formalSeries)
          (rootNegationEquiv z hz hpair i)*
          (hermiteFormalPolynomial (2*b)).derivative.eval (f i).formalSeries) :
    Function.Surjective (fullOddJetRationalMatrix (2*b) b P).mulVec := by
  let D := 2*(2*b)^2
  let q : ℂ := hermiteJetDenominator (2*b)
  let Q := normalizedJetRepresentative P q
  let t : Fin (2*b)→ℂ⟦X⟧ := fun i=>(f i).formalSeries
  let δ : Fin (2*b)→ℂ⟦X⟧ := fun i=>(hermiteFormalPolynomial (2*b)).derivative.eval (t i)
  let u : Fin (2*b)→ℂ⟦X⟧ := fun i=>(δ i)⁻¹
  let e := rootNegationEquiv z hz hpair
  have hn : 0<2*b := by omega
  have hq : q≠0 := by
    dsimp [q]
    exact_mod_cast (hermiteJetDenominator_pos (2*b)).ne'
  have he (i) : z (e i)= -z i := rootNegationEquiv_apply z hz hpair i
  have hroot' (i) : aeval (z i) (Hermite.hermite (2*b))=0 := hroot i
  have hreft (i) : t (e i)= -PowerSeries.rescale (-1) (t i) := by
    let g : HermiteDiskBranch (2*b) (-z i) := he i ▸ f (e i)
    have hh := (f i).opposite_formalSeries hn g
    rwa [formalSeries_cast (f (e i)) (he i)] at hh
  have hrefu (i) : u (e i)= -PowerSeries.rescale (-1) (u i) := by
    let g : HermiteDiskBranch (2*b) (-z i) := he i ▸ f (e i)
    have hh := (f i).opposite_formalPolynomial_derivative_inverse hn (even_two_mul _) g
      (hroot' i)
    rwa [formalSeries_cast (f (e i)) (he i)] at hh
  have hrestricted : Function.Surjective
      ((fullPolynomialJetMatrix Q).submatrix
        (fun r : {r : FullRow b D // Odd r.1.val}=>r.val) id).mulVec := by
    apply rowRestriction_surjective_of_annihilator
    intro ell hker heven
    by_contra hell
    obtain ⟨y,hy,hyell,hydiv⟩ := exists_dual_numerator_of_annihilator
      (by omega : 0<b) (even_two_mul _) Q z hz t u
      (fun i=>(f i).constantCoeff_formalSeries)
      (hermiteFormalPolynomial (2*b))
      (hermiteFormalPolynomial_monic_degree (2*b)).monic
      (hermiteFormalPolynomial_monic_degree (2*b)).natDegree_eq
      (fun i=>(f i).eval_formalPolynomial)
      (fun i=>(f i).eval_formalPolynomial_derivative_mul_inv (hroot' i))
      (hermiteFormalPolynomial_degree_support (2*b))
      (normalizedJetRepresentative_degree P q hdeg)
      (normalizedJetRepresentative_formal_eval P q hq z f hP)
      (normalizedJetRepresentative_parity hn P q hq z hz hpair f hdeg hP)
      e he hreft hrefu ell hell hker
      (fun r hr=>heven r (Nat.not_odd_iff_even.mpr hr))
    exact hobs y hy hydiv
  apply mulVec_surjective_of_map (Rat.castHom ℂ)
  apply mulVec_surjective_of_equiv_submatrix _ (oddRowEquiv b ((2*b)^2))
    (goodWeightedColumn (even_two_mul _))
  have heq :
      ((fullOddJetRationalMatrix (2*b) b P).map (Rat.castHom ℂ)).submatrix
        (oddRowEquiv b ((2*b)^2)) (goodWeightedColumn (even_two_mul _))=
      (fullPolynomialJetMatrix Q).submatrix
        (fun r : {r : FullRow b D // Odd r.1.val}=>r.val) id := by
    ext r c
    change ((Rat.castHom ℂ)
      (fullOddJetRationalMatrix (2*b) b P (oddRowEquiv b ((2*b)^2) r)
        (goodWeightedColumn (even_two_mul _) c)))=fullPolynomialJetMatrix Q r.val c
    have hh := fullPolynomialJetMatrix_odd_entry P (oddRowEquiv b ((2*b)^2) r) c
    rw [oddRowEquiv_oddIndex] at hh
    simpa only [Rat.coe_castHom,Complex.ofReal_ratCast] using hh.symm
  rw [heq]
  exact hrestricted

end Laguerre.JetDuality

namespace Laguerre
open Polynomial
open scoped PowerSeries

/-- The concrete rational odd Hermite jet matrix has full row rank in
every even degree `n≥4`. The proof reconstructs any putative left
annihilator as a low-weight numerator, then contradicts the nonzero
generic symmetric pair product by exact formal cancellation at infinity.
No interpolation, residue, monodromy, or rank hypothesis remains. -/
theorem hermiteOddJetSurjectivity : HermiteOddJetSurjectivity := by
  intro n b hb hn z hz hroot hpair f P hdeg hP
  subst n
  apply JetDuality.actualOddJet_surjective_of_pair_obstruction hb z hz hroot hpair f P hdeg hP
  intro y hy
  apply JetDuality.dualNumerator_no_paired_high_cancellation hb
    (fun i=>(f i).formalSeries)
    (by simpa only [HermiteDiskBranch.constantCoeff_formalSeries] using hz)
    (fun i=>(f i).eval_formalPolynomial)
    (JetDuality.rootNegationEquiv z hz hpair)
    (JetDuality.hermite_rootNegationEquiv_ne z hz hroot hpair) y hy

/-- The integral polynomials with the sixth-power height budget and all
required actual Hermite odd jets exist unconditionally. -/
theorem coarseIntegralHermiteJetInterpolation : CoarseIntegralHermiteJetInterpolation :=
  coarseIntegralHermiteJetInterpolation_of_surjectivity hermiteOddJetSurjectivity

end Laguerre
