import Laguerre.MultiformZeroEstimate
import Laguerre.MultiformKernelRank

/-!
# Proper subgroup output for simultaneous logarithms

The arbitrary-direction zero estimate can return subgroups of several
ranks. Explicit numerical separation inequalities exclude full torus rank
and zero rank defect. Primitive short-basis normalization preserves the
restriction rank and therefore yields strictly smaller ambient rank,
positive defect, and a product bound on the resulting logarithmic heights.

The supplied vanishing and numerical inequalities are stated explicitly;
this module does not yet construct the final simultaneous lower bound.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module Work.BW
open scoped Classical

theorem exists_nonzero_integer_minor {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    ∃ J : Finset (Fin r), ∃ hJ : J.card = ρ, minorJ M J hJ ≠ 0 := by
  obtain ⟨J,hJ,hdet⟩ := exists_det_submatrix_ne_zero (K:=ℚ)
    (fun j i => (M j i : ℚ)) hM
  refine ⟨J,hJ,?_⟩
  have hcast : (minorJ M J hJ : ℚ) =
      (Matrix.submatrix (fun j i => (M j i : ℚ)) id (J.orderEmbOfFin hJ)).det := by
    exact Int.cast_det _
  intro hz
  exact hdet (by rw [←hcast,hz,Int.cast_zero])

theorem one_le_weighted_nonzero_minor {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (A : Fin r → ℝ) (hA : ∀ i, 1 ≤ A i)
    (J : Finset (Fin r)) (hJ : J.card = ρ) (hne : minorJ M J hJ ≠ 0) :
    1 ≤ |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, A i := by
  have hdet : (1 : ℝ) ≤ |(minorJ M J hJ : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  exact one_le_mul_of_one_le_of_one_le hdet (Finset.one_le_prod (fun i _ => hA i))

theorem restriction_rank_of_full_rows {r q : ℕ} (c : Fin q → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ)))
    (M : Fin r → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    (restriction c M).rank = q := by
  have hq : q ≤ r := by
    have h := hc.fintype_card_le_finrank
    simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] using h
  have hh := restriction_rank_defect c hc M hM
  have hle := (restriction c M).rank_le_width
  omega

/-- Numerical separation in the zero estimate forces a proper, nonzero
character subgroup with a positive loss of rank on the derivative directions. -/
theorem proper_rank_of_weighted_minor_bound {r q ρ : ℕ}
    (c : Fin q → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ)))
    (M : Fin ρ → Fin r → ℤ) (hM : PrimSys M) (hρ : ρ ≤ r)
    (ε : Bool) (A : Fin r → ℝ) (hA : ∀ i, 1 ≤ A i)
    (D0 H : ℝ) (S T : ℕ)
    (hbound : ∀ (J : Finset (Fin r)) (hJ : J.card = ρ),
      (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1)*
        (|(minorJ M J hJ : ℝ)| * ∏ i ∈ J, A i) ≤
      ((r+1).factorial : ℝ)*(if ε then 1 else D0)*H^ρ)
    (hsepTrue : ∀ k, k ≤ r →
      ((r+1).factorial : ℝ)*H^k <
        (((T+k).choose k : ℕ) : ℝ)*(S+1))
    (hsepFalse : ∀ k, k ≤ r →
      ((r+1).factorial : ℝ)*D0*H^k <
        (((T+(k+1)).choose (k+1) : ℕ) : ℝ)*(S+1))
    (hfullTrue : ((r+1).factorial : ℝ)*H^r <
      (((T+q).choose q : ℕ) : ℝ)*(S+1)*(∏ i,A i))
    (hfullFalse : ((r+1).factorial : ℝ)*D0*H^r <
      (((T+(q+1)).choose (q+1) : ℕ) : ℝ)*(S+1)*(∏ i,A i)) :
    1 ≤ ρ ∧ ρ < r ∧ 1 ≤ ρ-(restriction c M).rank ∧
      ρ-(restriction c M).rank ≤ r-q := by
  have hrank := restriction_rank_defect c hc M hM.1
  obtain ⟨J,hJ,hne⟩ := exists_nonzero_integer_minor M hM.1
  have hone := one_le_weighted_nonzero_minor M A hA J hJ hne
  have hstrict : (restriction c M).rank < ρ := by
    by_contra! hh
    have he : (restriction c M).rank = ρ := le_antisymm hrank.1 hh
    have hb := hbound J hJ
    have hweak : (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1) ≤
        (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1)*
          (|(minorJ M J hJ : ℝ)| * ∏ i ∈ J,A i) :=
      le_mul_of_one_le_right (by positivity) hone
    have hcontra := hweak.trans hb
    cases ε with
    | false =>
        rw [(ellW_directions c M).2,he] at hcontra
        simp only [Bool.false_eq_true,↓reduceIte] at hcontra
        exact (not_le_of_gt (hsepFalse ρ hρ)) hcontra
    | true =>
        rw [(ellW_directions c M).1,he] at hcontra
        simp only [↓reduceIte,mul_one] at hcontra
        exact (not_le_of_gt (hsepTrue ρ hρ)) hcontra
  have hproper : ρ < r := by
    by_contra! hh
    have he : ρ = r := le_antisymm hρ hh
    have hJall : J = Finset.univ := Finset.eq_univ_of_card J (by simpa only [Fintype.card_fin,he] using hJ)
    have hrankfull : (restriction c M).rank = q := by
      cases he
      exact restriction_rank_of_full_rows c hc M hM.1
    have hdet : (1 : ℝ) ≤ |(minorJ M J hJ : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hprod : 0 ≤ ∏ i ∈ J,A i := Finset.prod_nonneg (fun i _ => (by linarith [hA i]))
    have hweak : (∏ i,A i) ≤ |(minorJ M J hJ : ℝ)| * ∏ i ∈ J,A i := by
      simpa only [hJall,Finset.mem_univ,Finset.prod_const_one] using
        (le_mul_of_one_le_left hprod hdet)
    have hmul := mul_le_mul_of_nonneg_left hweak
      (show 0 ≤ (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1) by positivity)
    have hcontra : (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1)*
        (∏ i,A i) ≤ ((r+1).factorial : ℝ)*(if ε then 1 else D0)*H^r :=
      (hmul.trans (hbound J hJ)).trans_eq (by rw [he])
    cases ε with
    | false =>
        rw [(ellW_directions c M).2,hrankfull] at hcontra
        simp only [Bool.false_eq_true,↓reduceIte] at hcontra
        exact (not_le_of_gt hfullFalse) hcontra
    | true =>
        rw [(ellW_directions c M).1,hrankfull] at hcontra
        simp only [↓reduceIte,mul_one] at hcontra
        exact (not_le_of_gt hfullTrue) hcontra
  exact ⟨by omega,hproper,by omega,hrank.2⟩

/-- A sufficiently vanishing auxiliary polynomial produces a primitive
character basis of smaller ambient rank. The positive rank defect is
bounded by the codimension of the torus directions. -/
theorem zero_estimate_short_basis_proper_rank {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℂ) (hP : P ≠ 0)
    (D : Fin (r+1) → ℕ) (hD : ∀ i, 1 ≤ D i)
    (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hA : ∀ i, 1 ≤ A i) (H : ℝ)
    (hDA : ∀ i, (D i.succ : ℝ)*A i ≤ H)
    (c : Fin q → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ)))
    (ℓ : Fin r → ℝ) (hℓ : LinearIndependent ℚ ℓ) (S T : ℕ)
    (hvan : ∀ s, s ≤ (r+1)*S → ∀ t : Fin (q+1) → ℕ,
      ∑ k, t k ≤ (r+1)*T →
      MvPolynomial.eval (ptTheta (fun i => Complex.exp (ℓ i : ℂ)) s)
        (applyW (directions c) t P) = 0)
    (hsepTrue : ∀ k, k ≤ r →
      ((r+1).factorial : ℝ)*H^k <
        (((T+k).choose k : ℕ) : ℝ)*(S+1))
    (hsepFalse : ∀ k, k ≤ r →
      ((r+1).factorial : ℝ)*(D 0 : ℝ)*H^k <
        (((T+(k+1)).choose (k+1) : ℕ) : ℝ)*(S+1))
    (hfullTrue : ((r+1).factorial : ℝ)*H^r <
      (((T+q).choose q : ℕ) : ℝ)*(S+1)*(∏ i,A i))
    (hfullFalse : ((r+1).factorial : ℝ)*(D 0 : ℝ)*H^r <
      (((T+(q+1)).choose (q+1) : ℕ) : ℝ)*(S+1)*(∏ i,A i)) :
    ∃ (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin r → ℤ),
      1 ≤ ρ ∧ ρ < r ∧ PrimSys M ∧
      1 ≤ ρ-(restriction c M).rank ∧ ρ-(restriction c M).rank ≤ r-q ∧
      (((T+ellW (directions c) ε M).choose (ellW (directions c) ε M) : ℕ) : ℝ)*(S+1)*
        (∏ j, ∑ i,A i*|(M j i : ℝ)|) ≤
      shortBasisFactor r ρ*((r+1).factorial : ℝ)*(if ε then 1 else (D 0 : ℝ))*H^ρ := by
  obtain ⟨ε,ρ,M,hρ,hM,-,hbound⟩ := zero_estimate_weighted_minors
    P hP D hD hdeg A (fun i => by linarith [hA i]) H hDA
    (directions c) ℓ hℓ S T hvan
  obtain ⟨hpos,hproper,hloss,hlossle⟩ := proper_rank_of_weighted_minor_bound
    c hc M hM hρ ε A hA (D 0) H S T hbound hsepTrue hsepFalse hfullTrue hfullFalse
  obtain ⟨M',hM',hspan,hprod⟩ := exists_short_primitive_basis_of_weighted_minors
    hpos hρ M hM A (fun i => by linarith [hA i]) (by positivity) hbound
  have hrank := restriction_rank_eq_of_int_span_eq c M' M hspan
  have hell := ellW_directions_eq_of_int_span_eq c M' M hspan ε
  refine ⟨ε,ρ,M',hpos,hproper,hM',?_,?_,?_⟩
  · simpa only [hrank] using hloss
  · simpa only [hrank] using hlossle
  · simpa only [hell,mul_assoc] using hprod

end Laguerre.Multiform
