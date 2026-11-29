import Laguerre.SlabDescentJets
import Laguerre.SlabDyadicParameters

/-!
# Support counts and the terminal contradiction in dyadic descent

Pure torus polynomials in `r` variables, each of degree at most `d`,
have at most `(d + 1)^r` monomials. Once repeated halving makes every torus
degree zero, a nonzero polynomial is a nonzero constant and cannot vanish.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

theorem pure_support_card_le {r d : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (hP : P.degreeOf 0=0) (hdeg : ∀ j : Fin r,P.degreeOf j.succ≤d) :
    P.support.card≤(d+1)^r := by
  let f : {u // u∈P.support} → (Fin r → Fin (d+1)) := fun u j=>
    ⟨u.val j.succ,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support j.succ u.property).trans (hdeg j))⟩
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    ext i
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rw [pure_support_zero P hP u u.property,pure_support_zero P hP v v.property]
    · exact congrArg Fin.val (congrFun huv j)
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using h

theorem anchoredSupport_card_le_degree {r d : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (hP : P.degreeOf 0=0) (hdeg : ∀ j : Fin r,P.degreeOf j.succ≤d)
    (a : Fin (r+1) →₀ ℕ) : (anchoredSupport P a).card≤(d+1)^r :=
  (anchoredSupport_card_le P a).trans (pure_support_card_le P hP hdeg)

theorem DescentState.support_card_le {r d : ℕ} {ℓ : Fin r → ℂ}
    {M : Fin r → ℕ} {E H : ℝ} (S : DescentState r ℓ M E H)
    (hM : ∀ j,M j≤d) : S.polynomial.support.card≤(d+1)^r :=
  pure_support_card_le S.polynomial S.pure (fun j=>(S.degrees j).trans (hM j))

theorem pure_torus_constant_of_degrees_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (hdeg : ∀ j : Fin r,P.degreeOf j.succ=0) : P=C (P.coeff 0) := by
  have hs : ∀ u∈P.support,u=0 := by
    intro u hu
    ext i
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · exact pure_support_zero P hP u hu
    · have h := le_degreeOf_of_mem_support j.succ hu
      rw [hdeg j] at h
      exact Nat.eq_zero_of_le_zero h
  exact eq_monomial_of_support_subset_singleton hs

theorem pure_torus_constant_eval_ne_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P≠0) (hpure : P.degreeOf 0=0)
    (hdeg : ∀ j : Fin r,P.degreeOf j.succ=0) (x : Fin (r+1) → ℂ) :
    eval₂ (Int.castRingHom ℂ) x P≠0 := by
  have he := pure_torus_constant_of_degrees_zero P hpure hdeg
  have hc : P.coeff 0≠0 := by intro hz; rw [he,hz,map_zero] at hP; exact hP rfl
  rw [he,eval₂_C]
  change ((P.coeff 0 : ℤ) : ℂ)≠0
  exact_mod_cast hc

/-- The final stage of a complete dyadic descent cannot vanish even at
one point; no subgroup zero estimate is needed after full collapse. -/
theorem DescentState.final_eval_ne_zero {r L : ℕ} {ℓ : Fin r → ℂ}
    {M : Fin r → ℕ} {E H : ℝ}
    (S : DescentState r ℓ (fun j=>M j/2^dyadicStages L) E H)
    (hM : ∀ j,M j≤2*L) (x : Fin (r+1) → ℂ) :
    eval₂ (Int.castRingHom ℂ) x S.polynomial≠0 := by
  apply pure_torus_constant_eval_ne_zero S.polynomial S.nonzero S.pure
  intro j
  have h := S.degrees j
  rw [dyadic_coordinate_collapse L (M j) (hM j)] at h
  exact Nat.eq_zero_of_le_zero h

/-- Repeated floor-halving has exactly the quotient used by the degree
collapse bound. -/
theorem dyadic_next_degree (M s : ℕ) : (M/2^s)/2=M/2^(s+1) := by
  rw [Nat.div_div_eq_div_mul,pow_succ]

/-- A reserve of ten times the rank-weighted initial degree exceeds
the sum of all odd-grid, integer-grid and half-step derivative losses. -/
theorem dyadic_total_mixed_loss_le {L : ℕ} (hL : 1≤L) (r : ℕ) :
    (∑ s ∈ range (dyadicStages L),(r+2)*dyadicLoss L s)≤5*(r+2)*L := by
  rw [←Finset.mul_sum]
  have h := Nat.mul_le_mul_left (r+2) (sum_dyadicLoss_stages_le hL)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- The arithmetic height of a coordinate box decreases at the same
dyadic rate as its degrees; rounding never increases this cost. -/
theorem dyadic_weighted_degree_bound {r s : ℕ} (M : Fin r → ℕ)
    (A : Fin r → ℝ) (hA : ∀ i,0≤A i) {L : ℝ}
    (hM : ∀ i,(M i : ℝ)*A i≤L) :
    (∑ i,((M i/2^s : ℕ) : ℝ)*A i)≤(r : ℝ)*(L/(2 : ℝ)^s) := by
  have htwo : (0 : ℝ)<(2 : ℝ)^s := by positivity
  have hpoint (i : Fin r) : ((M i/2^s : ℕ) : ℝ)*A i≤L/(2 : ℝ)^s := by
    calc
      _ ≤ ((M i : ℝ)/(2 : ℝ)^s)*A i := by
        apply mul_le_mul_of_nonneg_right _ (hA i)
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using
          (Nat.cast_div_le (m:=M i) (n:=2^s) (α:=ℝ))
      _ = ((M i : ℝ)*A i)/(2 : ℝ)^s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hM i) htwo.le
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hpoint i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

end Laguerre.Slab
