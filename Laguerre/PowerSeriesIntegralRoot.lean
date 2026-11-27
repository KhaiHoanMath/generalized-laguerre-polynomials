import Laguerre.HermiteFormalTaylor
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Integral coefficients of a simple formal implicit root

For a polynomial equation over a coefficient subring, a formal root with
zero constant term and linear coefficient one has all coefficients in
that subring. The proof uses truncations and the polynomial Taylor
identity, so it does not assume a coefficient recursion or a Hensel lift.
-/

noncomputable section
namespace Laguerre.FormalImplicit
open Polynomial PowerSeries Finset
open scoped PowerSeries

variable {R : Type*} [CommRing R]

/-- Formal series whose coefficients lie in the specified subring. -/
def coefficientSubring (S : Subring R) : Subring R⟦X⟧ where
  carrier := {f | ∀k,PowerSeries.coeff k f∈S}
  zero_mem' := by intro k; simp
  one_mem' := by
    intro k
    rw [PowerSeries.coeff_one]
    split_ifs <;> first | exact S.one_mem | exact S.zero_mem
  add_mem' := by intro f g hf hg k; simpa using S.add_mem (hf k) (hg k)
  neg_mem' := by intro f hf k; simpa using S.neg_mem (hf k)
  mul_mem' := by
    intro f g hf hg k
    rw [PowerSeries.coeff_mul]
    apply S.sum_mem
    intro p hp
    exact S.mul_mem (hf p.1) (hg p.2)

theorem eval_mem_coefficientSubring (S : Subring R) (P : R⟦X⟧[X])
    (hP : ∀i,P.coeff i∈coefficientSubring S) {y : R⟦X⟧}
    (hy : y∈coefficientSubring S) : P.eval y∈coefficientSubring S := by
  rw [Polynomial.eval_eq_sum_range]
  apply (coefficientSubring S).sum_mem
  intro i hi
  exact (coefficientSubring S).mul_mem (hP i) ((coefficientSubring S).pow_mem hy i)

/-- Coefficient descent for an implicit equation with unit linear part.
It applies to the rescaled equation used in coarse denominator estimates. -/
theorem coeff_mem_of_unit_implicit (S : Subring R) (P : R⟦X⟧[X])
    (hP : ∀i,P.coeff i∈coefficientSubring S)
    (hlinear : PowerSeries.constantCoeff (P.coeff 1)=1)
    {y : R⟦X⟧} (hy₀ : PowerSeries.constantCoeff y=0) (hy : P.eval y=0) :
    ∀k,PowerSeries.coeff k y∈S := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k=0
    · subst k
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,hy₀] using S.zero_mem
    have hkpos : 0<k := Nat.pos_of_ne_zero hk
    let p : R⟦X⟧ := (PowerSeries.trunc k y:R[X])
    have hpcoeff (i : ℕ) : PowerSeries.coeff i p=
        if i<k then PowerSeries.coeff i y else 0 := by
      simp only [p,Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    have hpS : p∈coefficientSubring S := by
      intro i
      rw [hpcoeff]
      split_ifs with hi
      · exact ih i hi
      · exact S.zero_mem
    have hp₀ : PowerSeries.constantCoeff p=0 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,hpcoeff,if_pos hkpos,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,hy₀]
    have hpk : PowerSeries.coeff k p=0 := by simp [hpcoeff]
    have hdiv : (PowerSeries.X:R⟦X⟧)^k∣y-p := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      simp [hpcoeff,hi]
    obtain ⟨q,hq⟩ := hdiv
    have hlin : PowerSeries.constantCoeff (P.derivative.eval p)=1 := by
      rw [←Polynomial.eval_map_apply,hp₀,←Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map,Polynomial.coeff_derivative]
      simpa using hlinear
    obtain ⟨a,ha⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add p (y-p)
    rw [add_sub_cancel,hy] at ha
    have hquad : PowerSeries.coeff k (a*(y-p)^2)=0 := by
      apply PowerSeries.X_pow_dvd_iff.mp (show
        (PowerSeries.X:R⟦X⟧)^(2*k)∣a*(y-p)^2 from ?_) k (by omega)
      refine ⟨a*q^2,?_⟩
      rw [hq,pow_mul]
      ring
    have hmid : PowerSeries.coeff k (P.derivative.eval p*(y-p))=
        PowerSeries.coeff k y := by
      have hmiddle : P.derivative.eval p*(y-p)=
          (PowerSeries.X:R⟦X⟧)^k*(P.derivative.eval p*q) := by rw [hq]; ring
      have hq₀ : PowerSeries.constantCoeff q=PowerSeries.coeff k y := by
        have hh := congrArg (PowerSeries.coeff k) hq
        simpa only [map_sub,hpk,sub_zero,PowerSeries.coeff_X_pow_mul',le_refl,if_pos,
          Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hh.symm
      rw [hmiddle,PowerSeries.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hlin,one_mul,hq₀]
    have he := congrArg (PowerSeries.coeff k) ha
    simp only [map_add,map_zero,hquad,zero_add,hmid] at he
    have hm := eval_mem_coefficientSubring S P hP hpS k
    have heq : PowerSeries.coeff k y = -PowerSeries.coeff k (P.eval p) := by
      exact eq_neg_of_add_eq_zero_left he
    rw [heq]
    exact S.neg_mem hm

end Laguerre.FormalImplicit
