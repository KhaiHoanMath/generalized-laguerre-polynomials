import Laguerre.FullJetTracePairing
import Mathlib.LinearAlgebra.Vandermonde

/-!
# From the even-row annihilator equations to high paired cancellation

Reflection makes each odd coefficient of the reconstructed dual family
symmetric on opposite Hermite roots. The even full-jet rows kill its
even moments, and reflection kills its odd moments. A Vandermonde
matrix then kills every individual odd coefficient. This supplies the
high-order zero used by the symmetric pair-product argument.
-/

noncomputable section
namespace Laguerre.JetDuality
open Finset Matrix
open scoped Classical PowerSeries

variable {K : Type*} [Field K] {b D : ℕ}

/-- Complete node families closed under negation carry a canonical
permutation exchanging opposite roots. -/
def rootNegationEquiv (z : Fin (2*b)→K) (hz : Function.Injective z)
    (hpair : ∀i,∃j,z j= -z i) : Fin (2*b)≃Fin (2*b) := by
  classical
  let p : Fin (2*b)→Fin (2*b) := fun i=>Classical.choose (hpair i)
  have hp (i) : z (p i)= -z i := Classical.choose_spec (hpair i)
  exact
    { toFun := p
      invFun := p
      left_inv := fun i=>hz (by rw [hp,hp,neg_neg])
      right_inv := fun i=>hz (by rw [hp,hp,neg_neg]) }

theorem rootNegationEquiv_apply (z : Fin (2*b)→K) (hz : Function.Injective z)
    (hpair : ∀i,∃j,z j= -z i) (i : Fin (2*b)) :
    z (rootNegationEquiv z hz hpair i)= -z i := by
  exact Classical.choose_spec (hpair i)

/-- Reflection and the full even rows force every relevant odd Taylor
coefficient of the dual family to vanish separately at every root. -/
theorem odd_coefficient_zero_of_even_pairings [CharZero K] (hD : Even D)
    (z : Fin (2*b)→K) (hz : Function.Injective z)
    (e : Fin (2*b)≃Fin (2*b)) (he : ∀i,z (e i)= -z i)
    (G : Fin (2*b)→K⟦X⟧)
    (hG : ∀i,G (e i)= -PowerSeries.rescale (-1) (G i))
    (hrow : ∀r : FullRow b D,Even r.1.val→fullJetPairing z G r=0)
    (k : ℕ) (hk : k≤D+1) (hodd : Odd k) :
    ∀i,PowerSeries.coeff k (G i)=0 := by
  have hsymm (i) : PowerSeries.coeff k (G (e i))=PowerSeries.coeff k (G i) := by
    rw [hG,map_neg,PowerSeries.coeff_rescale,hodd.neg_one_pow]
    ring
  have hmoment (j : Fin (2*b)) :
      (∑i,PowerSeries.coeff k (G i)*z i^j.val)=0 := by
    by_cases hj : Even j.val
    · let ell : Fin (D+2) := ⟨D+1-k,by omega⟩
      let a : Fin b := ⟨j.val/2,by have := j.isLt; omega⟩
      have hell : Even ell.val := by
        rw [Nat.even_iff]
        rcases hD with ⟨d,hd⟩
        rcases hodd with ⟨c,hc⟩
        dsimp [ell]
        omega
      have hp : rowPower (ell,a)=j.val := by
        dsimp [rowPower,a]
        have hl := Nat.even_iff.mp hell
        have hj' := Nat.even_iff.mp hj
        omega
      have horder : D+1-ell.val=k := by dsimp [ell]; omega
      have hh := hrow (ell,a) hell
      simpa only [fullJetPairing,hp,horder,mul_comm] using hh
    · have hjo : Odd j.val := Nat.not_even_iff_odd.mp hj
      let S : K := ∑i,PowerSeries.coeff k (G i)*z i^j.val
      have hneg : S= -S := by
        calc
          S = ∑i,PowerSeries.coeff k (G (e i))*z (e i)^j.val :=
            (e.sum_comp (fun i=>PowerSeries.coeff k (G i)*z i^j.val)).symm
          _ = -S := by
            simp only [hsymm,he,neg_pow,hjo.neg_one_pow,neg_one_mul,mul_neg,
              Finset.sum_neg_distrib,S]
      have htwo : (2:K)*S=0 := by calc
        _ = S+S := by ring
        _ = S+(-S) := congrArg (fun x=>S+x) hneg
        _ = 0 := add_neg_cancel S
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hh := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz hmoment
  intro i
  exact congrFun hh i

/-- Once the low odd coefficients vanish, the opposite-root sum starts
at order `D+3`. The two extra orders come from the parity symmetry. -/
theorem X_pow_dvd_paired_sum (hD : Even D)
    (G H : K⟦X⟧) (hH : H= -PowerSeries.rescale (-1) G)
    (hodd : ∀k,k≤D+1→Odd k→PowerSeries.coeff k G=0) :
    PowerSeries.X^(D+3)∣G+H := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [hH,map_add,map_neg,PowerSeries.coeff_rescale]
  by_cases he : Even k
  · rw [he.neg_one_pow]
    ring
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    have hle : k≤D+1 := by
      rcases hD with ⟨d,hd⟩
      rcases ho with ⟨c,hc⟩
      omega
    rw [hodd k hle ho]
    simp

/-- Multiplying back by the derivative units gives high divisibility
of the polynomial pair numerator, with all denominators cleared. -/
theorem X_pow_dvd_paired_numerator
    (G H W V δ ε : K⟦X⟧) (hW : W=G*δ) (hV : V=H*ε)
    (h : PowerSeries.X^(D+3)∣G+H) :
    PowerSeries.X^(D+3)∣W*ε+V*δ := by
  rw [hW,hV,show G*δ*ε+H*ε*δ=(G+H)*(δ*ε) by ring]
  exact dvd_mul_of_dvd_left h _

end Laguerre.JetDuality
