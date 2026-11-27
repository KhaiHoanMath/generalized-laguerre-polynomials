import Laguerre.HermiteJetDenominator
import Mathlib.LinearAlgebra.Lagrange

/-!
# Parity of actual Hermite Taylor coefficient representatives

Reflection in the root and scaling coordinates gives the precise parity
of each Taylor coefficient. For a complete set of Hermite nodes, the
unique representative of degree below `n` consequently has that same
polynomial parity. This identifies odd Laurent jets with the odd part of
the Hermite quotient algebra.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set

namespace HermiteDiskBranch
variable {n : ℕ} {z : ℂ} (f : HermiteDiskBranch n z)

theorem reflected_powerCoefficient (j k : ℕ) :
    f.reflected.powerCoefficient j k=(-1:ℂ)^(j+k)*f.powerCoefficient j k := by
  unfold powerCoefficient
  have he : (fun v => (f.reflected.value v)^j)=
      (fun v => (-1:ℂ)^j*(f.value (-v))^j) := by
    funext v
    change (-f.value (-v))^j=_
    rw [show -f.value (-v)=(-1:ℂ)*f.value (-v) by ring,mul_pow]
  rw [he,iteratedDeriv_const_mul_field]
  have hc := iteratedDeriv_comp_neg k (fun v => (f.value v)^j) (0:ℂ)
  simp only [neg_zero,smul_eq_mul] at hc
  rw [hc,pow_add]
  ring

theorem opposite_powerCoefficient (hn : 0<n) (g : HermiteDiskBranch n (-z)) (j k : ℕ) :
    g.powerCoefficient j k=(-1:ℂ)^(j+k)*f.powerCoefficient j k := by
  rw [g.powerCoefficient_eq hn f.reflected,f.reflected_powerCoefficient]

theorem cast_powerCoefficient {w : ℂ} (h : z=w) (j k : ℕ) :
    (h ▸ f).powerCoefficient j k=f.powerCoefficient j k := by
  cases h
  rfl

end HermiteDiskBranch

/-- Reflection matching for a complete finite family transfers analytic
coefficient parity to every common polynomial representative. -/
theorem hermite_coefficient_representative_parity {n : ℕ} (hn : 0<n)
    (z : Fin n→ℂ) (hi : Function.Injective z)
    (hpair : ∀i,∃r,z r= -z i)
    (f : ∀i,HermiteDiskBranch n (z i)) (P : ℂ[X]) (hdeg : P.natDegree<n)
    (j k : ℕ) (c : ℂ)
    (hP : ∀i,P.eval (z i)=c*(f i).powerCoefficient j k) :
    P.comp (-Polynomial.X)=Polynomial.C ((-1:ℂ)^(j+k))*P := by
  have hleft : (P.comp (-Polynomial.X)).natDegree<n := by
    apply (Polynomial.natDegree_comp_le).trans_lt
    simpa using hdeg
  have hright : (Polynomial.C ((-1:ℂ)^(j+k))*P).natDegree<n :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt hdeg
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hi.injOn
    ((Polynomial.degree_le_natDegree).trans_lt ?_)
    ((Polynomial.degree_le_natDegree).trans_lt ?_)
  · intro i hi
    obtain ⟨r,hr⟩ := hpair i
    have hh : (f r).powerCoefficient j k=(-1:ℂ)^(j+k)*(f i).powerCoefficient j k := by
      let g : HermiteDiskBranch n (-z i) := hr ▸ f r
      have hh := (f i).opposite_powerCoefficient hn g j k
      rwa [(f r).cast_powerCoefficient hr j k] at hh
    simp only [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
      Polynomial.eval_mul,Polynomial.eval_C,←hr,hP,hh]
    ring
  · simpa only [Finset.card_univ,Fintype.card_fin] using
      (show ((P.comp (-Polynomial.X)).natDegree:WithBot ℕ)<(n:WithBot ℕ) from
        WithBot.coe_lt_coe.mpr hleft)
  · simpa only [Finset.card_univ,Fintype.card_fin] using
      (show ((Polynomial.C ((-1:ℂ)^(j+k))*P).natDegree:WithBot ℕ)<(n:WithBot ℕ) from
        WithBot.coe_lt_coe.mpr hright)

/-- The coefficient parity statement, which is what the finite jet
matrix uses when selecting the odd quotient-basis coordinates. -/
theorem hermite_coefficient_representative_coeff_zero {n : ℕ} (hn : 0<n)
    (z : Fin n→ℂ) (hi : Function.Injective z)
    (hpair : ∀i,∃r,z r= -z i)
    (f : ∀i,HermiteDiskBranch n (z i)) (P : ℂ[X]) (hdeg : P.natDegree<n)
    (j k : ℕ) (c : ℂ)
    (hP : ∀i,P.eval (z i)=c*(f i).powerCoefficient j k)
    {ℓ : ℕ} (hℓ : (-1:ℂ)^ℓ≠(-1:ℂ)^(j+k)) : P.coeff ℓ=0 := by
  have he := congrArg (fun Q : ℂ[X] => Q.coeff ℓ)
    (hermite_coefficient_representative_parity hn z hi hpair f P hdeg j k c hP)
  rw [show -(Polynomial.X:ℂ[X])=Polynomial.C (-1)*Polynomial.X by simp,
    Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_C_mul] at he
  have he' : (-1:ℂ)^ℓ*P.coeff ℓ=(-1:ℂ)^(j+k)*P.coeff ℓ := by
    simpa only [mul_comm] using he
  exact (mul_eq_mul_right_iff.mp he').resolve_left hℓ

end Laguerre
