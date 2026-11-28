import Laguerre.FullJetReconstruction
import Laguerre.HermiteFormalPolynomial
import Laguerre.HermiteTaylorParity
import Laguerre.HermiteOddJetMatrix

/-!
# The supplied integral Hermite jets give the actual full coordinate map

Dividing the common integral representatives by their proved common
denominator gives the unique complex representatives of the actual
Taylor coefficients. Their degree and reflection parity verify every
coordinate premise of the finite duality construction. The weighted
monomial columns agree exactly with the repository's concrete odd matrix.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial Complex Matrix Finset
open Interpolation
open scoped Classical PowerSeries

/-- Normalize the supplied integral representative by its common
nonzero denominator. -/
def normalizedJetRepresentative {n D : ℕ} (P : Fin n→Fin (D+2)→ℤ[X])
    (q : ℂ) (i : Fin n) (k : Fin (D+2)) : ℂ[X] :=
  Polynomial.C q⁻¹*(P i k).map (Int.castRingHom ℂ)

theorem normalizedJetRepresentative_coeff {n D : ℕ}
    (P : Fin n→Fin (D+2)→ℤ[X]) (q : ℂ) (i : Fin n) (k : Fin (D+2)) (a : ℕ) :
    (normalizedJetRepresentative P q i k).coeff a=q⁻¹*((P i k).coeff a:ℂ) := by
  simp [normalizedJetRepresentative]

theorem normalizedJetRepresentative_degree {n D : ℕ}
    (P : Fin n→Fin (D+2)→ℤ[X]) (q : ℂ)
    (hdeg : ∀i k,(P i k).natDegree<n) (i : Fin n) (k : Fin (D+2)) :
    (normalizedJetRepresentative P q i k).natDegree<n := by
  exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
    (Polynomial.natDegree_map_le.trans_lt (hdeg i k))

theorem normalizedJetRepresentative_eval {n D : ℕ}
    (P : Fin n→Fin (D+2)→ℤ[X]) (q : ℂ) (hq : q≠0)
    (z : Fin n→ℂ) (f : ∀i,HermiteDiskBranch n (z i))
    (hP : ∀j k i,aeval (z i) (P j k)=q*(f i).powerCoefficient j.val k.val)
    (j : Fin n) (k : Fin (D+2)) (i : Fin n) :
    (normalizedJetRepresentative P q j k).eval (z i)=
      (f i).powerCoefficient j.val k.val := by
  unfold normalizedJetRepresentative
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map]
  change q⁻¹*aeval (z i) (P j k)=_
  rw [hP,←mul_assoc,inv_mul_cancel₀ hq,one_mul]

theorem normalizedJetRepresentative_formal_eval {n D : ℕ}
    (P : Fin n→Fin (D+2)→ℤ[X]) (q : ℂ) (hq : q≠0)
    (z : Fin n→ℂ) (f : ∀i,HermiteDiskBranch n (z i))
    (hP : ∀j k i,aeval (z i) (P j k)=q*(f i).powerCoefficient j.val k.val)
    (j : Fin n) (k : Fin (D+2)) (i : Fin n) :
    (normalizedJetRepresentative P q j k).eval (z i)=
      PowerSeries.coeff k.val ((f i).formalSeries^j.val) := by
  rw [(f i).formalSeries_power_coefficient]
  exact normalizedJetRepresentative_eval P q hq z f hP j k i

private theorem neg_one_pow_ne_of_mod_two_ne {a c : ℕ} (h : a%2≠c%2) :
    (-1:ℂ)^a≠(-1)^c := by
  rw [neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  have ha := Nat.mod_lt a (by decide : 0<2)
  have hc := Nat.mod_lt c (by decide : 0<2)
  by_cases ha₀ : a%2=0
  · have hc₁ : c%2=1 := by omega
    norm_num [ha₀,hc₁]
  · have ha₁ : a%2=1 := by omega
    have hc₀ : c%2=0 := by omega
    norm_num [ha₁,hc₀]

theorem normalizedJetRepresentative_parity {n D : ℕ} (hn : 0<n)
    (P : Fin n→Fin (D+2)→ℤ[X]) (q : ℂ) (hq : q≠0)
    (z : Fin n→ℂ) (hz : Function.Injective z) (hpair : ∀i,∃r,z r= -z i)
    (f : ∀i,HermiteDiskBranch n (z i))
    (hdeg : ∀i k,(P i k).natDegree<n)
    (hP : ∀j k i,aeval (z i) (P j k)=q*(f i).powerCoefficient j.val k.val)
    (i : Fin n) (k : Fin (D+2)) (a : ℕ) (ha : a%2≠(i.val+k.val)%2) :
    (normalizedJetRepresentative P q i k).coeff a=0 := by
  apply hermite_coefficient_representative_coeff_zero hn z hz hpair f
    (normalizedJetRepresentative P q i k)
    (normalizedJetRepresentative_degree P q hdeg i k) i.val k.val 1
  · intro r
    simpa using normalizedJetRepresentative_eval P q hq z f hP i k r
  · exact neg_one_pow_ne_of_mod_two_ne ha

/-- The actual supported weighted monomial represented by a good full
row. -/
def goodWeightedColumn {b D : ℕ} (hD : Even D)
    (c : {r : FullRow b D // GoodRow r}) : Fin (2*b)×Fin (D+1) :=
  (⟨rowPower c.val,rowPower_lt _⟩,
    ⟨primalParameterPower c,primalParameterPower_lt hD c⟩)

/-- The full matrix entry agrees with the integral column coefficient
after the denominator is divided out. -/
theorem fullPolynomialJetMatrix_normalized {b D : ℕ} (hD : Even D)
    (P : Fin (2*b)→Fin (D+2)→ℤ[X]) (q : ℂ)
    (r : FullRow b D) (c : {r : FullRow b D // GoodRow r}) :
    fullPolynomialJetMatrix (normalizedJetRepresentative P q) r c=
      q⁻¹*((fullJetColumnPolynomial P (goodWeightedColumn hD c).1
        (goodWeightedColumn hD c).2 r.1).coeff (rowPower r):ℂ) := by
  have hw := primal_weight_identity hD c
  have hs : rowPower c.val+2*primalParameterPower c≤D := by omega
  have hc : D-(rowPower c.val+2*primalParameterPower c)=c.val.1.val := by omega
  unfold fullPolynomialJetMatrix fullJetColumnPolynomial goodWeightedColumn
  simp only [hs,true_and,hc]
  split_ifs with h
  · exact normalizedJetRepresentative_coeff P q _ _ _
  · simp

/-- Restricting to an odd order gives exactly an entry of the concrete
rational odd jet matrix, mapped into the complex numbers. -/
theorem fullPolynomialJetMatrix_odd_entry {b : ℕ}
    (P : Fin (2*b)→Fin (2*(2*b)^2+2)→ℤ[X])
    (r : Fin ((2*b)^2+1)×Fin b)
    (c : {r : FullRow b (2*(2*b)^2) // GoodRow r}) :
    fullPolynomialJetMatrix
      (normalizedJetRepresentative P (hermiteJetDenominator (2*b):ℂ))
        (fullOddJetIndex (2*b) r.1,r.2) c=
      (fullOddJetRationalMatrix (2*b) b P r
        (goodWeightedColumn (even_two_mul _) c):ℂ) := by
  rw [fullPolynomialJetMatrix_normalized (even_two_mul _)]
  have hp : rowPower (fullOddJetIndex (2*b) r.1,r.2)=2*r.2.val+1 := by
    simp [rowPower,fullOddJetIndex]
  rw [hp]
  simp only [fullOddJetRationalMatrix,fullOddJetIntegerMatrix]
  push_cast
  rw [div_eq_mul_inv,mul_comm]

end Laguerre.JetDuality
