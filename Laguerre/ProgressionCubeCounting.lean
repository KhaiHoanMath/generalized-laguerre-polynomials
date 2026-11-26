import Laguerre.ProgressionCubeDeterminant
import Mathlib.Data.Fintype.Card

/-!
# Counting shared large factors of small cube coefficients

The cubic determinant vanishes under an explicit height test. A shared
factor is then determined by two bounded divided cofactors and one
bounded gcd. This gives a completely finite bound, independent of the
initial term of the progression.
-/

namespace Laguerre
open Finset
open scoped Classical

/-- An explicit exceptional-factor count. Primality is unnecessary for
this estimate: every selected factor is assigned two coefficient
divisibilities. The bound is cubic in the two quotient cutoffs and
independent of `A`. -/
theorem card_shared_cube_factors_le {k A d U P : ℕ}
    (hA : 0 < A) (hAd : A.Coprime d) (hP : 0 < P)
    (hshort : d*k ≤ A) (hlarge : U*k < A)
    (hcut : 64*(d*k)^3*U^4 < A*P^6)
    (I E : Finset ℕ) (hI : I ⊆ range k) (a x : ℕ → ℕ)
    (ha : ∀ j ∈ I, 0 < a j) (hx : ∀ j ∈ I, 0 < x j)
    (hsmall : ∀ j ∈ I, a j ≤ U)
    (heq : ∀ j ∈ I, A+d*j = a j*(x j)^3)
    (hEP : ∀ p ∈ E, P ≤ p)
    (hshared : ∀ p ∈ E, ∃ i ∈ I, ∃ j ∈ I,
      i < j ∧ p ∣ a i ∧ p ∣ a j) :
    E.card ≤ (U/P)^2*(k/P) := by
  choose i hi j hj hij hpi hpj using fun p : E => hshared p p.property
  let c : E → ℕ := fun p => a (i p)/(p:ℕ)
  let c' : E → ℕ := fun p => a (j p)/(p:ℕ)
  let e : E → ℕ := fun p => (x (i p)).gcd (x (j p))
  have hp0 (p : E) : 0 < (p:ℕ) := hP.trans_le (hEP p p.property)
  have hc (p : E) : (p:ℕ)*c p = a (i p) := Nat.mul_div_cancel' (hpi p)
  have hc' (p : E) : (p:ℕ)*c' p = a (j p) := Nat.mul_div_cancel' (hpj p)
  have hcpos (p : E) : 0 < c p :=
    Nat.div_pos (Nat.le_of_dvd (ha _ (hi p)) (hpi p)) (hp0 p)
  have hcpos' (p : E) : 0 < c' p :=
    Nat.div_pos (Nat.le_of_dvd (ha _ (hj p)) (hpj p)) (hp0 p)
  have hepos (p : E) : 0 < e p := Nat.gcd_pos_of_pos_left _ (hx _ (hi p))
  have hcbound (p : E) : c p ≤ U/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    calc
      c p*P ≤ c p*(p:ℕ) := Nat.mul_le_mul_left _ (hEP p p.property)
      _ = a (i p) := by rw [Nat.mul_comm, hc p]
      _ ≤ U := hsmall _ (hi p)
  have hcbound' (p : E) : c' p ≤ U/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    calc
      c' p*P ≤ c' p*(p:ℕ) := Nat.mul_le_mul_left _ (hEP p p.property)
      _ = a (j p) := by rw [Nat.mul_comm, hc' p]
      _ ≤ U := hsmall _ (hj p)
  have hebound (p : E) : e p ≤ k/P :=
    shared_cube_gcd_le_div hAd hP (hEP p p.property) (hij p)
      (mem_range.mp (hI (hj p))) (hx _ (hi p))
      (hpi p) (hpj p) (heq _ (hi p)) (heq _ (hj p))
  let code : E → (Icc 1 (U/P)) × (Icc 1 (U/P)) × (Icc 1 (k/P)) := fun p =>
    (⟨c p, mem_Icc.mpr ⟨hcpos p, hcbound p⟩⟩,
      ⟨c' p, mem_Icc.mpr ⟨hcpos' p, hcbound' p⟩⟩,
      ⟨e p, mem_Icc.mpr ⟨hepos p, hebound p⟩⟩)
  have hinj : Function.Injective code := by
    intro p q hpq
    have heqc : c p = c q := congrArg (fun z => z.1.val) hpq
    have heqc' : c' p = c' q := congrArg (fun z => z.2.1.val) hpq
    have heqe : e p = e q := congrArg (fun z => z.2.2.val) hpq
    have hcross : x (i p)*x (j q) = x (j p)*x (i q) := by
      apply cubic_progression_determinant_eq_zero (U := U) hA hshort
        (hEP p p.property) (hEP q q.property) (hcpos p) (hcpos' p)
      · rw [hc p]; exact hsmall _ (hi p)
      · rw [hc' p]; exact hsmall _ (hj p)
      · rw [heqc, hc q]; exact hsmall _ (hi q)
      · rw [heqc', hc' q]; exact hsmall _ (hj q)
      · rw [hc p]; exact heq _ (hi p)
      · rw [hc' p]; exact heq _ (hj p)
      · rw [heqc, hc q]; exact heq _ (hi q)
      · rw [heqc', hc' q]; exact heq _ (hj q)
      · exact mem_range.mp (hI (hi p))
      · exact mem_range.mp (hI (hj p))
      · exact mem_range.mp (hI (hi q))
      · exact mem_range.mp (hI (hj q))
      · exact hcut
    have hroot := (pair_eq_of_cross_mul_eq_of_gcd_eq
      (hx _ (hi p)) (hx _ (hi q)) hcross heqe).1
    have hindex := cube_roots_distinct_small_cofactors hAd hlarge I hI a x hsmall heq
      (hi p) (hi q) hroot
    apply Subtype.ext
    apply Nat.mul_right_cancel (hcpos p)
    calc
      (p:ℕ)*c p = a (i p) := hc p
      _ = a (i q) := by rw [hindex]
      _ = (q:ℕ)*c q := (hc q).symm
      _ = (q:ℕ)*c p := by rw [heqc]
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Nat.card_Icc,
    Nat.add_sub_cancel, pow_two, Nat.mul_assoc] using hcard

end Laguerre
