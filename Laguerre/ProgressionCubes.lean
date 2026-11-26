import Laguerre.ProgressionDeletion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spacing in progressions of cubes

The cofactors in a primitive progression cannot repeat once its initial
term exceeds the square of its length. This is one of the two spacing
inputs to the dense-power argument. The integer determinant estimates
below isolate its second input without asymptotic notation.
-/

namespace Laguerre
open Finset

private theorem cube_gap_sq {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    4*x^3 ≤ (y^3-x^3)^2 := by
  have hpow := Nat.pow_le_pow_left (by omega : x+1 ≤ y) 3
  have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hxy.le 3)
  have hgap : 2*x^2 ≤ y^3-x^3 := by nlinarith
  calc
    4*x^3 ≤ 4*x^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
    _ = (2*x^2)^2 := by ring
    _ ≤ (y^3-x^3)^2 := Nat.pow_le_pow_left hgap 2

/-- Two different terms cannot have the same cube-free coefficient in
the large-initial-term range. This holds for any integral coefficients,
whether or not they are smooth or cube-free. -/
theorem cube_cofactors_distinct {k A d : ℕ} (_hA : 0 < A) (hd : 0 < d)
    (hlarge : (d*k)^2 < 4*A) (I : Finset ℕ) (hI : I ⊆ range k)
    (a x : ℕ → ℕ) (ha : ∀ j ∈ I, 0 < a j) (hx : ∀ j ∈ I, 0 < x j)
    (heq : ∀ j ∈ I, A+d*j = a j*(x j)^3) :
    Set.InjOn a (I : Set ℕ) := by
  intro i hi j hj hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hj hi hij.symm (Ne.symm hne) (by omega)
  have hin := mem_range.mp (hI hi)
  have hjn := mem_range.mp (hI hj)
  have hterms : A+d*i < A+d*j := by nlinarith
  have hxi : x i < x j := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 3
    have hmul := Nat.mul_le_mul_left (a i) hpow
    rw [heq i hi, heq j hj, ← hij] at hterms
    omega
  have hgap := cube_gap_sq (hx i hi) hxi
  have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hxi.le 3)
  have hdiff : a i*((x j)^3-(x i)^3) = d*(j-i) := by
    have h₁ := heq i hi
    have h₂ := heq j hj
    rw [← hij] at h₂
    have hjdiff := Nat.sub_add_cancel hlt.le
    nlinarith
  have hai := ha i hi
  have ha2 : a i ≤ (a i)^2 := by nlinarith
  have hgapscaled := Nat.mul_le_mul_left ((a i)^2) hgap
  have hpower := Nat.mul_le_mul_right (4*(x i)^3) ha2
  have hlower : 4*A ≤ (a i*((x j)^3-(x i)^3))^2 := by
    have h₁ := heq i hi
    nlinarith
  have hbound : d*(j-i) ≤ d*k := Nat.mul_le_mul_left _ (by omega)
  have hsquare := Nat.pow_le_pow_left hbound 2
  rw [hdiff] at hlower
  omega

/-- Actual canonical cofactors in the deletion argument are therefore
distinct; no choice of decomposition enters this statement. -/
theorem powerFreePart_cube_injOn {k A d : ℕ} (hA : 0 < A) (hd : 0 < d)
    (hlarge : (d*k)^2 < 4*A) (I : Finset ℕ) (hI : I ⊆ range k) :
    Set.InjOn (fun j => powerFreePart (A+d*j) 3) (I : Set ℕ) := by
  apply cube_cofactors_distinct hA hd hlarge I hI
    (fun j => powerFreePart (A+d*j) 3) (fun j => powerRootPart (A+d*j) 3)
  · exact fun j _ => powerFreePart_pos _ _
  · exact fun j _ => powerRootPart_pos _ _
  · exact fun j _ => eq_powerFreePart_mul_powerRootPart (by omega) 3

/-- The extracted cube roots are distinct on the small-cofactor set.
Cancellation of the common difference uses primitiveness of the
progression. -/
theorem cube_roots_distinct_small_cofactors {k A d U : ℕ}
    (hAd : A.Coprime d) (hlarge : U*k < A)
    (I : Finset ℕ) (hI : I ⊆ range k) (a x : ℕ → ℕ)
    (ha : ∀ j ∈ I, a j ≤ U)
    (heq : ∀ j ∈ I, A+d*j = a j*(x j)^3) :
    Set.InjOn x (I : Set ℕ) := by
  intro i hi j hj hsame
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hj hi hsame.symm (Ne.symm hne) (by omega)
  have hi' := mem_range.mp (hI hi)
  have hj' := mem_range.mp (hI hj)
  have hxd₁ : (x i)^3 ∣ A+d*i := by rw [heq i hi]; exact dvd_mul_left _ _
  have hxd₂ : (x i)^3 ∣ A+d*j := by rw [heq j hj, hsame]; exact dvd_mul_left _ _
  have hcop : ((x i)^3).Coprime d := Nat.Coprime.of_dvd_left hxd₁
    ((Nat.coprime_add_mul_left_left A d i).mpr hAd)
  have hdist : (x i)^3 ∣ j-i := by
    apply hcop.dvd_of_dvd_mul_left
    simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub hxd₂ hxd₁
  have hroot := Nat.le_of_dvd (by omega : 0 < j-i) hdist
  have hmul := Nat.mul_le_mul (ha i hi) (show (x i)^3 ≤ k by omega)
  have hval := heq i hi
  omega

/-- Equal determinant and equal positive gcd determine a positive
integer pair. This elementary identity replaces lattice-line counting
in the cubic specialization. -/
theorem pair_eq_of_cross_mul_eq_of_gcd_eq {x y u v : ℕ}
    (hx : 0 < x) (hu : 0 < u)
    (hcross : x*v = y*u) (hgcd : x.gcd y = u.gcd v) : x = u ∧ y = v := by
  have he : 0 < x.gcd y := Nat.gcd_pos_of_pos_left y hx
  have hprod : x*(x.gcd y) = u*(x.gcd y) := by
    calc
      x*(x.gcd y) = x*(u.gcd v) := by rw [hgcd]
      _ = (x*u).gcd (x*v) := (Nat.gcd_mul_left x u v).symm
      _ = (x*u).gcd (y*u) := by rw [hcross]
      _ = (x.gcd y)*u := Nat.gcd_mul_right x u y
      _ = _ := by ring
  have hxu := Nat.mul_right_cancel he hprod
  refine ⟨hxu,?_⟩
  rw [hxu, Nat.mul_comm y u] at hcross
  exact (Nat.mul_left_cancel hu hcross).symm

/-- A common cofactor divisor times the cube of the two root variables'
gcd divides their index difference. -/
theorem shared_cube_gcd_dvd_distance {A d p i j ai aj x y : ℕ}
    (hAd : A.Coprime d) (hpi : p ∣ ai) (hpj : p ∣ aj)
    (hi : A+d*i = ai*x^3) (hj : A+d*j = aj*y^3) :
    p*(x.gcd y)^3 ∣ j-i := by
  have hd₁ : p*(x.gcd y)^3 ∣ A+d*i := by
    rw [hi]
    exact mul_dvd_mul hpi (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 3)
  have hd₂ : p*(x.gcd y)^3 ∣ A+d*j := by
    rw [hj]
    exact mul_dvd_mul hpj (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 3)
  have hcop : (p*(x.gcd y)^3).Coprime d := Nat.Coprime.of_dvd_left hd₁
    ((Nat.coprime_add_mul_left_left A d i).mpr hAd)
  apply hcop.dvd_of_dvd_mul_left
  simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub hd₂ hd₁

/-- A convenient integral gcd bound, sufficient for counting the
proportional pairs after the determinant vanishes. -/
theorem shared_cube_gcd_le_div {k A d P p i j ai aj x y : ℕ}
    (hAd : A.Coprime d) (hP : 0 < P) (hp : P ≤ p)
    (hij : i < j) (hjk : j < k) (hx : 0 < x)
    (hpi : p ∣ ai) (hpj : p ∣ aj)
    (hi : A+d*i = ai*x^3) (hj : A+d*j = aj*y^3) :
    x.gcd y ≤ k/P := by
  have he := Nat.gcd_pos_of_pos_left y hx
  have hpow : x.gcd y ≤ (x.gcd y)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right he (by decide : 1 ≤ 3)
  have hdvd := shared_cube_gcd_dvd_distance hAd hpi hpj hi hj
  have hdist := Nat.le_of_dvd (by omega : 0 < j-i) hdvd
  apply (Nat.le_div_iff_mul_le hP).mpr
  calc
    x.gcd y*P = P*(x.gcd y) := by ring
    _ ≤ p*(x.gcd y)^3 := Nat.mul_le_mul hp hpow
    _ ≤ j-i := hdist
    _ ≤ k := by omega

end Laguerre
