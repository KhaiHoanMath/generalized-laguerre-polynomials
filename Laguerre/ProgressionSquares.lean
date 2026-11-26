import Laguerre.ProgressionCubes

/-!
# Spacing and primitive lines for square progressions

These finite lemmas support the square case of the dense-power argument.
-/

namespace Laguerre
open Finset

private theorem square_gap_sq {x y : ℕ} (_hx : 0 < x) (hxy : x < y) :
    4*x^2 ≤ (y^2-x^2)^2 := by
  have hpow := Nat.pow_le_pow_left (by omega : x+1 ≤ y) 2
  have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hxy.le 2)
  have hgap : 2*x ≤ y^2-x^2 := by nlinarith
  have h := Nat.pow_le_pow_left hgap 2
  nlinarith only [h]

/-- Two different terms cannot have the same square-free coefficient in
the large-initial-term range. This holds for any integral coefficients,
whether or not they are smooth or square-free. -/
theorem square_cofactors_distinct {k A d : ℕ} (_hA : 0 < A) (hd : 0 < d)
    (hlarge : (d*k)^2 < 4*A) (I : Finset ℕ) (hI : I ⊆ range k)
    (a x : ℕ → ℕ) (ha : ∀ j ∈ I, 0 < a j) (hx : ∀ j ∈ I, 0 < x j)
    (heq : ∀ j ∈ I, A+d*j = a j*(x j)^2) :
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
    have hpow := Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 2
    have hmul := Nat.mul_le_mul_left (a i) hpow
    rw [heq i hi, heq j hj, ← hij] at hterms
    omega
  have hgap := square_gap_sq (hx i hi) hxi
  have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hxi.le 2)
  have hdiff : a i*((x j)^2-(x i)^2) = d*(j-i) := by
    have h₁ := heq i hi
    have h₂ := heq j hj
    rw [← hij] at h₂
    have hjdiff := Nat.sub_add_cancel hlt.le
    nlinarith
  have hai := ha i hi
  have ha2 : a i ≤ (a i)^2 := by nlinarith
  have hgapscaled := Nat.mul_le_mul_left ((a i)^2) hgap
  have hpower := Nat.mul_le_mul_right (4*(x i)^2) ha2
  have hlower : 4*A ≤ (a i*((x j)^2-(x i)^2))^2 := by
    have h₁ := heq i hi
    nlinarith
  have hbound : d*(j-i) ≤ d*k := Nat.mul_le_mul_left _ (by omega)
  have hsquare := Nat.pow_le_pow_left hbound 2
  rw [hdiff] at hlower
  omega

/-- Actual canonical cofactors in the deletion argument are therefore
distinct; no choice of decomposition enters this statement. -/
theorem powerFreePart_square_injOn {k A d : ℕ} (hA : 0 < A) (hd : 0 < d)
    (hlarge : (d*k)^2 < 4*A) (I : Finset ℕ) (hI : I ⊆ range k) :
    Set.InjOn (fun j => powerFreePart (A+d*j) 2) (I : Set ℕ) := by
  apply square_cofactors_distinct hA hd hlarge I hI
    (fun j => powerFreePart (A+d*j) 2) (fun j => powerRootPart (A+d*j) 2)
  · exact fun j _ => powerFreePart_pos _ _
  · exact fun j _ => powerRootPart_pos _ _
  · exact fun j _ => eq_powerFreePart_mul_powerRootPart (by omega) 2

/-- The extracted square roots are distinct on the small-cofactor set.
Cancellation of the common difference uses primitiveness of the
progression. -/
theorem square_roots_distinct_small_cofactors {k A d U : ℕ}
    (hAd : A.Coprime d) (hlarge : U*k < A)
    (I : Finset ℕ) (hI : I ⊆ range k) (a x : ℕ → ℕ)
    (ha : ∀ j ∈ I, a j ≤ U)
    (heq : ∀ j ∈ I, A+d*j = a j*(x j)^2) :
    Set.InjOn x (I : Set ℕ) := by
  intro i hi j hj hsame
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hj hi hsame.symm (Ne.symm hne) (by omega)
  have hi' := mem_range.mp (hI hi)
  have hj' := mem_range.mp (hI hj)
  have hxd₁ : (x i)^2 ∣ A+d*i := by rw [heq i hi]; exact dvd_mul_left _ _
  have hxd₂ : (x i)^2 ∣ A+d*j := by rw [heq j hj, hsame]; exact dvd_mul_left _ _
  have hcop : ((x i)^2).Coprime d := Nat.Coprime.of_dvd_left hxd₁
    ((Nat.coprime_add_mul_left_left A d i).mpr hAd)
  have hdist : (x i)^2 ∣ j-i := by
    apply hcop.dvd_of_dvd_mul_left
    simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub hxd₂ hxd₁
  have hroot := Nat.le_of_dvd (by omega : 0 < j-i) hdist
  have hmul := Nat.mul_le_mul (ha i hi) (show (x i)^2 ≤ k by omega)
  have hval := heq i hi
  omega

/-- On an integral determinant line, the quotient by the primitive
horizontal step determines the point. -/
theorem determinant_line_quotient_injective {x₀ y₀ x y u v : ℕ}
    (hx₀ : 0<x₀)
    (hdet : (x₀:ℤ)*y-(y₀:ℤ)*x=(x₀:ℤ)*v-(y₀:ℤ)*u)
    (hquot : x/(x₀/x₀.gcd y₀)=u/(x₀/x₀.gcd y₀)) : x=u ∧ y=v := by
  let e := x₀.gcd y₀
  let R := x₀/e
  let T := y₀/e
  have he : 0<e := Nat.gcd_pos_of_pos_left y₀ hx₀
  have hR : 0<R := Nat.div_pos (Nat.gcd_le_left y₀ hx₀) he
  have hcop : R.Coprime T := Nat.coprime_div_gcd_div_gcd he
  have heR : e*R=x₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₀ y₀)
  have heT : e*T=y₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right x₀ y₀)
  have hnat : x₀*v+y₀*x=x₀*y+y₀*u := by
    have hz : (x₀:ℤ)*v+(y₀:ℤ)*x=(x₀:ℤ)*y+(y₀:ℤ)*u := by linarith
    exact_mod_cast hz
  have hxu : x=u := by
    wlog hxu : x≤u generalizing x y u v
    · exact (this hdet.symm hquot.symm (by nlinarith only [hnat]) (by omega)).symm
    have hyv : y≤v := by
      by_contra h
      have hlt : v<y := by omega
      have hleft := Nat.mul_lt_mul_of_pos_left hlt hx₀
      have hright := Nat.mul_le_mul_left y₀ hxu
      omega
    have hdiff : x₀*(v-y)=y₀*(u-x) := by
      have h₁ := Nat.sub_add_cancel hyv
      have h₂ := Nat.sub_add_cancel hxu
      nlinarith only [hnat,h₁,h₂]
    have hprimitive : R*(v-y)=T*(u-x) := by
      apply Nat.mul_left_cancel he
      calc
        e*(R*(v-y)) = x₀*(v-y) := by rw [←mul_assoc,heR]
        _ = y₀*(u-x) := hdiff
        _ = e*(T*(u-x)) := by rw [←mul_assoc,heT]
    have hd : R∣u-x := hcop.dvd_of_dvd_mul_left (by
      rw [←hprimitive]
      exact dvd_mul_right _ _)
    have hsmall : u-x<R := by
      have hr := Nat.mod_lt u hR
      have hu := Nat.mod_add_div u R
      have hx := Nat.mod_add_div x R
      change x/R=u/R at hquot
      rw [hquot] at hx
      omega
    by_contra hne
    have hpos : 0<u-x := by omega
    exact (Nat.le_of_dvd hpos hd).not_gt hsmall
  refine ⟨hxu,?_⟩
  rw [hxu] at hnat
  exact (Nat.mul_left_cancel hx₀ (by omega : x₀*v=x₀*y)).symm

/-- The common square divisor divides the index difference after the
coprime common difference is cancelled. -/
theorem shared_square_gcd_dvd_distance {A d p i j ai aj x y : ℕ}
    (hAd : A.Coprime d) (hpi : p∣ai) (hpj : p∣aj)
    (hi : A+d*i=ai*x^2) (hj : A+d*j=aj*y^2) :
    p*(x.gcd y)^2∣j-i := by
  have hd₁ : p*(x.gcd y)^2∣A+d*i := by
    rw [hi]
    exact mul_dvd_mul hpi (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 2)
  have hd₂ : p*(x.gcd y)^2∣A+d*j := by
    rw [hj]
    exact mul_dvd_mul hpj (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 2)
  have hcop : (p*(x.gcd y)^2).Coprime d := Nat.Coprime.of_dvd_left hd₁
    ((Nat.coprime_add_mul_left_left A d i).mpr hAd)
  apply hcop.dvd_of_dvd_mul_left
  simpa only [Nat.add_sub_add_left,←Nat.mul_sub] using Nat.dvd_sub hd₂ hd₁


end Laguerre
