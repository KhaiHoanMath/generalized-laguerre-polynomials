import Laguerre.SmallDegree
import Laguerre.Uniformity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The Galois group in degree four

For a positive integral parameter, the centered quartic has irreducible
cubic resolvent. Writing a putative root as `2s · (m/d)` with `m/d` in lowest terms gives
`m ∣ 8` and `m² + 6md + 6d² ∣ 6m + 8d`. These give a short finite
calculation, avoiding the integral-point calculation on the resolvent curve.
The splitting field therefore has degree divisible by both three and four.
-/

namespace Laguerre

open Polynomial
open scoped IntermediateField

/-- Cubic resolvent of the centered quartic. Its roots are the squares of
the sums of two distinct centered roots, with complementary pairs identified. -/
noncomputable def quarticResolvent (s : ℚ) : ℚ[X] :=
  C 1 * X^3 + C (12*s) * X^2 + C (24*s*(s-1)) * X + C (-(64*s^2))

theorem quarticResolvent_monic (s : ℚ) : (quarticResolvent s).Monic :=
  leadingCoeff_cubic one_ne_zero

theorem quarticResolvent_natDegree (s : ℚ) : (quarticResolvent s).natDegree = 3 :=
  natDegree_cubic one_ne_zero

private theorem finite_resolvent_check (i : Fin 17) (j : Fin 11) :
    let m : ℤ := (i.val : ℤ)-8
    let d : ℤ := j.val
    let u := m*(m^2+6*m*d+6*d^2)
    let v := (6*m+8*d)*d^2
    0 < d → (u ∣ v → 0 < u*v → False) := by
  revert i j
  decide

private theorem resolvent_fraction_impossible (s m d : ℤ) (hs : 0 < s) (hd : 0 < d)
    (hcop : IsCoprime m d)
    (h : s*m*(m^2+6*m*d+6*d^2) = (6*m+8*d)*d^2) : False := by
  let q := m^2+6*m*d+6*d^2
  change s*m*q = (6*m+8*d)*d^2 at h
  have hdvd_m : m ∣ (6*m+8*d)*d^2 := ⟨s*q, by linear_combination -h⟩
  have hm8d : m ∣ 8*d :=
    (dvd_add_right (dvd_mul_left m 6)).mp ((hcop.pow_right (n := 2)).dvd_of_dvd_mul_right hdvd_m)
  have hm8 := hcop.dvd_of_dvd_mul_right hm8d
  have hmabs := Int.natAbs_le_of_dvd_ne_zero hm8 (by decide)
  have hmb : -8 ≤ m ∧ m ≤ 8 := by omega
  have hqcop : IsCoprime q d := by
    have hc := (hcop.pow_left (m := 2)).add_mul_left_left (6*m+6*d)
    rwa [show q = m^2+d*(6*m+6*d) by dsimp [q]; ring]
  have hqdvd : q ∣ 6*m+8*d :=
    (hqcop.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨s*m, by linear_combination -h⟩
  have hdb : d ≤ 10 := by
    by_contra! hl
    have hv : 0 < 6*m+8*d := by omega
    have hbound := Int.le_of_dvd hv hqdvd
    dsimp [q] at hbound
    have h₁ := mul_nonneg (show 0 ≤ m+8 by omega) hd.le
    have h₂ := mul_nonneg (show 0 ≤ d-11 by omega) (show 0 ≤ 6*d+10 by omega)
    nlinarith [sq_nonneg m]
  let i : Fin 17 := ⟨(m+8).toNat, by omega⟩
  let j : Fin 11 := ⟨d.toNat, by omega⟩
  have hm : (i.val : ℤ) - 8 = m := by dsimp [i]; omega
  have hn : (j.val : ℤ) = d := by dsimp [j]; omega
  have hfinite := finite_resolvent_check i j
  dsimp only at hfinite
  rw [hm, hn] at hfinite
  have hne : m*q ≠ 0 := by
    intro he
    have hx : (6*m+8*d)*d^2 = 0 := by rw [← h]; linear_combination s*he
    have hsum : 6*m+8*d = 0 := (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ hd.ne')
    have hmne : m ≠ 0 := by omega
    have hqz := (mul_eq_zero.mp he).resolve_left hmne
    dsimp [q] at hqz
    have heq : 9*(m^2+6*m*d+6*d^2) + 2*d^2 = (3*m+4*d)*(3*m+14*d) := by ring
    have hc : 3*m+4*d = 0 := by omega
    rw [hc, zero_mul, hqz] at heq
    nlinarith [sq_pos_of_pos hd]
  apply hfinite hd ⟨s, by linear_combination -h⟩
  change 0 < (m*q)*((6*m+8*d)*d^2)
  rw [← h]
  have hc := mul_pos hs (sq_pos_of_ne_zero hne)
  nlinarith only [hc]

/-- The cubic resolvent has no rational root for any positive integral parameter. -/
theorem quarticResolvent_irreducible (s : ℤ) (hs : 0 < s) :
    Irreducible (quarticResolvent (s : ℚ)) := by
  have hp := quarticResolvent_monic (s : ℚ)
  apply (hp.irreducible_iff_roots_eq_zero_of_degree_le_three ?_ ?_).mpr
  · apply Multiset.eq_zero_of_forall_notMem
    intro z hz
    have he := (mem_roots hp.ne_zero).mp hz
    simp [IsRoot, quarticResolvent] at he
    let t : ℚ := z/(2*s)
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
    have hz' : z = 2*s*t := by dsimp [t]; field_simp
    rw [hz'] at he
    have hmul : (8*(s:ℚ)^2) * (s*t*(t^2+6*t+6) - (6*t+8)) = 0 := by
      linear_combination he
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
    rw [← t.num_div_den] at he'
    have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    field_simp at he'
    apply resolvent_fraction_impossible s t.num t.den hs (by exact_mod_cast t.den_pos)
      t.isCoprime_num_den
    exact_mod_cast (show (s : ℚ)*t.num*(t.num^2+6*t.num*t.den+6*(t.den:ℚ)^2) =
      (6*t.num+8*(t.den:ℚ))*(t.den:ℚ)^2 by linear_combination he')
  · rw [quarticResolvent_natDegree]; decide
  · rw [quarticResolvent_natDegree]

private theorem resolvent_identity {K : Type*} [Field K] [CharZero K] (s A D B C : K)
    (h : ∀ x : K, (x^2-A*x+B)*(x^2-D*x+C) = x^4+6*s*x^2+8*s*x+3*s^2+6*s) :
    (A^2)^3 + 12*s*(A^2)^2 + 24*s*(s-1)*A^2 - 64*s^2 = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have hm := h (-1)
  have h₂ := h 2
  have hD : D = -A := by linear_combination (-1/6:K)*h₂+(1/2:K)*h₁-(1/2:K)*h₀+(1/6:K)*hm
  rw [hD] at h₁ hm
  have hsum : B+C = 6*s+A^2 := by linear_combination (1/2:K)*h₁+(1/2:K)*hm-h₀
  have hdiff : A*(B-C) = 8*s := by linear_combination (1/2:K)*h₁-(1/2:K)*hm
  have hprod : B*C = 3*s^2+6*s := by simpa using h₀
  have he : A^2*((6*s+A^2)^2-4*(3*s^2+6*s))=(8*s)^2 := by
    rw [← hsum, ← hprod, ← hdiff]; ring
  linear_combination he

/-- A root of the cubic resolvent belongs to the actual splitting field of
the unshifted quartic. -/
theorem exists_quarticResolvent_root_in_splittingField (s : ℚ) :
    ∃ z : (H 4 s).SplittingField, aeval z (quarticResolvent s) = 0 := by
  let K := (H 4 s).SplittingField
  let S := algebraMap ℚ K s
  let g := (H 4 s).map (algebraMap ℚ K)
  have hsplit : g.Splits := SplittingField.splits _
  have hmon : g.Monic := (monic_H 4 s).map _
  have hdeg : g.natDegree = 4 := by simp [g]
  obtain ⟨a,b,c,d,hr⟩ := Multiset.card_eq_four.mp
    (hsplit.natDegree_eq_card_roots.symm.trans hdeg)
  let A := (a+S)+(b+S)
  let D := (c+S)+(d+S)
  let B := (a+S)*(b+S)
  let E := (c+S)*(d+S)
  have h (x : K) :
      (x^2-A*x+B)*(x^2-D*x+E) = x^4+6*S*x^2+8*S*x+3*S^2+6*S := by
    have he := hsplit.eval_eq_prod_roots_of_monic hmon (x-S)
    rw [hr] at he
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton] at he
    have hev : g.eval (x-S) = x^4+6*S*x^2+8*S*x+3*S^2+6*S := by
      simp only [g,map_H,eval_H_four,S,sub_add_cancel]
    rw [← hev, he]
    dsimp [A,D,B,E]
    ring
  refine ⟨A^2, ?_⟩
  simpa [quarticResolvent,S,sub_eq_add_neg] using resolvent_identity S A D B E h

private theorem degree_dvd_finrank_of_root {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] {p : ℚ[X]} (h : Irreducible p) (hm : p.Monic)
    {z : K} (hz : aeval z p = 0) : p.natDegree ∣ Module.finrank ℚ K := by
  have hmin := minpoly.eq_of_irreducible_of_monic h hz hm
  have hd := Module.finrank_dvd_finrank_right ℚ ℚ⟮z⟯ K
  rwa [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ z), ← hmin] at hd

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- There are no degree-four exceptions to alternating containment in
Corollary 5.6, for any positive integral parameter. -/
theorem containsAlternating_H_four (s : ℤ) (hs : 0 < s) : ContainsAlternating (H 4 (s : ℚ)) := by
  classical
  let f := H 4 (s : ℚ)
  let K := f.SplittingField
  let ρ := Polynomial.Gal.galActionHom f ℂ
  have hf : Irreducible f := irreducible_H_four s hs
  have hd : f.natDegree = 4 := natDegree_H ..
  obtain ⟨z,hz⟩ := exists_quarticResolvent_root_in_splittingField (s : ℚ)
  have h₃ : 3 ∣ Module.finrank ℚ K := by
    simpa only [quarticResolvent_natDegree] using
      degree_dvd_finrank_of_root (quarticResolvent_irreducible s hs) (quarticResolvent_monic _) hz
  let x : K := rootOfSplits (SplittingField.splits f)
    (by rw [degree_map, degree_eq_natDegree hf.ne_zero, hd]; decide)
  have hx : aeval x f = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits ..
  have h₄ : 4 ∣ Module.finrank ℚ K := by
    rw [← hd]
    exact degree_dvd_finrank_of_root hf (monic_H ..) hx
  have hcard : Nat.card ρ.range = Module.finrank ℚ K := by
    rw [← Polynomial.Gal.card_of_separable hf.separable]
    simpa only [Nat.card_eq_fintype_card] using
      Fintype.card_coeSort_range (Polynomial.Gal.galActionHom_injective f ℂ)
  have h12 : 12 ∣ Nat.card ρ.range := hcard ▸
    (by exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 4) h₃ h₄)
  have hr : Nat.card (f.rootSet ℂ) = 4 := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), hd]
  have hind := ρ.range.index_mul_card
  rw [Nat.card_perm, hr] at hind
  have hpos := Nat.card_pos (α := ρ.range)
  apply Equiv.Perm.alternatingGroup_le_of_index_le_two (G := ρ.range)
  have hge := Nat.le_of_dvd hpos h12
  change ρ.range.index * Nat.card ρ.range = (4:ℕ).factorial at hind
  rw [show (4:ℕ).factorial = 24 by decide] at hind
  by_contra! hidx
  have hbound := Nat.mul_le_mul (show 3 ≤ ρ.range.index by omega) hge
  omega

end Laguerre
