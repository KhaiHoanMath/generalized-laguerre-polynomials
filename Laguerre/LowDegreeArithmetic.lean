import Laguerre.ExceptionalPairs
import Laguerre.Discriminant
import Laguerre.GaloisSign
import Mathlib.Data.Rat.Lemmas

/-!
# Arithmetic and exact Galois images in degrees at most four

Every positive integral specialization in degrees one through four is
irreducible and has actual Galois image containing the alternating group.
The quadratic and cubic images are the full symmetric groups. In degree
four the image is the alternating group exactly when `3*s*(s+2)` is a
rational square, equivalently when `(s+1)^2 = 3*u^2+1` for a natural
number `u`; otherwise it is the full symmetric group.

These statements have no large-degree threshold. In particular, any
positive integral exception to either arithmetic conclusion has degree at
least five. The quartic square condition is a criterion, not a claim that
the alternating specializations form a finite set.
-/

noncomputable section
namespace Laguerre
open Polynomial
open scoped IntermediateField
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An irreducible monic rational polynomial of degree at most three has
alternating containment in its actual complex-root action. -/
theorem containsAlternating_of_irreducible_degree_le_three {f : ℚ[X]}
    (hm : f.Monic) (hf : Irreducible f) (hd : f.natDegree ≤ 3) :
    ContainsAlternating f := by
  classical
  let ρ := Gal.galActionHom f ℂ
  have hr : Nat.card (f.rootSet ℂ) = f.natDegree := by
    rw [Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)]
  change alternatingGroup (f.rootSet ℂ) ≤ ρ.range
  by_cases hsmall : f.natDegree ≤ 2
  · rw [alternatingGroup.eq_bot_of_card_le_two (hr ▸ hsmall)]
    exact bot_le
  have hthree : f.natDegree = 3 := by omega
  let K := f.SplittingField
  let x : K := rootOfSplits (SplittingField.splits f)
    (by rw [degree_map, degree_eq_natDegree hf.ne_zero, hthree]; decide)
  have hx : aeval x f = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits ..
  have hmin := minpoly.eq_of_irreducible_of_monic hf hx hm
  have hdvd := Module.finrank_dvd_finrank_right ℚ ℚ⟮x⟯ K
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x),
    ← hmin, hthree] at hdvd
  have hcard : Nat.card ρ.range = Module.finrank ℚ K := by
    rw [← Gal.card_of_separable hf.separable]
    simpa only [Nat.card_eq_fintype_card] using
      Fintype.card_coeSort_range (Gal.galActionHom_injective f ℂ)
  have hthree_dvd : 3 ∣ Nat.card ρ.range := hcard ▸ hdvd
  have hge := Nat.le_of_dvd (Nat.card_pos (α := ρ.range)) hthree_dvd
  have hind := ρ.range.index_mul_card
  rw [Nat.card_perm, hr, hthree, show (3 : ℕ).factorial = 6 by decide] at hind
  apply Equiv.Perm.alternatingGroup_le_of_index_le_two (G := ρ.range)
  by_contra! hidx
  have hbound := Nat.mul_le_mul (show 3 ≤ ρ.range.index by omega) hge
  omega

/-- Every positive rational quadratic specialization is irreducible. -/
theorem irreducible_H_two {s : ℚ} (hs : 0 < s) :
    Irreducible (H 2 s) := by
  apply ((monic_H 2 s).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simp) (by simp)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have he := (mem_roots (monic_H 2 s).ne_zero).mp hx
  have hev : (H 2 s).eval x = (x+s)^2+s := by
    simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, rising, Nat.choose]
    ring
  rw [IsRoot, hev] at he
  nlinarith [sq_nonneg (x+s)]

/-- The arithmetic conclusions hold at every positive parameter in
degrees one through four, without an eventual degree hypothesis. -/
theorem arithmetic_degree_le_four {n s : ℕ} (hn : 0 < n) (hn4 : n ≤ 4)
    (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  have hi : Irreducible (H n (s : ℚ)) := by
    interval_cases n
    · simpa only [H_one, map_neg, sub_neg_eq_add] using
        (Polynomial.irreducible_X_sub_C (-(s : ℚ)))
    · exact irreducible_H_two (by exact_mod_cast hs)
    · exact_mod_cast irreducible_H_three (s : ℤ) (by exact_mod_cast hs)
    · exact_mod_cast irreducible_H_four (s : ℤ) (by exact_mod_cast hs)
  refine ⟨hi, ?_⟩
  by_cases hthree : n ≤ 3
  · exact containsAlternating_of_irreducible_degree_le_three
      (monic_H ..) hi (by simpa using hthree)
  · have hn : n = 4 := by omega
    subst n
    exact_mod_cast containsAlternating_H_four (s : ℤ) (by exact_mod_cast hs)

/-- Any positive integral reducibility or alternating-containment
exception has degree at least five. -/
theorem five_le_degree_of_arithmetic_exception {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s)
    (hbad : ¬Irreducible (H n (s : ℚ)) ∨ ¬ContainsAlternating (H n (s : ℚ))) :
    5 ≤ n := by
  by_contra! hsmall
  obtain ⟨hi, ha⟩ := arithmetic_degree_le_four hn (by omega) hs
  exact hbad.elim (fun h => h hi) (fun h => h ha)

/-- In degrees two and three the actual Galois permutation image is
the full symmetric group for every positive integral parameter. -/
theorem symmetric_image_degree_two_or_three {n s : ℕ}
    (hn : n = 2 ∨ n = 3) (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨hi, ha⟩ := arithmetic_degree_le_four (n := n) (s := s) (by omega) (by omega) hs
  have hsQ : 0 < (s : ℚ) := by exact_mod_cast hs
  have hneg : (H n (s : ℚ)).discr < 0 := by
    rcases hn with rfl | rfl
    · rw [show 2 = 1+1 by decide, discr_H]
      norm_num [Finset.prod_range_succ]
      linarith
    · rw [show 3 = 2+1 by decide, discr_H]
      norm_num [Finset.prod_range_succ]
      have hp : 0 < (s : ℚ)^2*((s : ℚ)+1) := by positivity
      nlinarith
  have hns : ¬IsSquare (H n (s : ℚ)).discr := by
    rintro ⟨q, hq⟩
    rw [hq] at hneg
    exact (mul_self_nonneg q).not_gt hneg
  exact ⟨hi, (GaloisSign.galois_image_of_alternating_containment
    (H n (s : ℚ)) (monic_H ..) hi.separable (by simp; omega) ha).2 hns⟩

/-- Schur's quartic discriminant with its square factor made explicit. -/
theorem discr_H_four_square_factor (s : ℚ) :
    (H 4 s).discr = (96*s*(s+1))^2 * (3*s*(s+2)) := by
  rw [show 4 = 3+1 by decide, discr_H]
  norm_num [Finset.prod_range_succ]
  ring

/-- At a positive rational parameter, the square class of the quartic
discriminant is exactly that of `3*s*(s+2)`. -/
theorem discr_H_four_isSquare_iff {s : ℚ} (hs : 0 < s) :
    IsSquare (H 4 s).discr ↔ IsSquare (3*s*(s+2)) := by
  rw [discr_H_four_square_factor]
  have hne : 96*s*(s+1) ≠ 0 := by positivity
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q/(96*s*(s+1)), ?_⟩
    field_simp
    nlinarith only [hq]
  · rintro ⟨q, hq⟩
    refine ⟨(96*s*(s+1))*q, ?_⟩
    rw [hq]
    ring

/-- The quartic image is exactly the alternating group precisely for
the displayed rational square condition. -/
theorem quartic_galois_image_eq_alternating_iff {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range =
        alternatingGroup ((H 4 (s : ℚ)).rootSet ℂ) ↔
      IsSquare (3*(s : ℚ)*((s : ℚ)+2)) := by
  classical
  obtain ⟨hi, ha⟩ := arithmetic_degree_le_four (by decide : 0 < 4) (by decide) hs
  have hsq := GaloisSign.square_discr_iff_gal_le_alternating_of_splits
    (E := ℂ) (H 4 (s : ℚ)) (monic_H ..)
    hi.separable (by simp)
  rw [← discr_H_four_isSquare_iff (by exact_mod_cast hs : 0 < (s : ℚ))]
  exact ⟨fun h => hsq.mpr h.le,
    fun h => le_antisymm (hsq.mp h) ha⟩

/-- The complementary quartic square class gives exactly the full
symmetric image. -/
theorem quartic_galois_image_eq_top_of_not_isSquare {s : ℕ} (hs : 0 < s)
    (hns : ¬IsSquare (3*(s : ℚ)*((s : ℚ)+2))) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨hi, ha⟩ := arithmetic_degree_le_four (by decide : 0 < 4) (by decide) hs
  exact (GaloisSign.galois_image_of_alternating_containment
    (H 4 (s : ℚ)) (monic_H ..) hi.separable (by simp) ha).2
    (fun h => hns ((discr_H_four_isSquare_iff
      (by exact_mod_cast hs : 0 < (s : ℚ))).mp h))

/-- The actual quartic image is symmetric if and only if the indicated
rational number is not a square. -/
theorem quartic_galois_image_eq_top_iff {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range = ⊤ ↔
      ¬IsSquare (3*(s : ℚ)*((s : ℚ)+2)) := by
  classical
  constructor
  · intro htop hsq
    have he := (quartic_galois_image_eq_alternating_iff hs).mpr hsq
    have hi := (arithmetic_degree_le_four (by decide : 0 < 4) (by decide) hs).1
    have hc : 1 < Fintype.card ((H 4 (s : ℚ)).rootSet ℂ) := by
      rw [card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits _)]
      simp
    let : Nontrivial ((H 4 (s : ℚ)).rootSet ℂ) :=
      Fintype.one_lt_card_iff_nontrivial.mp hc
    have hind := alternatingGroup.index_eq_two
      (α := (H 4 (s : ℚ)).rootSet ℂ)
    rw [he.symm.trans htop, Subgroup.index_top] at hind
    omega
  · exact quartic_galois_image_eq_top_of_not_isSquare hs

/-- The exact quartic alternating condition is the Pell equation
`(s+1)^2 - 3*u^2 = 1`, expressed without natural subtraction. -/
theorem quartic_galois_image_eq_alternating_iff_pell {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range =
        alternatingGroup ((H 4 (s : ℚ)).rootSet ℂ) ↔
      ∃ u : ℕ, (s+1)^2 = 3*u^2+1 := by
  rw [quartic_galois_image_eq_alternating_iff hs]
  have hcast : 3*(s : ℚ)*((s : ℚ)+2) = ((3*s*(s+2) : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast, Rat.isSquare_natCast_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hdvd : 3 ∣ k^2 := by
      rw [pow_two, ← hk]
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 s) (s+2)
    obtain ⟨u, hu⟩ := Nat.prime_three.dvd_of_dvd_pow hdvd
    refine ⟨u, ?_⟩
    rw [hu] at hk
    nlinarith only [hk]
  · rintro ⟨u, hu⟩
    refine ⟨3*u, ?_⟩
    nlinarith only [hu]

end Laguerre
