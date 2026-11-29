import Laguerre.Discriminant
import Laguerre.GaloisSign
import Laguerre.EnergyProjectors
import Laguerre.Uniformity

/-!
# Exact Galois groups from the discriminant sign

Schur's product has positive nonsign factors at every positive rational
parameter. In degrees congruent to two or three modulo four, its sign is
negative, so the discriminant is not a rational square. Consequently any
proved alternating-containment theorem gives the full symmetric action in
those degrees. All group conclusions concern the actual complex root set.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The triangular exponent is odd in the two negative-sign degree classes. -/
theorem odd_triangular_of_mod_four {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) :
    Odd (n*(n-1)/2) := by
  rcases hn with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 4*k+2 := ⟨n/4, by omega⟩
    rw [show 4*k+2-1 = 4*k+1 by omega]
    rw [show (4*k+2)*(4*k+1) = 2*((2*k+1)*(4*k+1)) by ring]
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Odd.mul ⟨k, by omega⟩ ⟨2*k, by omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 4*k+3 := ⟨n/4, by omega⟩
    rw [show 4*k+3-1 = 4*k+2 by omega]
    rw [show (4*k+3)*(4*k+2) = 2*((4*k+3)*(2*k+1)) by ring]
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Odd.mul ⟨2*k+1, by omega⟩ ⟨k, by omega⟩

/-- Schur's discriminant has the triangular sign at a positive rational parameter. -/
theorem discr_H_neg_of_odd_triangular {n : ℕ} {s : ℚ} (hs : 0 < s)
    (hn : Odd (n*(n-1)/2)) : (H n s).discr < 0 := by
  cases n with
  | zero => simp at hn
  | succ m =>
    have hsign : (-1 : ℚ)^((m+1)*m/2) = -1 := by
      apply Odd.neg_one_pow
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hn
    rw [discr_H, hsign]
    have hfirst : (0 : ℚ) < ∏ j ∈ range (m+1), (j+1 : ℚ)^(j+1) :=
      Finset.prod_pos (fun _ _ => by positivity)
    have hsecond : (0 : ℚ) < ∏ i ∈ range m, (s+i)^(m-i) :=
      Finset.prod_pos (fun _ _ => by positivity)
    nlinarith [mul_pos hfirst hsecond]

/-- A positive rational parameter gives negative discriminant in degrees two or three modulo four. -/
theorem discr_H_neg_of_mod_four {n : ℕ} {s : ℚ} (hs : 0 < s)
    (hn : n % 4 = 2 ∨ n % 4 = 3) : (H n s).discr < 0 :=
  discr_H_neg_of_odd_triangular hs (odd_triangular_of_mod_four hn)

/-- The negative discriminant cannot be a square in the rational base field. -/
theorem discr_H_not_isSquare_of_mod_four {n : ℕ} {s : ℚ} (hs : 0 < s)
    (hn : n % 4 = 2 ∨ n % 4 = 3) : ¬IsSquare (H n s).discr := by
  rintro ⟨q, hq⟩
  have hneg := discr_H_neg_of_mod_four hs hn
  rw [hq] at hneg
  exact (mul_self_nonneg q).not_gt hneg

/-- The actual Laguerre Galois image is determined by the discriminant square class once alternating containment is known. -/
theorem galois_image_dichotomy_of_containsAlternating {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (ha : ContainsAlternating (H n (s : ℚ))) :
    (IsSquare (H n (s : ℚ)).discr →
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range =
        alternatingGroup ((H n (s : ℚ)).rootSet ℂ)) ∧
    (¬IsSquare (H n (s : ℚ)).discr →
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤) := by
  classical
  exact GaloisSign.galois_image_of_alternating_containment _
    (monic_H ..) (Adelic.laguerre_separable n hs) (by simpa using hn) ha

/-- In degrees two or three modulo four, alternating containment upgrades to the full symmetric action without an additional arithmetic hypothesis. -/
theorem galois_image_eq_top_of_mod_four {n s : ℕ} (hs : 0 < s)
    (hn : n % 4 = 2 ∨ n % 4 = 3)
    (ha : ContainsAlternating (H n (s : ℚ))) :
    (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  classical
  exact (galois_image_dichotomy_of_containsAlternating (by omega) hs ha).2
    (discr_H_not_isSquare_of_mod_four (by exact_mod_cast hs) hn)

end Laguerre
