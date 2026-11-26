import Laguerre.NegativeIntervalRealCount

/-!
# Exact real and nonreal root counts between crossings

The positive and negative real-root counts determine the total real count.
Complex conjugation then gives the exact number of roots in each open
half-plane, with all counts including multiplicities.
-/

namespace Laguerre
open Polynomial Complex Filter Set
open scoped Topology

/-- Between consecutive negative integral parameters, the exact total
number of real roots is the positive count plus the parity remainder.
The regularity of these intervals makes all counted roots distinct. -/
theorem real_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ) < s) (hhi : s < 1-(m:ℝ)) :
    (H n s).roots.card = m + (n-m)%2 := by
  have hreg := isRegularRootParameter_of_negative_interval n m hlo hhi
  have hzero : ∀ x ∈ (H n s).roots, x ≠ 0 := by
    intro x hx he
    subst x
    have hz : (H n (s:ℂ)).IsRoot 0 := by
      have h := ((Polynomial.mem_roots (monic_H n s).ne_zero).mp hx).map (f := Complex.ofRealHom)
      simpa using h
    exact root_ne_zero_of_regular_parameter hreg hz rfl
  have hsplit : (H n s).roots.card =
      (H n s).roots.countP (0 < ·) + (H n s).roots.countP (· < 0) := by
    rw [Multiset.card_eq_countP_add_countP (p := (0 < ·))]
    congr 1
    apply Multiset.countP_congr rfl
    intro x hx
    apply propext
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hzero x hx),
      fun h => not_lt.mpr h.le⟩
  rw [hsplit,positive_root_count_eq_negative_interval hm hlo hhi,
    negative_root_count_eq_negative_interval hm hlo hhi]

/-- Exactly half of the remaining even number of roots lie in the upper
half-plane. Each is the upper member of one nonreal conjugate pair. -/
theorem upper_half_plane_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ) < s) (hhi : s < 1-(m:ℝ)) :
    (H n (s:ℂ)).roots.countP (fun z => 0 < z.im) = (n-m)/2 := by
  have hpair := complex_roots_card_eq_real_add_twice (H n s)
  have hcard : (H n (s:ℂ)).roots.card = n := by
    simpa only [natDegree_H] using (IsAlgClosed.splits (H n (s:ℂ))).natDegree_eq_card_roots.symm
  simp only [map_H,Complex.ofRealHom_eq_coe,hcard,
    real_root_count_eq_negative_interval hm hlo hhi] at hpair
  omega

/-- Extending coefficients from the reals to the complexes preserves the
count of roots on the real axis, with multiplicity. -/
theorem complex_real_root_count_eq_real_roots (P : ℝ[X]) :
    (P.map Complex.ofRealHom).roots.countP (fun z => z.im = 0) = P.roots.card := by
  classical
  have hrange (z : ℂ) : z ∈ Complex.ofRealHom.range ↔ z.im = 0 := by
    constructor
    · rintro ⟨r,rfl⟩
      simp
    · intro hz
      refine ⟨z.re,?_⟩
      apply Complex.ext <;> simp [hz]
  rw [Multiset.countP_eq_card_filter]
  have heq : (P.map Complex.ofRealHom).roots.filter (fun z => z.im = 0) =
      P.roots.map Complex.ofRealHom := by
    simpa only [← hrange] using
      Polynomial.filter_roots_map_range_eq_map_roots Complex.ofReal_injective P
  rw [heq,Multiset.card_map]

/-- The exact number of nonreal roots is twice the conjugate-pair count. -/
theorem nonreal_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ) < s) (hhi : s < 1-(m:ℝ)) :
    (H n (s:ℂ)).roots.countP (fun z => z.im ≠ 0) = 2*((n-m)/2) := by
  have hreal := complex_real_root_count_eq_real_roots (H n s)
  simp only [map_H,Complex.ofRealHom_eq_coe,
    real_root_count_eq_negative_interval hm hlo hhi] at hreal
  have hcard : (H n (s:ℂ)).roots.card = n := by
    simpa only [natDegree_H] using (IsAlgClosed.splits (H n (s:ℂ))).natDegree_eq_card_roots.symm
  have hsplit := Multiset.card_eq_countP_add_countP (p := fun z : ℂ => z.im=0)
    (H n (s:ℂ)).roots
  rw [hcard,hreal] at hsplit
  change n = m+(n-m)%2 + (H n (s:ℂ)).roots.countP (fun z => z.im ≠ 0) at hsplit
  omega

/-- The lower members of the nonreal conjugate pairs have the same exact
count as the upper members. -/
theorem lower_half_plane_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ) < s) (hhi : s < 1-(m:ℝ)) :
    (H n (s:ℂ)).roots.countP (fun z => z.im < 0) = (n-m)/2 := by
  classical
  let C := (H n (s:ℂ)).roots
  have hconj : C.map (starRingEnd ℂ) = C := by
    dsimp [C]
    rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,map_H,Complex.conj_ofReal]
  have he : C.countP (fun z => 0 < z.im) = C.countP (fun z => z.im < 0) := by
    calc
      _ = (C.map (starRingEnd ℂ)).countP (fun z => 0 < z.im) := by rw [hconj]
      _ = _ := by simp only [Multiset.countP_map,← Multiset.countP_eq_card_filter,
          Complex.conj_im,neg_pos]
  rw [← he]
  exact upper_half_plane_root_count_eq_negative_interval hm hlo hhi

end Laguerre
