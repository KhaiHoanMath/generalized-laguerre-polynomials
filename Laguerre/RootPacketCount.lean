import Laguerre.Edges
import Mathlib.Algebra.Polynomial.Splits

/-!
# Root counts from the endpoints of a Newton face

For a split monic polynomial, the left endpoint at radius `r` counts the roots
of absolute value strictly below `r`, and the right endpoint counts those of
absolute value at most `r`. All counts use the roots multiset, so repeated
roots are counted with their algebraic multiplicity. The proof uses the
endpoint addition law and the explicit endpoints of each linear factor.
-/

namespace Laguerre.Newton

open Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {r : ℝ}

private theorem linear_weight_zero (x : K) :
    weight v r (X-C x) 0 = v x := by
  simp [weight]

private theorem linear_weight_one (x : K) :
    weight v r (X-C x) 1 = r := by
  simp [weight]

private theorem linear_weight_above (x : K) {k : ℕ} (hk : 1 < k) :
    weight v r (X-C x) k = 0 := by
  simp [weight, coeff_eq_zero_of_natDegree_lt (p := X-C x) (by simpa using hk)]

private theorem linear_gaussNorm (x : K) (hr : 0 < r) :
    (X-C x).gaussNorm v r = max (v x) r := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := (X-C x).exists_eq_gaussNorm v r
    change _ = weight v r (X-C x) k at hk
    rw [hk]
    rcases k with _ | (_ | k)
    · rw [linear_weight_zero]; exact le_max_left _ _
    · rw [linear_weight_one]; exact le_max_right _ _
    · rw [linear_weight_above _ (by omega)]
      exact hr.le.trans (le_max_right _ _)
  · apply max_le
    · rw [← linear_weight_zero (v := v) (r := r) x]
      exact (X-C x).le_gaussNorm v hr.le 0
    · exact (linear_weight_one (v := v) (r := r) x).symm.le.trans
        ((X-C x).le_gaussNorm v hr.le 1)

/-- The left endpoint of a linear factor distinguishes `v x < r`. -/
theorem left_endpoint_linear (x : K) (hr : 0 < r) :
    Endpoint v r false (X-C x) (if v x < r then 1 else 0) := by
  split_ifs with hx
  · have he : (X-C x).gaussNorm v r = r :=
      (linear_gaussNorm x hr).trans (max_eq_right hx.le)
    refine ⟨(linear_weight_one x).trans he.symm, ?_⟩
    intro k hk
    change k < 1 at hk
    rw [show k=0 by omega, linear_weight_zero, he]
    exact hx
  · have he : (X-C x).gaussNorm v r = v x :=
      (linear_gaussNorm x hr).trans (max_eq_left (le_of_not_gt hx))
    refine ⟨(linear_weight_zero x).trans he.symm, ?_⟩
    intro k hk
    change k < 0 at hk
    omega

/-- The right endpoint of a linear factor distinguishes `v x ≤ r`. -/
theorem right_endpoint_linear (x : K) (hr : 0 < r) :
    Endpoint v r true (X-C x) (if v x ≤ r then 1 else 0) := by
  split_ifs with hx
  · have he : (X-C x).gaussNorm v r = r :=
      (linear_gaussNorm x hr).trans (max_eq_right hx)
    refine ⟨(linear_weight_one x).trans he.symm, ?_⟩
    intro k hk
    change 1 < k at hk
    rw [linear_weight_above _ hk, he]
    exact hr
  · have hx' : r < v x := lt_of_not_ge hx
    have he : (X-C x).gaussNorm v r = v x :=
      (linear_gaussNorm x hr).trans (max_eq_left hx'.le)
    refine ⟨(linear_weight_zero x).trans he.symm, ?_⟩
    intro k hk
    change 0 < k at hk
    rw [he]
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with hk | hk
    · rw [← hk, linear_weight_one]; exact hx'
    · rw [linear_weight_above _ hk]; exact hr.trans hx'

private theorem endpoint_multiset_product (hna : IsNonarchimedean v) (hr : 0 < r)
    (right : Bool) (S : Multiset K) :
    Endpoint v r right ((S.map fun x => X-C x).prod)
      ((S.filter fun x => if right then v x ≤ r else v x < r).card) := by
  classical
  let f (T : Multiset K) := (T.map fun x => X-C x).prod
  have mon (T : Multiset K) : (f T).Monic :=
    monic_multiset_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  change Endpoint v r right (f S) _
  induction S using Multiset.induction with
  | empty =>
    obtain ⟨i, hi⟩ := exists_endpoint v hr right (f 0) (mon _).ne_zero
    have hi0 := hi.le_natDegree hr (mon _).ne_zero
    have hi' : i = 0 := by simpa [f] using hi0
    simpa [hi'] using hi
  | cons x S ih =>
    have hlin : Endpoint v r right (X-C x)
        (if (if right then v x ≤ r else v x < r) then 1 else 0) := by
      cases right
      · exact left_endpoint_linear x hr
      · exact right_endpoint_linear x hr
    have hp := hlin.mul hna hr (X_sub_C_ne_zero x) (mon _).ne_zero ih
    by_cases hx : if right then v x ≤ r else v x < r
    · simpa [f, Multiset.filter_cons_of_pos _ hx, hx, Nat.add_comm] using hp
    · simpa [f, Multiset.filter_cons_of_neg _ hx, hx] using hp

/-- The left endpoint counts roots strictly inside the circle. -/
theorem left_endpoint_root_count (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) :
    Endpoint v r false P ((P.roots.filter fun x => v x < r).card) := by
  have h := endpoint_multiset_product hna hr false P.roots
  rw [← hs.eq_prod_roots_of_monic hm] at h
  exact h

/-- The right endpoint counts roots in the closed circle. -/
theorem right_endpoint_root_count (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) :
    Endpoint v r true P ((P.roots.filter fun x => v x ≤ r).card) := by
  have h := endpoint_multiset_product hna hr true P.roots
  rw [← hs.eq_prod_roots_of_monic hm] at h
  exact h

theorem Endpoint.eq_count_lt (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) {i : ℕ}
    (hi : Endpoint v r false P i) : i = (P.roots.filter fun x => v x < r).card :=
  hi.unique (left_endpoint_root_count hna hr hm hs)

theorem Endpoint.eq_count_le (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) {i : ℕ}
    (hi : Endpoint v r true P i) : i = (P.roots.filter fun x => v x ≤ r).card :=
  hi.unique (right_endpoint_root_count hna hr hm hs)

/-- The length of a Newton face is exactly the multiplicity of its root radius. -/
theorem root_count_on_face (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) {i j : ℕ}
    (hi : Endpoint v r false P i) (hj : Endpoint v r true P j) :
    (P.roots.filter fun x => v x = r).card = j-i := by
  classical
  rw [hi.eq_count_lt hna hr hm hs, hj.eq_count_le hna hr hm hs]
  have hcount (S : Multiset K) :
      (S.filter fun x => v x < r).card + (S.filter fun x => v x = r).card =
        (S.filter fun x => v x ≤ r).card := by
    induction S using Multiset.induction with
    | empty => simp
    | cons x S ih =>
      rcases lt_trichotomy (v x) r with hx | hx | hx
      · simp only [Multiset.filter_cons, if_pos hx, if_pos hx.le, if_neg hx.ne,
          Multiset.card_add, Multiset.card_singleton, zero_add]
        omega
      · simp only [Multiset.filter_cons, if_pos hx, if_pos hx.le,
          if_neg (not_lt_of_ge hx.ge), Multiset.card_add, Multiset.card_singleton,
          zero_add]
        omega
      · simp only [Multiset.filter_cons, if_neg (not_lt_of_ge hx.le),
          if_neg (not_le_of_gt hx), if_neg hx.ne', zero_add]
        exact ih
  have hc := hcount P.roots
  omega

end Laguerre.Newton
