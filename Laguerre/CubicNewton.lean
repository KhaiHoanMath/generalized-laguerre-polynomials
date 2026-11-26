import Laguerre.NewtonIndex
import Laguerre.PrimeSquare

/-!
# The no-square Newton side and Galois order

When no parameter node is divisible by `p²`, the coefficient heights
have a side of slope `-1/p`. If `p ≤ n < p²`, that side is nontrivial.
A root on this side has valuation denominator `p`, so `p` divides the
order of the actual global Galois group. This supplies the Newton input
for the cubic parameter range, without an irreducibility assumption.
-/

namespace Laguerre.Newton

open Polynomial

private theorem no_square_nat_norm (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : a ≠ 0) :
    ‖(a : PadicAlgCl p)‖ = ((p : ℝ)⁻¹)^a.factorization p := by
  have hc : (a : PadicAlgCl p) = ((a : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [hc, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),
    Padic.valuation_natCast, Nat.factorization_def _ hp.out, zpow_neg, zpow_natCast,
    ← inv_pow]

/-- A prime in the two-digit coefficient range divides the Galois order
whenever the parameter interval contains no multiple of its square. -/
theorem no_square_prime_dvd_galois_order {n s p : ℕ} (hp : p.Prime)
    (hpn : p ≤ n) (hnp : n < p^2) (hs : 0 < s)
    (hsq : ∀ j < n, ¬p^2 ∣ s+j) : p ∣ Nat.card (H n (s : ℚ)).Gal := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hsq' : ∀ j < n, ¬p^2 ∣ s+j+1 := by
    intro j hj
    simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using hsq j hj
  let : Fact p.Prime := ⟨hp⟩
  let K := PadicAlgCl p
  let v := NormedField.toAbsoluteValue K
  let P := H n ((s+1 : ℕ) : K)
  let c : ℝ := (p : ℝ)⁻¹
  let r : ℝ := c^(p : ℝ)⁻¹
  let a := squareSideStart s n p
  let m := p*(n/p)+a
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hr1 : r < 1 := Real.rpow_lt_one hc.le hc1 (by positivity)
  have hrp : r^p = c := Real.rpow_inv_natCast_pow hc.le hp.ne_zero
  have hpos : 0 < r^m := pow_pos hr m
  have ha : a ≤ n%p := squareSideStart_le_remainder s n hp.pos
  have ha' : a < p := ha.trans_lt (Nat.mod_lt _ hp.pos)
  have hn := Nat.mod_add_div n p
  have wtn (j : ℕ) (hj : j ≤ n) :
      weight v r P j = r^(p*((H n (s+1)).coeff j).factorization p+j) := by
    let b := (H n (s+1)).coeff j
    have hposb : 0 < b := by
      change 0 < (H n (s+1)).coeff j
      rw [coeff_H, Nat.cast_id]
      apply Nat.mul_pos (Nat.choose_pos hj)
      induction n-j with
      | zero => simp
      | succ k ih => rw [rising_succ, Nat.cast_id]; exact Nat.mul_pos ih (by omega)
    have hb : P.coeff j = (b : K) := by
      have he := congrArg (fun q => q.coeff j) (map_H (Nat.castRingHom K) n (s+1))
      simp only [coeff_map] at he
      exact he.symm
    rw [weight, hb]
    change ‖(b : K)‖*r^j = r^(p*b.factorization p+j)
    rw [no_square_nat_norm p hposb.ne']
    change c^b.factorization p*r^j = r^(p*b.factorization p+j)
    rw [← hrp, ← pow_mul, pow_add]
  have hsides (j : ℕ) : weight v r P j ≤ r^m ∧
      (weight v r P j = r^m ↔ j ≤ n ∧ j%p = a) := by
    by_cases hj : j ≤ n
    · obtain ⟨hg, he⟩ := square_side_minimum hp hnp s hsq' hj
      rw [wtn j hj]
      exact ⟨(pow_right_strictAnti₀ hr hr1).antitone hg, by
        rw [and_iff_right hj, (pow_right_strictAnti₀ hr hr1).injective.eq_iff]
        exact he⟩
    · have hz : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt
        (by simpa [P] using lt_of_not_ge hj)
      simp only [weight, hz, map_zero, zero_mul, hj, false_and, iff_false]
      exact ⟨hpos.le, hpos.ne⟩
  have ha_eq : weight v r P a = r^m :=
    (hsides a).2.mpr ⟨by omega, Nat.mod_eq_of_lt ha'⟩
  have hb_eq : weight v r P (a+p*(n/p)) = r^m :=
    (hsides _).2.mpr ⟨by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt ha']⟩
  have hnorm : P.gaussNorm v r = r^m := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm v r
      rw [hi]
      exact (hsides i).1
    · rw [← ha_eq]
      exact P.le_gaussNorm v hr.le a
  have hleft : Endpoint v r false P a := by
    refine ⟨ha_eq.trans hnorm.symm, ?_⟩
    intro k hk
    change k < a at hk
    rw [hnorm]
    refine lt_of_le_of_ne (hsides k).1 (fun he => ?_)
    have ht := (hsides k).2.mp he
    have hb := residue_width_bounds ht.1 ht.2
    omega
  have hright : Endpoint v r true P (a+p*(n/p)) := by
    refine ⟨hb_eq.trans hnorm.symm, ?_⟩
    intro k hk
    change a+p*(n/p) < k at hk
    rw [hnorm]
    refine lt_of_le_of_ne (hsides k).1 (fun he => ?_)
    have ht := (hsides k).2.mp he
    have hb := residue_width_bounds ht.1 ht.2
    omega
  have hwidth : 0 < p*(n/p) := Nat.mul_pos hp.pos (Nat.div_pos hpn hp.pos)
  obtain ⟨x, hx, habs⟩ := root_of_face (PadicAlgCl.isNonarchimedean p) hr
    (monic_H _ _) (IsAlgClosed.splits P) (by omega : a ≠ a+p*(n/p)) hleft hright
  have hP : (H n ((s+1 : ℕ) : ℚ)).Separable := by
    apply (nodup_aroots_iff_of_splits (K := ℂ) (monic_H _ _).ne_zero (IsAlgClosed.splits _)).mp
    simpa [aroots_def] using nodup_roots_H n ((s+1 : ℕ) : ℝ) (by positivity)
  have hx' : aeval x ((H n ((s+1 : ℕ) : ℚ)).map (algebraMap ℚ ℚ_[p])) = 0 := by
    rw [← eval_map_algebraMap]
    simpa only [map_H, map_natCast] using ((mem_roots (monic_H _ _).ne_zero).mp hx).eq_zero
  have hpow : ‖x‖^p = (p : ℝ)^(-(1 : ℕ) : ℤ) := by
    change v x ^ p = _
    rw [habs, hrp]
    simp [c]
  simpa using padic_root_denominator hP hx' hp.pos hpow

/-- The upper-half prime window specializes the two-digit theorem and
is the form used by the cubic-range prime selection argument. -/
theorem upper_half_no_square_prime_dvd_galois_order {n s p : ℕ} (hp : p.Prime)
    (hlarge : n < 2*p) (hpn : p < n) (hs : 0 < s)
    (hsq : ∀ j < n, ¬p^2 ∣ s+j) : p ∣ Nat.card (H n (s : ℚ)).Gal := by
  apply no_square_prime_dvd_galois_order hp hpn.le _ hs hsq
  have hm := Nat.mul_le_mul_right p hp.two_le
  rw [pow_two]
  omega

end Laguerre.Newton
