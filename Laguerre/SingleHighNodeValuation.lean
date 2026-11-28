import Laguerre.PrimeSquare

/-!
# Exact coefficient valuations with one higher-order node

The no-square coefficient formula admits an exact correction when just
one node is allowed to have valuation greater than one. This isolates
the factorial background that prevents the large-prime single-packet
argument from being applied unchanged at primes below the degree.
-/

namespace Laguerre
open Finset Polynomial

private theorem rising_nat_pos_high (s k : ℕ) : 0 < rising (s+1) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ]; positivity

/-- Counting prime multiples in a rising factorial, with the excess
valuation of a single distinguished node retained exactly. -/
theorem rising_factorization_single_high_node {p : ℕ} (hp : p.Prime)
    (s j : ℕ) (hnode : p ∣ s+j+1) (k : ℕ)
    (hsq : ∀ i < k, i ≠ j → ¬p^2 ∣ s+i+1) :
    (rising (s+1) k).factorization p + s/p =
      (s+k)/p + if j<k then (s+j+1).factorization p-1 else 0 := by
  have he : 1 ≤ (s+j+1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hnode)
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun i hi hne => hsq i (by omega) hne)
    rw [rising_succ, Nat.factorization_mul (rising_nat_pos_high s k).ne' (by omega),
      Finsupp.add_apply]
    have heq : s+1+k=s+k+1 := by omega
    change _ + (s+1+k).factorization p + s/p =
      (s+k+1)/p + if j<k+1 then (s+j+1).factorization p-1 else 0
    rw [heq]
    by_cases hkj : k=j
    · subst k
      rw [Nat.succ_div_of_dvd hnode]
      simp only [lt_self_iff_false,if_false,add_zero] at hk
      simp only [Nat.lt_add_one,if_true]
      omega
    · by_cases hd : p ∣ s+k+1
      · have hl : 1 ≤ (s+k+1).factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hd)
        have hu : ¬2 ≤ (s+k+1).factorization p := fun h =>
          hsq k (by omega) hkj ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
        rw [Nat.succ_div_of_dvd hd]
        have hcond : j<k+1 ↔ j<k := by omega
        simp only [hcond]
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.succ_div_of_not_dvd hd]
        have hcond : j<k+1 ↔ j<k := by omega
        simp only [hcond]
        omega

/-- The coefficient valuation is the two-digit no-square formula plus
the exact excess valuation on the side containing the high node. -/
theorem coeff_factorization_single_high_node {p n : ℕ}
    (hp : p.Prime) (hnp : n < p^2) (s j : ℕ)
    (hnode : p ∣ s+j+1)
    (hsq : ∀ i<n, i≠j → ¬p^2 ∣ s+i+1)
    {k : ℕ} (hk : k≤n) :
    ((H n (s+1)).coeff k).factorization p+s/p =
      (s+(n-k))/p + (if n%p<k%p then 1 else 0) +
        (if j<n-k then (s+j+1).factorization p-1 else 0) := by
  rw [coeff_H,Nat.cast_id,Nat.factorization_mul (Nat.choose_pos hk).ne'
    (rising_nat_pos_high s (n-k)).ne',Finsupp.add_apply,
    choose_factorization_two_digits hp hnp hk]
  have h := rising_factorization_single_high_node hp s j hnode (n-k)
    (fun i hi hne => hsq i (by omega) hne)
  omega

/-- A square modulus longer than the whole node interval can divide
at most one node in that interval. -/
theorem node_square_unique {p n s i j : ℕ} (hnp : n<p^2)
    (hi : i<n) (hj : j<n) (hpi : p^2∣s+i+1) (hpj : p^2∣s+j+1) : i=j := by
  wlog hij : i≤j
  · exact (this hnp hj hi hpj hpi (by omega)).symm
  have hd : p^2 ∣ j-i := by
    have h := Nat.dvd_sub hpj hpi
    simpa only [show s+j+1-(s+i+1)=j-i by omega] using h
  by_contra hne
  have hpos : 0<j-i := by omega
  have hle := Nat.le_of_dvd hpos hd
  omega

/-- Once a square-divisible node is given in the two-digit range,
the uniqueness hypothesis in the exact formula is automatic. -/
theorem coeff_factorization_at_high_node {p n : ℕ}
    (hp : p.Prime) (hnp : n<p^2) (s j : ℕ) (hj : j<n)
    (hnode : p^2 ∣ s+j+1) {k : ℕ} (hk : k≤n) :
    ((H n (s+1)).coeff k).factorization p+s/p =
      (s+(n-k))/p + (if n%p<k%p then 1 else 0) +
        (if j<n-k then (s+j+1).factorization p-1 else 0) := by
  apply coeff_factorization_single_high_node hp hnp s j
    ((dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hnode) _ hk
  intro i hi hne hsq
  exact hne (node_square_unique hnp hi hj hsq hnode)

end Laguerre
