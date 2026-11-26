import Laguerre.PacketOccupation

/-!
# The exact large-prime root packets

The coefficient valuations and the endpoint root-count theorem give the
complete norm spectrum of the actual Laguerre roots. At a node `p ∣ s+j`
with `p>n`, exactly `n-j` roots have the smaller radius and exactly `j` roots
have norm one. No factorization into local polynomials is assumed.
-/

noncomputable section
namespace Laguerre.Adelic

open Polynomial Newton

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The complete root packet at a large prime dividing a Laguerre node. -/
theorem node_root_packets (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      r^(n-j) = (p.val:ℝ)^(-((s+j).factorization p.val:ℤ)) ∧
      (∀ z ∈ (H n (s:E)).roots, v.norm p z = r ∨ v.norm p z = 1) ∧
      ((H n (s:E)).roots.filter fun z => v.norm p z = r).card = n-j ∧
      ((H n (s:E)).roots.filter fun z => v.norm p z = 1).card = j := by
  classical
  obtain ⟨r, hr, hr1, hpow, hl, hR, hl1, hR1⟩ :=
    node_newton_endpoints v p hnp hs hj hnode
  let P := H n (s:E)
  let V := v.absoluteValue p
  have hna := v.absoluteValue_nonarchimedean p
  have hm : P.Monic := monic_H _ _
  have hdeg : P.natDegree = n := natDegree_H _ _
  have hsmall : (P.roots.filter fun z => V z = r).card = n-j := by
    simpa only [Nat.sub_zero] using root_count_on_face hna hr hm hsplit hl hR
  have hunit : (P.roots.filter fun z => V z = 1).card = j := by
    have h := root_count_on_face hna (by norm_num : (0:ℝ)<1) hm hsplit hl1 hR1
    simpa only [Nat.sub_sub_self hj.le] using h
  have hlt : (P.roots.filter fun z => V z < 1).card = n-j :=
    (hl1.eq_count_lt hna (by norm_num) hm hsplit).symm
  have hle : (P.roots.filter fun z => V z ≤ 1).card = P.roots.card := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
    exact (hR1.eq_count_le hna (by norm_num) hm hsplit).symm
  have hall : ∀ z ∈ P.roots, V z ≤ 1 := by
    exact (Multiset.filter_eq_self (p := fun z => V z ≤ 1)).mp
      (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hle.ge)
  have hsub : P.roots.filter (fun z => V z = r) ≤
      P.roots.filter (fun z => V z < 1) :=
    Multiset.monotone_filter_right _ (fun z hz => hz ▸ hr1)
  have heq : P.roots.filter (fun z => V z = r) =
      P.roots.filter (fun z => V z < 1) := by
    apply Multiset.eq_of_le_of_card_le hsub
    rw [hsmall, hlt]
  refine ⟨r, hr, hr1, hpow, ?_, hsmall, hunit⟩
  intro z hz
  rcases lt_or_eq_of_le (hall z hz) with h | h
  · left
    have hz' : z ∈ P.roots.filter (fun z => V z < 1) := Multiset.mem_filter.mpr ⟨hz,h⟩
    rw [← heq] at hz'
    exact (Multiset.mem_filter.mp hz').2
  · exact Or.inr h

/-- The small packet is exactly the multiset of roots of norm below one. -/
theorem node_nonunit_root_count (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits) :
    ((H n (s:E)).roots.filter fun z => v.norm p z < 1).card = n-j := by
  obtain ⟨r, hr, hr1, hpow, hl, hR, hl1, hR1⟩ :=
    node_newton_endpoints v p hnp hs hj hnode
  exact (hl1.eq_count_lt (v.absoluteValue_nonarchimedean p) (by norm_num)
    (monic_H _ _) hsplit).symm

end Laguerre.Adelic
