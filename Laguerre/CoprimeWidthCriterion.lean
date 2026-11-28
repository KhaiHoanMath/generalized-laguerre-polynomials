import Laguerre.BlockSubpower
import Laguerre.CoprimeInertiaPackets

/-!
# From many coprime packet widths to double transitivity

Maximal-valuation deletion proves that a sufficiently numerous collection
of node labels contains a prime greater than the degree. If every selected
width is coprime to every possible positive valuation, the actual inertia
packet is transitive. This module isolates the finite arithmetic criterion
used by the subsequent counting arguments.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Finset
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A set of proper positive widths carries a rough-prime node whenever
its logarithmic mass exceeds the exact smooth-part deletion budget. -/
theorem exists_rough_node_of_width_card_mass {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (W : Finset ℕ)
    (hW : ∀ w ∈ W, 0 < w ∧ w ≤ n)
    (hmass : (n : ℝ)*Real.log n <
      ((W.card : ℝ)-n.primeCounting)*Real.log s) :
    ∃ w ∈ W, ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ s+(n-w) := by
  let I := W.image (n-·)
  have hI : I ⊆ range n := by
    intro j hj
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := hW w hw; omega)
  have hcard : I.card = W.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have := (hW a ha).2
    have := (hW b hb).2
    dsimp only at he
    omega
  obtain ⟨J, hJI, hdel, hdiv⟩ := exists_smooth_node_deletion I n.primesLE hI
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hdelR : (W.card : ℝ)-n.primeCounting ≤ J.card := by
    rw [hcard, Nat.primesLE_card_eq_primeCounting] at hdel
    have hh : (W.card : ℝ) ≤ (J.card : ℝ)+n.primeCounting := by exact_mod_cast hdel
    linarith
  have hlog : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have hmassJ := mul_le_mul_of_nonneg_right hdelR hlog
  have hrough := rough_node_log_mass_of_deletion hn hs J hdiv
  have hpos : 0 < ∑ j ∈ J, roughNodeLog n (s+j) := by linarith
  obtain ⟨j, hj, hjpos⟩ := exists_lt_of_sum_lt
    (f := fun _ => (0 : ℝ)) (by simpa only [sum_const_zero] using hpos)
  unfold roughNodeLog at hjpos
  obtain ⟨p, hp, _⟩ := exists_lt_of_sum_lt
    (f := fun _ => (0 : ℝ)) (by simpa only [sum_const_zero] using hjpos)
  obtain ⟨hpf, hnp⟩ := mem_filter.mp hp
  obtain ⟨w, hw, hjw⟩ := mem_image.mp (hJI hj)
  refine ⟨w, hw, p, Nat.prime_of_mem_primeFactors hpf, hnp, ?_⟩
  rw [hjw]
  exact Nat.dvd_of_mem_primeFactors hpf

/-- A primitive actual action is doubly transitive once there are enough
proper widths that avoid every possible positive large-prime valuation. -/
theorem two_pretransitive_of_many_coprime_widths {n s E : ℕ}
    (hn : 1 < n) (hs : 0 < s) (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    (W : Finset ℕ) (hW : ∀ w ∈ W, 2 ≤ w ∧ w < n)
    (hheight : Real.log ((s : ℝ)+n)/Real.log n ≤ E)
    (hcop : ∀ w ∈ W, ∀ e : ℕ, 0 < e → e ≤ E → Nat.Coprime w e)
    (hmass : (n : ℝ)*Real.log n <
      ((W.card : ℝ)-n.primeCounting)*Real.log s) :
    IsMultiplyPretransitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) 2 := by
  obtain ⟨w, hw, p, hp, hnp, hnode⟩ := exists_rough_node_of_width_card_mass
    (by omega) hs W (fun w hw => ⟨by have := (hW w hw).1; omega, (hW w hw).2.le⟩) hmass
  have hw2 := (hW w hw).1
  have hwn := (hW w hw).2
  have hj : n-w < n := by omega
  have hepos := hp.factorization_pos_of_dvd (by omega : s+(n-w) ≠ 0) hnode
  have hele : (s+(n-w)).factorization p ≤ E := by
    have h := (large_prime_exponent_lt hn hs hj hnp).trans_le hheight
    exact_mod_cast h.le
  apply two_pretransitive_of_coprime_node hf hprim hp hnp hs hj hnode
  · rw [Nat.sub_sub_self hwn.le]
    exact hcop w hw _ hepos hele
  · omega
  · omega

end Laguerre
