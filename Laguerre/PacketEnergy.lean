import Laguerre.LaguerreRootPackets
import Laguerre.LaguerreEnergy
import Laguerre.FareyOccupation

/-!
# Exact finite-place energy of a large-prime packet

The coefficient and root-count calculations identify the two valuation
levels. The proved separation estimate makes the off-diagonal height the
minimum of those levels. This realizes the packet energy formula for the
same finite-place norms used in the global product formula.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial Finset Energy
open scoped Classical

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The roots in the nonunit packet at a chosen finite place. -/
def nodePacket (v : PrimeNorms E) (p : Nat.Primes) (n s : ℕ) :
    Finset ((H n (s:ℚ)).rootSet E) := by
  classical
  exact univ.filter (fun a => v.norm p a.val < 1)

@[simp] theorem mem_nodePacket (v : PrimeNorms E) (p : Nat.Primes) (n s : ℕ)
    (a : (H n (s:ℚ)).rootSet E) :
    a ∈ nodePacket v p n s ↔ v.norm p a.val < 1 := by
  classical
  simp [nodePacket]

/-- Passing from root multiplicities to the actual root-set packet. -/
theorem nodePacket_card (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits) :
    (nodePacket v p n s).card = n-j := by
  classical
  have hsep : (H n (s:ℚ)).Separable := by
    apply (nodup_aroots_iff_of_splits (K := ℂ) (monic_H _ _).ne_zero
      (IsAlgClosed.splits _)).mp
    simpa [aroots_def] using nodup_roots_H n (s:ℝ) (by exact_mod_cast hs)
  have hnodup : (H n (s:E)).roots.Nodup := by
    have h : ((H n (s:ℚ)).map (algebraMap ℚ E)).Separable := hsep.map
    simpa only [map_H,map_natCast] using Polynomial.nodup_roots h
  have himage : (nodePacket v p n s).image Subtype.val =
      ((H n (s:E)).roots.filter (fun z => v.norm p z < 1)).toFinset := by
    ext z
    simp only [Finset.mem_image,mem_nodePacket,Multiset.mem_toFinset,Multiset.mem_filter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨?_,ha⟩
      have h := a.property
      simpa only [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def,map_H,map_natCast] using h
    · rintro ⟨hz,hzn⟩
      have hz' : z ∈ (H n (s:ℚ)).rootSet E := by
        simpa only [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def,map_H,map_natCast] using hz
      exact ⟨⟨z,hz'⟩,hzn,rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,himage,
    Multiset.toFinset_card_of_nodup (hnodup.filter _)]
  exact node_nonunit_root_count v p hnp hs hj hnode hsplit

private theorem root_nonzero {n s : ℕ} (hs : 0 < s)
    (a : (H n (s:ℚ)).rootSet E) : a.val ≠ 0 := by
  intro h
  have he := Polynomial.aeval_eq_zero_of_mem_rootSet a.property
  rw [h,← Polynomial.coeff_zero_eq_aeval_zero',map_eq_zero] at he
  exact laguerre_constant_ne_zero n hs he

/-- Above the degree, the separation allowance vanishes and every root
difference has exactly the smaller of the two root valuations. -/
theorem large_prime_difference_height (v : PrimeNorms E) (p : Nat.Primes)
    {n s : ℕ} (hs : 0 < s) (hpn : n < p.val)
    (a b : (H n (s:ℚ)).rootSet E) (hne : a ≠ b) :
    valHeight (v.place p) (a.val-b.val) =
      min (valHeight (v.place p) a.val) (valHeight (v.place p) b.val) := by
  have ha := root_nonzero hs a
  have hb := root_nonzero hs b
  have hab : a.val-b.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  have hlo := (v.place p).map_sub a.val b.val
  rw [← coe_valHeight (v.place p) ha,← coe_valHeight (v.place p) hb,
    ← coe_valHeight (v.place p) hab,← WithTop.coe_min,WithTop.coe_le_coe] at hlo
  apply le_antisymm _ hlo
  have h₁ := padic_rootSet_separation v p hs a b hne
  have h₂ := padic_rootSet_separation v p hs b a hne.symm
  have hswap : valHeight (v.place p) (b.val-a.val) =
      valHeight (v.place p) (a.val-b.val) :=
    congrArg (fun z : WithTop ℝ => z.untopD 0) ((v.place p).map_sub_swap b.val a.val)
  simp only [separationAllowance,if_neg (not_le_of_gt hpn),add_zero] at h₁ h₂
  rw [hswap] at h₂
  exact le_min h₁ h₂

/-- Converting a root radius into its normalized additive valuation. -/
theorem height_of_packet_norm (v : PrimeNorms E) (p : Nat.Primes)
    {a : E} {r : ℝ} {N e : ℕ} (hN : 0 < N) (hr : 0 < r)
    (ha : v.norm p a = r) (hpow : r^N = (p.val:ℝ)^(-(e:ℤ))) :
    valHeight (v.place p) a = (e:ℝ)/N := by
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ha
    linarith
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hlp : 0 < Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have heq := congrArg Real.log hpow
  rw [Real.log_pow,Real.log_zpow] at heq
  push_cast at heq
  rw [PrimeNorms.place,logValuation_height ha0,ha]
  apply (div_eq_div_iff hlp.ne' hN'.ne').mpr
  linarith

theorem height_of_norm_one (v : PrimeNorms E) (p : Nat.Primes)
    {a : E} (ha : v.norm p a = 1) : valHeight (v.place p) a = 0 := by
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  rw [PrimeNorms.place,logValuation_height ha0,ha,Real.log_one,neg_zero,zero_div]

/-- The roots at a large-prime node have exactly the two stated heights. -/
theorem node_root_height (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    (a : (H n (s:ℚ)).rootSet E) :
    valHeight (v.place p) a.val =
      if a ∈ nodePacket v p n s then ((s+j).factorization p.val:ℝ)/(n-j:ℕ) else 0 := by
  classical
  obtain ⟨r,hr,hr1,hpow,hroots,_,_⟩ := node_root_packets v p hnp hs hj hnode hsplit
  have ha : a.val ∈ (H n (s:E)).roots := by
    have h := a.property
    simpa only [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def,map_H,map_natCast] using h
  rcases hroots a.val ha with h | h
  · have hm : a ∈ nodePacket v p n s := (mem_nodePacket v p n s a).mpr (by rwa [h])
    rw [if_pos hm]
    exact height_of_packet_norm v p (Nat.sub_pos_of_lt hj) hr h hpow
  · have hm : a ∉ nodePacket v p n s := by simp [h]
    rw [if_neg hm]
    exact height_of_norm_one v p h

/-- The local height matrix is constant on the packet square and zero
elsewhere. This includes its diagonal stopping heights. -/
theorem node_localHeights (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    (a b : (H n (s:ℚ)).rootSet E) :
    localHeights (v.place p) (fun z : (H n (s:ℚ)).rootSet E => z.val)
      (laguerreCorrection n p.val) a b =
      if a ∈ nodePacket v p n s ∧ b ∈ nodePacket v p n s
      then ((s+j).factorization p.val:ℝ)/(n-j:ℕ) else 0 := by
  classical
  have hc : laguerreCorrection n p.val = 0 := by
    rw [laguerreCorrection_prime n p.val p.property,if_neg (not_le_of_gt hnp)]
  have hn0 : 0 ≤ ((s+j).factorization p.val:ℝ)/(n-j:ℕ) := by positivity
  by_cases hab : a = b
  · subst b
    simp only [localHeights,if_true,hc,add_zero,and_self,
      node_root_height v p hnp hs hj hnode hsplit a]
  · rw [localHeights,if_neg hab,large_prime_difference_height v p hs hnp a b hab,
      node_root_height v p hnp hs hj hnode hsplit a,
      node_root_height v p hnp hs hj hnode hsplit b]
    by_cases ha : a ∈ nodePacket v p n s <;>
      by_cases hb : b ∈ nodePacket v p n s <;> simp [ha,hb,hn0]

/-- The exact packet identity for every real matrix, using the chosen
extensions of the rational prime norms. -/
theorem node_packet_weightedEnergy (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    (Q : Matrix ((H n (s:ℚ)).rootSet E) ((H n (s:ℚ)).rootSet E) ℝ) :
    weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p.val =
      (((s+j).factorization p.val:ℝ)/(n-j:ℕ)) *
        blockMass Q (nodePacket v p n s) * Real.log p.val := by
  classical
  rw [weightedEnergy,dif_pos p.property]
  congr 1
  exact exact_packet Q (nodePacket v p n s) _ _
    (node_localHeights v p hnp hs hj hnode hsplit)

/-- Summing node packets never repeats a large prime, and hence never
exceeds a nonnegative finite-support global energy sum. -/
theorem node_prime_sum_le (n s : ℕ) (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (S : Finset ℕ) (hS : ∀ p ∉ S, F p = 0) :
    (∑ j ∈ range n, ∑ p ∈ (s+j).primeFactors.filter (n < ·), F p) ≤
      ∑ p ∈ S, F p := by
  classical
  let P := fun j : ℕ => (s+j).primeFactors.filter (n < ·)
  have hdis : (range n : Set ℕ).PairwiseDisjoint P := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨hpi,hpn⟩ := mem_filter.mp hpi
    obtain ⟨hpj,_⟩ := mem_filter.mp hpj
    exact hij (large_prime_node_unique (mem_range.mp hi) (mem_range.mp hj) hpn
      (Nat.dvd_of_mem_primeFactors hpi) (Nat.dvd_of_mem_primeFactors hpj))
  rw [← sum_biUnion hdis]
  let T := (range n).biUnion P
  have h₁ : (∑ p ∈ T, F p) ≤ ∑ p ∈ T ∪ S, F p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => hF p)
  have h₂ : (∑ p ∈ S, F p) = ∑ p ∈ T ∪ S, F p :=
    sum_subset subset_union_right (fun p _ hp => hS p hp)
  exact h₁.trans_eq h₂.symm

end Laguerre.Adelic
