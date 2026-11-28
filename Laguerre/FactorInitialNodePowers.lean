import Laguerre.FactorOccupation
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Large-prime power restrictions at the initial nodes of a factor

A factor of degree `d` cannot avoid the nonunit root packet at a node
`s+j` when `j<d`: there are only `j` unit roots in the entire polynomial.
Consequently its occupation lies between `d-j` and `d`. Combining this
with integral packet occupation gives a common, explicit exponent
restriction involving `d!`.

These statements concern actual rational factors and exact valuations;
they do not invoke an estimate for linear forms in logarithms.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The unit packet contains only `j` roots, so a degree-`d` factor has
at least `d-j` roots in the nonunit packet. -/
theorem node_factor_occupation_lower (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    f.natDegree-j ≤ factorPacketCount v p f := by
  classical
  obtain ⟨r,_,hr1,_,hroots,_,hunit⟩ :=
    node_root_packets v p hnp hs hj hnode hsplit
  have hmap : f.map (algebraMap ℚ E) ∣ H n (s:E) := by
    simpa only [map_H,map_natCast] using Polynomial.map_dvd (algebraMap ℚ E) hdiv
  have hFsplit := hsplit.of_dvd (monic_H n (s:E)).ne_zero hmap
  have hsub : f.aroots E ≤ (H n (s:E)).roots :=
    Polynomial.roots.le_of_dvd (monic_H n (s:E)).ne_zero hmap
  have hcard : (f.aroots E).card = f.natDegree := by
    rw [Polynomial.aroots,←hFsplit.natDegree_eq_card_roots,hf.natDegree_map]
  have hnotunit : (f.aroots E).filter (fun z => ¬v.norm p z < 1) ≤
      (H n (s:E)).roots.filter (fun z => v.norm p z = 1) := by
    apply le_of_eq_of_le ?_ (Multiset.filter_le_filter (fun z => v.norm p z = 1) hsub)
    apply Multiset.filter_congr
    intro z hz
    rcases hroots z (Multiset.mem_of_le hsub hz) with hr | hone
    · simp [hr,hr1,ne_of_lt hr1]
    · simp [hone]
  have hunitcard : ((f.aroots E).filter (fun z => ¬v.norm p z < 1)).card ≤ j := by
    exact (Multiset.card_le_card hnotunit).trans_eq hunit
  have hpartition := congrArg Multiset.card
    (Multiset.filter_add_not (fun z => v.norm p z < 1) (f.aroots E))
  rw [Multiset.card_add,hcard] at hpartition
  change f.natDegree-j ≤ ((f.aroots E).filter (fun z => v.norm p z < 1)).card
  omega

/-- At each of the first `d` nodes a nonconstant degree-`d` factor has
positive occupation. -/
theorem node_factor_occupation_pos (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hjd : j < f.natDegree) : 0 < factorPacketCount v p f :=
  (Nat.sub_pos_of_lt hjd).trans_le
    (node_factor_occupation_lower v p hnp hs hj hnode hsplit hf hdiv)

/-- A common exponent restriction valid at every initial node. The
factorial removes the unknown positive occupation, which is at most the
factor degree. -/
theorem initial_node_factorial_valuation_dvd (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hjd : j < f.natDegree) :
    n-j ∣ (s+j).factorization p.val * f.natDegree.factorial := by
  have hocc := node_factor_occupation_dvd v p hnp hs hj hnode hsplit hf hdiv
  have hfac : factorPacketCount v p f ∣ f.natDegree.factorial :=
    Nat.dvd_factorial (node_factor_occupation_pos v p hnp hs hj hnode hsplit hf hdiv hjd)
      (factorPacketCount_le_natDegree v p f)
  exact hocc.trans (Nat.mul_dvd_mul_left _ hfac)

/-- Coprimality with the degree factorial turns the common restriction
into a full `(n-j)`-th-power valuation outside the small primes. -/
theorem initial_node_valuation_dvd_of_coprime (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hjd : j < f.natDegree) (hcop : (n-j).Coprime f.natDegree.factorial) :
    n-j ∣ (s+j).factorization p.val := by
  exact hcop.dvd_of_dvd_mul_right
    (initial_node_factorial_valuation_dvd v p hnp hs hj hnode hsplit hf hdiv hjd)

end Laguerre.Adelic
