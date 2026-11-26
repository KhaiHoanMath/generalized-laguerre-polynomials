import Laguerre.UniformArithmeticDeletion
import Laguerre.SmoothPowers
import Laguerre.BlockHeightLocal

/-!
# Allocating exceptional primes in the many-block argument

Each small prime is assigned to a selected node at which its valuation is
maximal. Only its residue exponent at that node is excluded from the
cofactor. The product of all remaining cofactors divides `(n-1)!`, even
when the power exponent depends on the node.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial
open scoped Classical

/-- Small primes assigned to one node. -/
def assignedNodePrimes (P : Finset ℕ) (r : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => r p = j)

/-- Residue prime powers away from the chosen maximal-valuation node. -/
def unassignedResiduePart (P : Finset ℕ) (r : ℕ → ℕ) (s : ℕ)
    (R : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∏ p ∈ P.filter (fun p => r p ≠ j), p^((s+j).factorization p % R j)

theorem unassignedResiduePart_pos (P : Finset ℕ) (r : ℕ → ℕ) (s : ℕ)
    (R : ℕ → ℕ) (j : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < unassignedResiduePart P r s R j := by
  exact Finset.prod_pos fun p hp => pow_pos (hP p (mem_filter.mp hp).1).pos _

/-- An assigned prime occurs in only one exceptional set. -/
theorem assignedNodePrimes_disjoint (P : Finset ℕ) (r : ℕ → ℕ)
    {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (assignedNodePrimes P r j) (assignedNodePrimes P r k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact hjk ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

/-- The complete exceptional-prime budget is the number of small primes,
not that number times the number of selected nodes. -/
theorem sum_assignedNodePrimes_card (I P : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ p ∈ P, r p ∈ I) :
    ∑ j ∈ I, (assignedNodePrimes P r j).card = P.card := by
  exact (Finset.card_eq_sum_card_fiberwise hr).symm

/-- Reordering the unassigned residue powers makes the factorial
allocation argument available prime by prime. -/
theorem prod_unassignedResiduePart_eq (I P : Finset ℕ) (r : ℕ → ℕ)
    (s : ℕ) (R : ℕ → ℕ) :
    (∏ j ∈ I, unassignedResiduePart P r s R j) =
      ∏ p ∈ P, ∏ j ∈ I.erase (r p), p^((s+j).factorization p % R j) := by
  simp only [unassignedResiduePart, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro p hp
  rw [← Finset.prod_filter, Finset.filter_ne]

/-- The cofactors left by maximal-prime allocation have a joint factorial
bound, for arbitrary positive power exponents at the different nodes. -/
theorem prod_unassignedResiduePart_dvd_factorial {n s : ℕ}
    (I P : Finset ℕ) (r R : ℕ → ℕ)
    (hI : I ⊆ range n) (hP : ∀ p ∈ P, p.Prime)
    (hr : ∀ p ∈ P, r p ∈ I)
    (hmax : ∀ p ∈ P, ∀ j ∈ I, (s+j).factorization p ≤ (s+r p).factorization p) :
    (∏ j ∈ I, unassignedResiduePart P r s R j) ∣ (n-1).factorial := by
  rw [prod_unassignedResiduePart_eq]
  apply (prod_dvd_prod_of_dvd _ _ fun p hp =>
    prod_dvd_prod_of_dvd _ _ fun j hj =>
      pow_dvd_pow p (Nat.mod_le _ _)).trans
  exact max_node_all_primes_dvd r hI hP hr hmax

/-- Every nonempty family of nodes admits a simultaneous allocation and
the resulting factorial cofactor bound. -/
theorem exists_maximal_prime_allocation {n s : ℕ} (I P : Finset ℕ)
    (hI : I ⊆ range n) (hne : I.Nonempty) (hP : ∀ p ∈ P, p.Prime)
    (R : ℕ → ℕ) :
    ∃ r : ℕ → ℕ,
      (∀ p ∈ P, r p ∈ I) ∧
      (∀ p ∈ P, ∀ j ∈ I, (s+j).factorization p ≤ (s+r p).factorization p) ∧
      (∑ j ∈ I, (assignedNodePrimes P r j).card = P.card) ∧
      (∏ j ∈ I, unassignedResiduePart P r s R j) ∣ (n-1).factorial := by
  choose r hr hm using fun p : ℕ =>
    I.exists_max_image (fun j => (s+j).factorization p) hne
  refine ⟨r,fun p _ => hr p,fun p _ => hm p,?_,?_⟩
  · exact sum_assignedNodePrimes_card I P r (fun p _ => hr p)
  · exact prod_unassignedResiduePart_dvd_factorial I P r R hI hP
      (fun p _ => hr p) (fun p _ => hm p)

/-- The canonical power-free part can be multiplied over any prime set
containing its nonzero residue exponents. -/
theorem powerFreePart_eq_prod_of_large_exponents {m n r : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → n < p → p ∣ m → r ∣ m.factorization p) :
    powerFreePart m r = ∏ p ∈ n.primesLE, p^(m.factorization p % r) := by
  unfold powerFreePart
  apply Finset.prod_congr_of_eq_on_inter
  · intro p hp hpn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hnp : n < p := by
      by_contra! hh
      exact hpn (Nat.mem_primesLE.mpr ⟨hh,hpr⟩)
    rw [Nat.mod_eq_zero_of_dvd (hdiv p hpr hnp (Nat.dvd_of_mem_primeFactors hp)),pow_zero]
  · intro p hp hpm
    have he : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
    simp [he]
  · intro p hp hpn
    rfl

/-- Each power-free part splits into its cofactor and the assigned prime
powers; the exponent of every exceptional prime is the canonical residue. -/
theorem powerFreePart_eq_unassigned_mul_assigned {n s j : ℕ}
    (r R : ℕ → ℕ)
    (hdiv : ∀ p : ℕ, p.Prime → n < p → p ∣ s+j →
      R j ∣ (s+j).factorization p) :
    powerFreePart (s+j) (R j) = unassignedResiduePart n.primesLE r s R j *
      ∏ p ∈ assignedNodePrimes n.primesLE r j, p^((s+j).factorization p % R j) := by
  rw [powerFreePart_eq_prod_of_large_exponents hdiv]
  symm
  simpa only [unassignedResiduePart, assignedNodePrimes, not_not] using
    Finset.prod_filter_mul_prod_filter_not (s := n.primesLE)
      (p := fun p => r p ≠ j) (f := fun p => p^((s+j).factorization p % R j))

namespace RootBlock

/-- The actual two nodes in the many-block proof are smooth times a
`P`th power, with the canonical power-free factor retained. -/
theorem two_node_powerFreePart_smooth {n s P ℓ : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hb : 3 ≤ B.size) (hc : 3 ≤ B.count) (hs : 0 < s)
    (hP : P.Prime) (hPlo : n < 3*P) (hPhi : 2*P ≤ n)
    (hℓ : ℓ = 1 ∨ ℓ = 2) :
    ∀ p : ℕ, p.Prime → p ∣ powerFreePart (s+(n-ℓ*P)) P → p ≤ n := by
  apply powerFreePart_smooth_of_large_exponents
  intro p hp hnp hnode
  exact B.prime_dvd_two_node_factorization_of_many_blocks hf hb hc hp hnp hs
    hP hPlo hPhi hℓ hnode

end RootBlock
end Laguerre
