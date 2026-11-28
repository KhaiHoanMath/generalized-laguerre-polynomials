import Laguerre.DoublePrimePacketAlternating
import Laguerre.PrimitiveHeightPrimes
import Laguerre.BlockHeightWitness

/-!
# Height witnesses for primitive actions without alternating containment

The proved one-or-two-packet theorem forces the same common-prime
valuation divisibility that was previously available from a nontrivial
block system. The trimmed prime interval still meets the six-prime and
cofactor-height budgets. Consequently the existing `BlockHeightWitness`
arithmetic structure is available for every sufficiently large primitive
Laguerre action that fails to contain the alternating group.

No primitive-group classification and no logarithmic-form estimate are
premises of the witness construction.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Real Filter MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem exists_paired_prime_node_exponents {n : ℕ} (S : Finset ℕ)
    (hS : ∀ P ∈ S, P.Prime ∧ 2 < P ∧ 2*P ≤ n) :
    ∃ R : ℕ → ℕ, ∀ P ∈ S, R (n-P) = P ∧ R (n-2*P) = P := by
  have hex (j : ℕ) : ∃ P, j ∈ blockHeightNodes n S →
      P ∈ S ∧ j ∈ ({n-P, n-2*P} : Finset ℕ) := by
    by_cases hj : j ∈ blockHeightNodes n S
    · obtain ⟨P, hP, hj⟩ := mem_biUnion.mp hj
      exact ⟨P, fun _ => ⟨hP, hj⟩⟩
    · exact ⟨1, fun h => (hj h).elim⟩
  choose R hR using hex
  refine ⟨R, ?_⟩
  intro P hP
  have heq (j : ℕ) (hj : j ∈ ({n-P, n-2*P} : Finset ℕ)) : R j = P := by
    have hnode : j ∈ blockHeightNodes n S := mem_biUnion.mpr ⟨P, hP, hj⟩
    obtain ⟨hQ, hjQ⟩ := hR j hnode
    by_contra hne
    exact (Finset.disjoint_left.mp (blockHeightNodes_disjoint S hS hQ hP hne)) hjQ hj
  exact ⟨heq _ (by simp), heq _ (by simp)⟩

/-- The paired-node allocation theorem needs only the explicit
large-prime valuation divisibility, regardless of its group-theoretic
source. This version uses the trimmed width-prime interval. -/
theorem blockHeightWitness_of_primitive_prime_budget {n s : ℕ}
    (hn : 6 ≤ n) (hs : 0 < s)
    (hbudget : (n.primeCounting : ℝ)/7 + (n : ℝ)/(1000*Real.log n) <
      (primitiveHeightPrimes n).card)
    (hdiv : ∀ P ∈ primitiveHeightPrimes n, ∀ ℓ : ℕ, (ℓ = 1 ∨ ℓ = 2) →
      ∀ p : ℕ, p.Prime → n < p → p ∣ s+(n-ℓ*P) →
        P ∣ (s+(n-ℓ*P)).factorization p) :
    Nonempty (BlockHeightWitness n s) := by
  let S := primitiveHeightPrimes n
  have hS (P : ℕ) (hP : P ∈ S) : P.Prime ∧ 2 < P ∧ 2*P ≤ n := by
    have h := mem_primitiveHeightPrimes.mp hP
    exact ⟨h.1, by omega, by omega⟩
  obtain ⟨R, hR⟩ := exists_paired_prime_node_exponents S hS
  obtain ⟨r, P, hP, _, _, hcount, hheight⟩ := exists_good_block_prime_allocation
    (s := s) (by omega : 1 < n) S hS hbudget R
  have hp := mem_primitiveHeightPrimes.mp hP
  have hRP := hR P hP
  let d₁ := unassignedResiduePart n.primesLE r s R (n-P)
  let d₂ := unassignedResiduePart n.primesLE r s R (n-2*P)
  let x₁ := powerRootPart (s+(n-P)) P
  let x₂ := powerRootPart (s+(n-2*P)) P
  let E₁ := assignedNodePrimes n.primesLE r (n-P)
  let E₂ := assignedNodePrimes n.primesLE r (n-2*P)
  have hsplit₁ := powerFreePart_eq_unassigned_mul_assigned (s := s) (j := n-P) r R
    (by
      rw [hRP.1]
      intro p hpr hnp hnode
      simpa only [one_mul] using hdiv P hP 1 (Or.inl rfl) p hpr hnp (by simpa using hnode))
  have hsplit₂ := powerFreePart_eq_unassigned_mul_assigned (s := s) (j := n-2*P) r R
    (by rw [hRP.2]; exact fun p hpr hnp hnode =>
      hdiv P hP 2 (Or.inr rfl) p hpr hnp hnode)
  rw [hRP.1] at hsplit₁
  rw [hRP.2] at hsplit₂
  refine ⟨{
    widthPrime := P
    widthPrime_prime := hp.1
    widthPrime_lower := hp.2.1
    widthPrime_upper := by omega
    cofactorOne := d₁
    cofactorTwo := d₂
    rootOne := x₁
    rootTwo := x₂
    cofactorOne_pos := unassignedResiduePart_pos _ _ _ _ _
      (fun p hpr => Nat.prime_of_mem_primesLE hpr)
    cofactorTwo_pos := unassignedResiduePart_pos _ _ _ _ _
      (fun p hpr => Nat.prime_of_mem_primesLE hpr)
    rootOne_pos := powerRootPart_pos _ _
    rootTwo_pos := powerRootPart_pos _ _
    primesOne := E₁
    primesTwo := E₂
    primesOne_small := filter_subset _ _
    primesTwo_small := filter_subset _ _
    primes_disjoint := assignedNodePrimes_disjoint _ _ (by have := hp.1.pos; omega)
    primes_card := hcount
    nodeOne_eq := ?_
    nodeTwo_eq := ?_
    cofactor_height := hheight }⟩
  · calc
      _ = powerFreePart (s+(n-P)) P*x₁^P :=
        eq_powerFreePart_mul_powerRootPart (by omega) P
      _ = _ := by rw [hsplit₁]; dsimp only [d₁, E₁]; ring
  · calc
      _ = powerFreePart (s+(n-2*P)) P*x₂^P :=
        eq_powerFreePart_mul_powerRootPart (by omega) P
      _ = _ := by rw [hsplit₂]; dsimp only [d₂, E₂]; ring

/-- Failure of alternating containment in a primitive actual root
action supplies the exact eight-logarithm arithmetic witness. -/
theorem eventually_exists_primitiveHeightWitness :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ¬ContainsAlternating (H n (s : ℚ)) → Nonempty (BlockHeightWitness n s) := by
  obtain ⟨N, hN⟩ := exists_containsAlternating_of_one_or_two_prime_width_node
  filter_upwards [eventually_primitiveHeightPrimes_selection_budget,
    eventually_ge_atTop N, eventually_ge_atTop (6 : ℕ)] with n hbudget hn hn6
  intro s hs hf hprim hnot
  apply blockHeightWitness_of_primitive_prime_budget hn6 hs hbudget
  intro P hP ℓ hℓ p hp hnp hnode
  have hwidth := mem_primitiveHeightPrimes.mp hP
  by_contra hval
  exact hnot (hN n s hn hs hf hprim p P ℓ hp hnp hwidth.1
    hwidth.2.1 hwidth.2.2 hℓ hnode hval)

end Laguerre
