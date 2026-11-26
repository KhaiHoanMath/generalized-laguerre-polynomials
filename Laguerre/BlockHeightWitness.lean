import Laguerre.BlockHeightPrimes

/-!
# Actual arithmetic witnesses for the many-block height estimate

For every sufficiently large degree, a nontrivial Galois block with size
and count at least three produces two nearby integers with a common
large prime exponent. The selected pair has at most six exceptional
small primes and cofactors with total logarithmic height at most
`1000 (log n)^2`. All data are constructed from the polynomial action.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Real Filter
open scoped Classical

/-- The exact finite arithmetic data to which the eight-logarithm bound
is applied in the many-block parameter-height argument. -/
structure BlockHeightWitness (n s : ℕ) where
  widthPrime : ℕ
  widthPrime_prime : widthPrime.Prime
  widthPrime_lower : n < 3*widthPrime
  widthPrime_upper : 2*widthPrime ≤ n
  cofactorOne : ℕ
  cofactorTwo : ℕ
  rootOne : ℕ
  rootTwo : ℕ
  cofactorOne_pos : 0 < cofactorOne
  cofactorTwo_pos : 0 < cofactorTwo
  rootOne_pos : 0 < rootOne
  rootTwo_pos : 0 < rootTwo
  primesOne : Finset ℕ
  primesTwo : Finset ℕ
  primesOne_small : primesOne ⊆ n.primesLE
  primesTwo_small : primesTwo ⊆ n.primesLE
  primes_disjoint : Disjoint primesOne primesTwo
  primes_card : primesOne.card+primesTwo.card ≤ 6
  nodeOne_eq : s+(n-widthPrime) = cofactorOne*rootOne^widthPrime*
    ∏ p ∈ primesOne, p^((s+(n-widthPrime)).factorization p % widthPrime)
  nodeTwo_eq : s+(n-2*widthPrime) = cofactorTwo*rootTwo^widthPrime*
    ∏ p ∈ primesTwo, p^((s+(n-2*widthPrime)).factorization p % widthPrime)
  cofactor_height : Real.log cofactorOne+Real.log cofactorTwo ≤
    1000*(Real.log n)^2

private theorem exists_blockHeightNode_exponents {n : ℕ} (S : Finset ℕ)
    (hS : ∀ P ∈ S, P.Prime ∧ 2<P ∧ 2*P≤n) :
    ∃ R : ℕ → ℕ, ∀ P ∈ S, R (n-P)=P ∧ R (n-2*P)=P := by
  have hex (j : ℕ) : ∃ P, j∈blockHeightNodes n S →
      P∈S ∧ j∈({n-P,n-2*P}:Finset ℕ) := by
    by_cases hj : j∈blockHeightNodes n S
    · obtain ⟨P,hP,hj⟩ := mem_biUnion.mp hj
      exact ⟨P,fun _ => ⟨hP,hj⟩⟩
    · exact ⟨1,fun h => (hj h).elim⟩
  choose R hR using hex
  refine ⟨R,?_⟩
  intro P hP
  have heq (j : ℕ) (hj : j∈({n-P,n-2*P}:Finset ℕ)) : R j=P := by
    have hnode : j∈blockHeightNodes n S := mem_biUnion.mpr ⟨P,hP,hj⟩
    obtain ⟨hQ,hjQ⟩ := hR j hnode
    by_contra hne
    exact (Finset.disjoint_left.mp (blockHeightNodes_disjoint S hS hQ hP hne)) hjQ hj
  exact ⟨heq _ (by simp),heq _ (by simp)⟩

namespace RootBlock

/-- The many-block arithmetic witness exists whenever the explicit
prime-group budget holds. This is a statement about actual Galois blocks,
with no local valuation or cofactor hypotheses left to supply. -/
theorem blockHeightWitness_of_prime_budget {n s : ℕ} (hn : 6≤n) (hs : 0<s)
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hb : 3≤B.size) (hc : 3≤B.count)
    (hbudget : (n.primeCounting:ℝ)/7+(n:ℝ)/(1000*Real.log n) <
      (blockHeightPrimes n).card) : Nonempty (BlockHeightWitness n s) := by
  let S := blockHeightPrimes n
  have hS (P : ℕ) (hP : P∈S) : P.Prime ∧ 2<P ∧ 2*P≤n := by
    have h := mem_blockHeightPrimes.mp hP
    exact ⟨h.1,by omega,h.2.2⟩
  obtain ⟨R,hR⟩ := exists_blockHeightNode_exponents S hS
  obtain ⟨r,P,hP,_,_,hcount,hheight⟩ := exists_good_block_prime_allocation
    (s:=s) (by omega : 1<n) S hS hbudget R
  have hp := mem_blockHeightPrimes.mp hP
  have hRP := hR P hP
  let d₁ := unassignedResiduePart n.primesLE r s R (n-P)
  let d₂ := unassignedResiduePart n.primesLE r s R (n-2*P)
  let x₁ := powerRootPart (s+(n-P)) P
  let x₂ := powerRootPart (s+(n-2*P)) P
  let E₁ := assignedNodePrimes n.primesLE r (n-P)
  let E₂ := assignedNodePrimes n.primesLE r (n-2*P)
  have hdiv (ℓ : ℕ) (hℓ : ℓ=1 ∨ ℓ=2) (p : ℕ) (hpr : p.Prime)
      (hnp : n<p) (hnode : p∣s+(n-ℓ*P)) :
      P ∣ (s+(n-ℓ*P)).factorization p :=
    B.prime_dvd_two_node_factorization_of_many_blocks hf hb hc hpr hnp hs
      hp.1 hp.2.1 hp.2.2 hℓ hnode
  have hsplit₁ := powerFreePart_eq_unassigned_mul_assigned (s:=s) (j:=n-P) r R
    (by
      rw [hRP.1]
      intro p hpr hnp hnode
      simpa only [one_mul] using hdiv 1 (Or.inl rfl) p hpr hnp (by simpa using hnode))
  have hsplit₂ := powerFreePart_eq_unassigned_mul_assigned (s:=s) (j:=n-2*P) r R
    (by rw [hRP.2]; exact fun p hpr hnp hnode =>
      hdiv 2 (Or.inr rfl) p hpr hnp hnode)
  rw [hRP.1] at hsplit₁
  rw [hRP.2] at hsplit₂
  refine ⟨{
    widthPrime := P
    widthPrime_prime := hp.1
    widthPrime_lower := hp.2.1
    widthPrime_upper := hp.2.2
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
      _ = _ := by rw [hsplit₁]; dsimp only [d₁,E₁]; ring
  · calc
      _ = powerFreePart (s+(n-2*P)) P*x₂^P :=
        eq_powerFreePart_mul_powerRootPart (by omega) P
      _ = _ := by rw [hsplit₂]; dsimp only [d₂,E₂]; ring

/-- Uniform existence of the exact eight-logarithm data. The only group
hypotheses are irreducibility and a block with both size and count at least
three; the prime-distribution and local inputs are proved internally. -/
theorem eventually_exists_blockHeightWitness :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      ∀ _hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        3≤B.size → 3≤B.count → Nonempty (BlockHeightWitness n s) := by
  filter_upwards [eventually_blockHeightPrimes_selection_budget,
    eventually_ge_atTop (6:ℕ)] with n hb hn
  intro s hs hf B hsize hcount
  exact B.blockHeightWitness_of_prime_budget hn hs hf hsize hcount hb

end RootBlock
end Laguerre
