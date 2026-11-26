import Laguerre.BlockHeightAllocation
import Laguerre.PrimeIntervals

/-!
# Selecting two nodes with a common prime exponent

The two widths `P` and `2P`, for primes in `(n/3,n/2]`, are distinct
across the prime groups. Maximal-valuation allocation therefore gives
one common budget for their exceptional primes and another for their
cofactor heights. A weighted pigeonhole argument selects a group
meeting both budgets simultaneously.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Real Filter
open scoped Classical

/-- The two node labels attached to each selected width prime. -/
def blockHeightNodes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun P => {n-P,n-2*P})

private theorem blockHeightWidths_injective {n P Q ℓ k : ℕ}
    (hP : P.Prime) (hQ : Q.Prime) (hP2 : 2 < P) (hQ2 : 2 < Q)
    (hPn : 2*P ≤ n) (hQn : 2*Q ≤ n)
    (hℓ : ℓ = 1 ∨ ℓ = 2) (hk : k = 1 ∨ k = 2)
    (he : n-ℓ*P = n-k*Q) : P=Q ∧ ℓ=k := by
  have hℓn : ℓ*P ≤ n := by rcases hℓ with rfl | rfl <;> omega
  have hkn : k*Q ≤ n := by rcases hk with rfl | rfl <;> omega
  have he' : ℓ*P=k*Q := by omega
  have hd : P ∣ k*Q := he' ▸ dvd_mul_left P ℓ
  have hnk : ¬P ∣ k := by
    rcases hk with rfl | rfl
    · exact hP.not_dvd_one
    · exact Nat.not_dvd_of_pos_of_lt (by decide) hP2
  have hPQ : P=Q := (Nat.prime_dvd_prime_iff_eq hP hQ).mp
    ((hP.dvd_mul.mp hd).resolve_left hnk)
  subst Q
  exact ⟨rfl,Nat.mul_right_cancel hP.pos he'⟩

theorem blockHeightNodes_disjoint {n : ℕ} (S : Finset ℕ)
    (hS : ∀ P ∈ S, P.Prime ∧ 2<P ∧ 2*P≤n) :
    (S : Set ℕ).PairwiseDisjoint (fun P => ({n-P,n-2*P} : Finset ℕ)) := by
  intro P hP Q hQ hne
  apply Finset.disjoint_left.mpr
  intro j hjP hjQ
  have hp := hS P hP
  have hq := hS Q hQ
  simp only [mem_insert, mem_singleton] at hjP hjQ
  rcases hjP with rfl | rfl <;> rcases hjQ with he | he
  · exact hne (blockHeightWidths_injective hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
      (ℓ := 1) (k := 1) (Or.inl rfl) (Or.inl rfl) (by simpa using he)).1
  · exact hne (blockHeightWidths_injective hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
      (ℓ := 1) (k := 2) (Or.inl rfl) (Or.inr rfl) (by simpa using he)).1
  · exact hne (blockHeightWidths_injective hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
      (ℓ := 2) (k := 1) (Or.inr rfl) (Or.inl rfl) (by simpa using he)).1
  · exact hne (blockHeightWidths_injective hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
      (ℓ := 2) (k := 2) (Or.inr rfl) (Or.inr rfl) he).1

/-- Any sum over the selected nodes is the sum of its two-node groups. -/
theorem sum_blockHeightNodes {M : Type*} [AddCommMonoid M] {n : ℕ}
    (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime ∧ 2<P ∧ 2*P≤n) (f : ℕ → M) :
    (∑ j ∈ blockHeightNodes n S, f j) = ∑ P ∈ S, (f (n-P)+f (n-2*P)) := by
  rw [blockHeightNodes, Finset.sum_biUnion (blockHeightNodes_disjoint S hS)]
  apply sum_congr rfl
  intro P hP
  have hp := hS P hP
  have hne : n-P ≠ n-2*P := by omega
  simp [hne]

theorem blockHeightNodes_subset_range {n : ℕ} (S : Finset ℕ)
    (hS : ∀ P ∈ S, P.Prime ∧ 2<P ∧ 2*P≤n) :
    blockHeightNodes n S ⊆ range n := by
  intro j hj
  obtain ⟨P,hP,hj⟩ := mem_biUnion.mp hj
  have hp := hS P hP
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl <;> apply mem_range.mpr <;> omega

/-- Two nonnegative budgets control two exceptional conditions at once.
The integer budget `7` gives the bound of six assigned primes. -/
theorem exists_two_budget_index {ι : Type*} (S : Finset ι)
    (a : ι → ℕ) (w : ι → ℝ) {A W K : ℝ}
    (hK : 0<K) (hw : ∀ i ∈ S, 0≤w i)
    (ha : (∑ i ∈ S, (a i:ℝ)) ≤ A) (hW : (∑ i ∈ S, w i) ≤ W)
    (hcard : A/7+W/K < (S.card:ℝ)) :
    ∃ i ∈ S, a i ≤ 6 ∧ w i ≤ K := by
  by_contra! h
  have hpoint (i : ι) (hi : i∈S) : (1:ℝ) ≤ (a i:ℝ)/7+w i/K := by
    by_cases hai : a i ≤ 6
    · have hwi := h i hi hai
      have hdiv : 1 < w i/K := (one_lt_div hK).mpr hwi
      linarith [Nat.cast_nonneg (α:=ℝ) (a i)]
    · have hai' : (7:ℝ) ≤ a i := by exact_mod_cast (show 7≤a i by omega)
      have hwi : 0 ≤ w i/K := div_nonneg (hw i hi) hK.le
      linarith
  have hsum := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ←sum_div, ←sum_div] at hsum
  have hA := div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ)≤7)
  have hB := div_le_div_of_nonneg_right hW hK.le
  linarith

/-- Factorial allocation gives a common logarithmic cofactor budget. -/
theorem sum_log_unassignedResiduePart_le {n s : ℕ}
    (_hn : 0<n) (I P : Finset ℕ) (r R : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : (∏ j ∈ I, unassignedResiduePart P r s R j) ∣ (n-1).factorial) :
    (∑ j ∈ I, Real.log (unassignedResiduePart P r s R j)) ≤
      (n:ℝ)*Real.log n := by
  have hdpos (j : ℕ) : 0 < unassignedResiduePart P r s R j :=
    unassignedResiduePart_pos P r s R j hP
  have hprodpos : (0:ℝ) < ∏ j ∈ I, (unassignedResiduePart P r s R j:ℝ) :=
    Finset.prod_pos (fun j _ => by exact_mod_cast hdpos j)
  rw [← Real.log_prod (fun j _ => (show (0:ℝ) < unassignedResiduePart P r s R j
    by exact_mod_cast hdpos j).ne')]
  have hle := Nat.le_of_dvd (Nat.factorial_pos (n-1)) hd
  have hfac : (n-1).factorial ≤ n^n :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow n)
  have h := Real.log_le_log hprodpos (show
      (∏ j ∈ I, (unassignedResiduePart P r s R j:ℝ)) ≤ (n:ℝ)^n by
    exact_mod_cast hle.trans hfac)
  simpa only [Real.log_pow] using h

/-- A concrete selected pair has at most six assigned prime factors and
combined cofactor height at most `1000 (log n)^2`. The prime-count
inequality is numerical, independent of the parameter or block. -/
theorem exists_good_block_prime_allocation {n s : ℕ} (hn : 1<n)
    (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime ∧ 2<P ∧ 2*P≤n)
    (hcard : (n.primeCounting:ℝ)/7+(n:ℝ)/(1000*Real.log n) < (S.card:ℝ))
    (R : ℕ → ℕ) :
    ∃ (r : ℕ → ℕ) (P : ℕ), P∈S ∧
      (∀ p ∈ n.primesLE, r p ∈ blockHeightNodes n S) ∧
      (∀ p ∈ n.primesLE, ∀ j ∈ blockHeightNodes n S,
        (s+j).factorization p ≤ (s+r p).factorization p) ∧
      (assignedNodePrimes n.primesLE r (n-P)).card+
        (assignedNodePrimes n.primesLE r (n-2*P)).card ≤ 6 ∧
      Real.log (unassignedResiduePart n.primesLE r s R (n-P))+
        Real.log (unassignedResiduePart n.primesLE r s R (n-2*P)) ≤
          1000*(Real.log n)^2 := by
  have hu : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hSn : S.Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [he, card_empty, Nat.cast_zero] at hcard
    have hpc := Nat.cast_nonneg (α:=ℝ) n.primeCounting
    have ht : 0 ≤ (n:ℝ)/(1000*Real.log n) := div_nonneg (Nat.cast_nonneg _) (by positivity)
    linarith
  have hIne : (blockHeightNodes n S).Nonempty := by
    obtain ⟨P,hP⟩ := hSn
    exact ⟨n-P, mem_biUnion.mpr ⟨P,hP,by simp⟩⟩
  obtain ⟨r,hr,hm,hcount,hprod⟩ := exists_maximal_prime_allocation
    (s:=s) (blockHeightNodes n S) n.primesLE
    (blockHeightNodes_subset_range S hS) hIne
    (fun p hp => Nat.prime_of_mem_primesLE hp) R
  let a (P : ℕ) := (assignedNodePrimes n.primesLE r (n-P)).card+
    (assignedNodePrimes n.primesLE r (n-2*P)).card
  let w (P : ℕ) := Real.log (unassignedResiduePart n.primesLE r s R (n-P))+
    Real.log (unassignedResiduePart n.primesLE r s R (n-2*P))
  have hw0 (j : ℕ) : 0≤Real.log (unassignedResiduePart n.primesLE r s R j) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ unassignedResiduePart n.primesLE r s R j from
      unassignedResiduePart_pos n.primesLE r s R j (fun p hp => Nat.prime_of_mem_primesLE hp))
  have ha : (∑ P ∈ S, (a P:ℝ)) = n.primeCounting := by
    rw [←Nat.cast_sum]
    congr 1
    dsimp only [a]
    rw [←sum_blockHeightNodes S hS (fun j => (assignedNodePrimes n.primesLE r j).card),
      hcount,Nat.primesLE_card_eq_primeCounting]
  have hw : (∑ P ∈ S, w P) ≤ (n:ℝ)*Real.log n := by
    dsimp only [w]
    rw [←sum_blockHeightNodes S hS
      (fun j => Real.log (unassignedResiduePart n.primesLE r s R j))]
    exact sum_log_unassignedResiduePart_le (by omega) _ _ r R
      (fun p hp => Nat.prime_of_mem_primesLE hp) hprod
  have hratio : (n:ℝ)*Real.log n/(1000*(Real.log n)^2) =
      (n:ℝ)/(1000*Real.log n) := by field_simp
  obtain ⟨P,hP,hPa,hPw⟩ := exists_two_budget_index S a w
    (show 0<1000*(Real.log (n:ℝ))^2 by positivity)
    (fun P _ => add_nonneg (hw0 _) (hw0 _)) ha.le hw
    (by rwa [hratio])
  exact ⟨r,P,hP,hr,hm,hPa,hPw⟩

end Laguerre
