import Laguerre.BlockPacketOccupation

/-!
# Counting widths with a large prime divisor

When every selected prime exceeds the square root of `n`, a positive width
at most `n` has at most one selected prime divisor. This gives the exact
floor-sum count of widths `N = ℓ P` with `d ∤ ℓ`, uniformly in the modulus
`d`. The real-valued estimate isolates the prime reciprocal sum needed by
the subpower block argument.
-/

noncomputable section
namespace Laguerre

open Finset Polynomial Energy Adelic
open scoped Classical

/-- Widths contributed by one selected prime. -/
def primeWidthMultiples (n d p : ℕ) : Finset ℕ :=
  ((Ioc 0 (n/p)).filter fun ℓ => ¬d ∣ ℓ).image (p * ·)

/-- Widths with a selected prime divisor and a quotient not divisible by `d`. -/
def primeWidths (n d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (primeWidthMultiples n d)

@[simp] theorem mem_primeWidthMultiples {n d p N : ℕ} :
    N ∈ primeWidthMultiples n d p ↔
      ∃ ℓ, 0 < ℓ ∧ ℓ ≤ n/p ∧ ¬d ∣ ℓ ∧ p*ℓ=N := by
  simp [primeWidthMultiples,and_assoc]

theorem primeWidthMultiples_pos_le {n d p N : ℕ} (hp : 0 < p)
    (hN : N ∈ primeWidthMultiples n d p) : 0 < N ∧ N ≤ n := by
  obtain ⟨ℓ,hℓ,hℓn,_,rfl⟩ := mem_primeWidthMultiples.mp hN
  exact ⟨Nat.mul_pos hp hℓ,(Nat.mul_le_mul_left p hℓn).trans (Nat.mul_div_le n p)⟩

/-- Exact counting for one prime, with the forbidden quotient multiples removed. -/
theorem primeWidthMultiples_card (n d : ℕ) {p : ℕ} (hp : 0 < p) :
    (primeWidthMultiples n d p).card = n/p - n/(p*d) := by
  rw [primeWidthMultiples,Finset.card_image_of_injective _
    (fun _ _ h => Nat.mul_left_cancel hp h)]
  have h := Finset.card_filter_add_card_filter_not (s := Ioc 0 (n/p)) (fun ℓ => d ∣ ℓ)
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  simp only [Nat.card_Ioc,Nat.sub_zero] at h
  rw [Nat.div_div_eq_div_mul] at h
  omega

/-- Distinct primes above the square-root threshold contribute disjoint widths. -/
theorem primeWidthMultiples_disjoint {n d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hlargep : n < p^2) (hlargeq : n < q^2) :
    Disjoint (primeWidthMultiples n d p) (primeWidthMultiples n d q) := by
  apply Finset.disjoint_left.mpr
  intro N hNp hNq
  have hN := primeWidthMultiples_pos_le hp.pos hNp
  obtain ⟨ℓ,_,_,_,hℓ⟩ := mem_primeWidthMultiples.mp hNp
  obtain ⟨k,_,_,_,hk⟩ := mem_primeWidthMultiples.mp hNq
  have hpd : p ∣ N := ⟨ℓ,hℓ.symm⟩
  have hqd : q ∣ N := ⟨k,hk.symm⟩
  have hprod : p*q ≤ N := Nat.le_of_dvd hN.1
    (((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpd hqd)
  have hlarge : n < p*q := by
    rcases le_total p q with h | h
    · exact hlargep.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_left p h)
    · exact hlargeq.trans_le (by simpa only [pow_two,mul_comm] using Nat.mul_le_mul_left q h)
  omega

/-- The exact count is a sum of floor differences. No error depends on `d`. -/
theorem primeWidths_card {n d : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hlarge : ∀ p ∈ S, n < p^2) :
    (primeWidths n d S).card = ∑ p ∈ S, (n/p - n/(p*d)) := by
  have hdis : (S : Set ℕ).PairwiseDisjoint (primeWidthMultiples n d) := by
    intro p hp q hq hne
    exact primeWidthMultiples_disjoint (hprime p hp) (hprime q hq) hne
      (hlarge p hp) (hlarge q hq)
  rw [primeWidths,Finset.card_biUnion hdis]
  exact sum_congr rfl (fun p hp => primeWidthMultiples_card n d (hprime p hp).pos)

private theorem real_floor_difference_lower (n : ℕ) {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    (n:ℝ)*(1-1/(d:ℝ))*(1/(p:ℝ))-1 ≤ ((n/p-n/(p*d):ℕ):ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hfloor : (n:ℝ)/(p:ℝ)-1 ≤ (n/p:ℕ) := by
    have h := Nat.lt_mul_div_succ n hp
    have h' : (n:ℝ) < (p:ℝ)*((n/p:ℕ)+1) := by exact_mod_cast h
    have hq : (n:ℝ)/(p:ℝ) < ((n/p:ℕ):ℝ)+1 :=
      (div_lt_iff₀ hp').mpr (by nlinarith)
    linarith
  have hfloor' : ((n/(p*d):ℕ):ℝ) ≤ (n:ℝ)/((p:ℝ)*d) := by
    simpa only [Nat.cast_mul] using (Nat.cast_div_le (m := n) (n := p*d) (α := ℝ))
  have hle : n/(p*d) ≤ n/p := by
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  rw [Nat.cast_sub hle]
  have he : (n:ℝ)*(1-1/(d:ℝ))*(1/(p:ℝ))-1 =
      (n:ℝ)/(p:ℝ)-1-(n:ℝ)/((p:ℝ)*d) := by
    field_simp
    ring
  rw [he]
  linarith

/-- Uniform lower bound by the prime reciprocal sum. The only rounding
loss is one per selected prime. -/
theorem primeWidths_card_lower {n d : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hlarge : ∀ p ∈ S, n < p^2) :
    (n:ℝ)*(1-1/(d:ℝ))*(∑ p ∈ S, 1/(p:ℝ)) - S.card ≤
      (primeWidths n d S).card := by
  rw [primeWidths_card S hprime hlarge,Nat.cast_sum]
  calc
    _ = ∑ p ∈ S, ((n:ℝ)*(1-1/(d:ℝ))*(1/(p:ℝ))-1) := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum]
      simp
    _ ≤ _ := sum_le_sum (fun p hp => real_floor_difference_lower n (hprime p hp).pos hd)

/-- The selected widths lie in the positive interval. -/
theorem primeWidths_subset_Ioc {n d : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) : primeWidths n d S ⊆ Ioc 0 n := by
  intro N hN
  obtain ⟨p,hp,hN⟩ := mem_biUnion.mp hN
  exact mem_Ioc.mpr (primeWidthMultiples_pos_le (hprime p hp).pos hN)

/-- Reflecting a width `N` to the corresponding node `j=n-N`. -/
def primeWidthNodes (n d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (primeWidths n d S).image (n-·)

theorem primeWidthNodes_subset_range {n d : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) : primeWidthNodes n d S ⊆ range n := by
  intro j hj
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hj
  have h := mem_Ioc.mp (primeWidths_subset_Ioc S hprime hN)
  exact mem_range.mpr (Nat.sub_lt (h.1.trans_le h.2) h.1)

theorem primeWidthNodes_card {n d : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) :
    (primeWidthNodes n d S).card = (primeWidths n d S).card := by
  apply Finset.card_image_iff.mpr
  intro N hN M hM he
  have hNn := (mem_Ioc.mp (primeWidths_subset_Ioc S hprime hN)).2
  have hMn := (mem_Ioc.mp (primeWidths_subset_Ioc S hprime hM)).2
  dsimp only at he
  omega

/-- Every selected node has the required prime and nondivisible quotient. -/
theorem primeWidthNodes_spec {n d : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) {j : ℕ} (hj : j ∈ primeWidthNodes n d S) :
    ∃ p ∈ S, p ∣ n-j ∧ ¬d ∣ (n-j)/p := by
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hj
  obtain ⟨p,hp,hNp⟩ := mem_biUnion.mp hN
  have hNn := (primeWidthMultiples_pos_le (hprime p hp).pos hNp).2
  obtain ⟨ℓ,_,_,hℓ,rfl⟩ := mem_primeWidthMultiples.mp hNp
  rw [Nat.sub_sub_self hNn]
  refine ⟨p,hp,⟨ℓ,rfl⟩,?_⟩
  simpa only [Nat.mul_div_cancel_left _ (hprime p hp).pos] using hℓ

end Laguerre
