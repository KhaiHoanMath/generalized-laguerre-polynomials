import Laguerre.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charges and prime-square obstructions

Finite algebraic calculations in the proof of uniform irreducibility.
The energy formulas below use the same ordered-pair convention as the manuscript.
-/

open scoped BigOperators

namespace Laguerre

open Polynomial

/-- The quadratic specialization is irreducible for every positive rational parameter. -/
theorem quadratic_irreducible (s : ℚ) (hs : 0 < s) : Irreducible (H 2 s) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp)
  intro x hx
  simp only [IsRoot, H_two, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
  nlinarith [sq_nonneg (x+s)]

private theorem rising_first (s k : ℕ) : rising s (k+1) = s * rising (s+1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ih, rising_succ (s+1) k]
    push_cast
    ring

private theorem not_dvd_rising_tail {p s : ℕ} (hp : p.Prime) (hs : p ∣ s)
    (k : ℕ) (hk : k < p) : ¬p ∣ rising (s+1) k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    rw [rising_succ]
    apply hp.not_dvd_mul (ih (by omega))
    intro h
    have h' : p ∣ s + (k+1) := by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h
    have hd : p ∣ k+1 := (Nat.dvd_add_right hs).mp h'
    have := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega

/-- A full tame packet of height `1/n` gives an Eisenstein polynomial.
The proof also permits the boundary case `n = p`. -/
theorem irreducible_of_prime_dvd_parameter {n s p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (hp : p.Prime) (hs : p ∣ s) (hsq : ¬p^2 ∣ s) :
    Irreducible (H n (s : ℚ)) := by
  let f := H n (s : ℤ)
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hprime : I.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.mp hp)
  have hrise (k : ℕ) : ((rising s k : ℕ) : ℤ) = rising (s : ℤ) k :=
    map_rising (Nat.castRingHom ℤ) s k
  have topcoeff : f.Monic := monic_H _ _
  have hE : f.IsEisensteinAt I := by
    apply topcoeff.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    · intro i hi
      change (H n (s : ℤ)).coeff i ∈ Ideal.span {(p : ℤ)}
      rw [coeff_H, Ideal.mem_span_singleton]
      have hi' : i < n := by simpa [f] using hi
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
      have h := hs.trans (show s ∣ rising s (k+1) by rw [rising_first]; exact dvd_mul_right _ _)
      have hcast : (p : ℤ) ∣ rising (s : ℤ) (k+1) := by
        simpa only [hrise] using
          (Int.natCast_dvd_natCast.mpr h)
      rw [hk]
      exact dvd_mul_of_dvd_right hcast _
    · change (H n (s : ℤ)).coeff 0 ∉ Ideal.span ({(p : ℤ)} : Set ℤ)^2
      simp only [coeff_H, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rw [← hrise n, ← Nat.cast_pow,
        Int.natCast_dvd_natCast]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [rising_first]
      obtain ⟨a, ha⟩ := hs
      have ha' : ¬p ∣ a := by
        rintro ⟨b, hab⟩
        exact hsq ⟨b, by rw [ha,hab]; ring⟩
      intro hd
      rw [ha, pow_two, Nat.mul_assoc] at hd
      have haTail := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      exact (hp.not_dvd_mul ha' (not_dvd_rising_tail hp ⟨a, ha⟩ k (by omega))) (by simpa only [ha] using haTail)
  have hirr := hE.irreducible hprime topcoeff.isPrimitive (by simpa [f] using hn)
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    topcoeff.isPrimitive).1 hirr
  simpa [f] using hQ

section LocalEnergy
variable {ι : Type*} [DecidableEq ι]

/-- The quadratic form of a real matrix on the indicator of a finite subset. -/
noncomputable def packetForm (Q : ι → ι → ℝ) (C : Finset ι) : ℝ :=
  ∑ i ∈ C, ∑ j ∈ C, Q i j

/-- With integral depths, height level `t` is the open lower bound `D i j > t`.
Equal-depth endpoints are thus retained on exactly `D i j` layers. -/
def depthClass (Ω : Finset ι) (D : ι → ι → ℕ) (t : ℕ) (i : ι) : Finset ι :=
  Ω.filter fun j => t < D i j

omit [DecidableEq ι] in
private theorem depthClass_eq_of_close (Ω : Finset ι) {D : ι → ι → ℕ}
    (hsym : ∀ i j, D i j = D j i) (hultra : ∀ i j k, min (D i j) (D j k) ≤ D i k)
    {t : ℕ} {i j : ι} (hij : t < D i j) : depthClass Ω D t i = depthClass Ω D t j := by
  ext k
  simp only [depthClass, Finset.mem_filter]
  constructor
  · rintro ⟨hk, hik⟩
    exact ⟨hk, (lt_min (hsym i j ▸ hij) hik).trans_le (hultra j i k)⟩
  · rintro ⟨hk, hjk⟩
    exact ⟨hk, (lt_min hij hjk).trans_le (hultra i j k)⟩

omit [DecidableEq ι] in
private theorem depthClass_subset (Ω : Finset ι) (D : ι → ι → ℕ) (t : ℕ) (i : ι) :
    depthClass Ω D t i ⊆ Ω := Finset.filter_subset _ _

/-- At one height, the matrix entry sum splits into the packet forms of the
ultrametric equivalence classes. The empty class has zero contribution. -/
theorem ultrametric_energy_layer (Ω : Finset ι) (Q : ι → ι → ℝ) (D : ι → ι → ℕ)
    (hsym : ∀ i j, D i j = D j i) (hultra : ∀ i j k, min (D i j) (D j k) ≤ D i k)
    (t : ℕ) :
    (∑ i ∈ Ω, ∑ j ∈ depthClass Ω D t i, Q i j) =
      ∑ C ∈ Ω.image (depthClass Ω D t), packetForm Q C := by
  let B := depthClass Ω D t
  let parts := Ω.image B
  have hsub {C : Finset ι} (hc : C ∈ parts) : C ⊆ Ω := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact depthClass_subset _ _ _ _
  have heq {C : Finset ι} (hc : C ∈ parts) {i : ι} (hi : i ∈ C) : C = B i := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact depthClass_eq_of_close Ω hsym hultra (Finset.mem_filter.mp hi).2
  have hexpand {C : Finset ι} (hc : C ∈ parts) :
      packetForm Q C = ∑ i ∈ Ω, if i ∈ C then ∑ j ∈ C, Q i j else 0 := by
    rw [← Finset.sum_filter]
    simp only [packetForm, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub hc)]
  change _ = ∑ C ∈ parts, packetForm Q C
  rw [Finset.sum_congr rfl (fun C hc => hexpand hc), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change ∑ j ∈ B i, Q i j = _
  by_cases hself : t < D i i
  · have hmem : i ∈ B i := Finset.mem_filter.mpr ⟨hi,hself⟩
    symm
    calc
      _ = (if i ∈ B i then ∑ j ∈ B i, Q i j else 0) := by
        apply Finset.sum_eq_single (B i)
        · intro C hc hne
          exact if_neg (fun h => hne (heq hc h))
        · intro h
          exact (h (Finset.mem_image_of_mem B hi)).elim
      _ = _ := if_pos hmem
  · have hnone {k : ι} : ¬ t < D i k := by
      intro hik
      have hki : t < D k i := hsym i k ▸ hik
      exact hself ((lt_min hik hki).trans_le (hultra i k i))
    have hempty : B i = ∅ := Finset.filter_false_of_mem fun k _ => hnone
    rw [hempty, Finset.sum_empty]
    symm
    apply Finset.sum_eq_zero
    intro C hc
    apply if_neg
    intro h
    rw [heq hc h, hempty] at h
    exact Finset.notMem_empty _ h

/-- Summing the height layers gives exactly the original quadratic energy,
including the diagonal stopping depths. -/
theorem ultrametric_energy_decomposition (Ω : Finset ι) (Q : ι → ι → ℝ)
    (D : ι → ι → ℕ) (M : ℕ) (hbound : ∀ i ∈ Ω, ∀ j ∈ Ω, D i j ≤ M)
    (hsym : ∀ i j, D i j = D j i) (hultra : ∀ i j k, min (D i j) (D j k) ≤ D i k) :
    (∑ i ∈ Ω, ∑ j ∈ Ω, (D i j : ℝ) * Q i j) =
      ∑ t ∈ Finset.range M, ∑ C ∈ Ω.image (depthClass Ω D t), packetForm Q C := by
  have hval {d : ℕ} (h : d ≤ M) (q : ℝ) :
      (∑ t ∈ Finset.range M, if t < d then q else 0) = d*q := by
    have hset : (Finset.range M).filter (fun t => t < d) = Finset.range d := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hset]
    simp
  calc
    _ = ∑ i ∈ Ω, ∑ j ∈ Ω, ∑ t ∈ Finset.range M, if t < D i j then Q i j else 0 := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      exact (hval (hbound i hi j hj) (Q i j)).symm
    _ = ∑ i ∈ Ω, ∑ t ∈ Finset.range M, ∑ j ∈ Ω, if t < D i j then Q i j else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = ∑ t ∈ Finset.range M, ∑ i ∈ Ω, ∑ j ∈ Ω, if t < D i j then Q i j else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro t _
      rw [← ultrametric_energy_layer Ω Q D hsym hultra t]
      apply Finset.sum_congr rfl; intro i _
      rw [depthClass, Finset.sum_filter]

/-- The local origin-packet bound for arbitrary real matrix entries.
All depths are expressed in units of a common positive step (one may clear the
denominators of finitely many rational valuations). The hypothesis on packet
forms follows from positive semidefiniteness by testing indicator vectors. -/
theorem ultrametric_energy_origin_bound (Ω : Finset ι) (Q : ι → ι → ℝ)
    (D : ι → ι → ℕ) (r : ι → ℕ) (M : ℕ)
    (hbound : ∀ i ∈ Ω, ∀ j ∈ Ω, D i j ≤ M)
    (hsym : ∀ i j, D i j = D j i) (hultra : ∀ i j k, min (D i j) (D j k) ≤ D i k)
    (hmin : ∀ i j, min (r i) (r j) ≤ D i j)
    (hunequal : ∀ i j, r i < r j → D i j = r i)
    (hQ : ∀ C ⊆ Ω, 0 ≤ packetForm Q C) :
    (∑ t ∈ Finset.range M, packetForm Q (Ω.filter (fun i => t < r i))) ≤
      ∑ i ∈ Ω, ∑ j ∈ Ω, (D i j : ℝ) * Q i j := by
  rw [ultrametric_energy_decomposition Ω Q D M hbound hsym hultra]
  apply Finset.sum_le_sum; intro t _
  let O := Ω.filter (fun i => t < r i)
  let classes := Ω.image (depthClass Ω D t)
  have hnonneg {C : Finset ι} (hc : C ∈ classes) : 0 ≤ packetForm Q C := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hQ _ (depthClass_subset _ _ _ _)
  change packetForm Q O ≤ ∑ C ∈ classes, packetForm Q C
  by_cases hO : O.Nonempty
  · obtain ⟨i, hi⟩ := hO
    obtain ⟨him, hir⟩ := Finset.mem_filter.mp hi
    have heq : depthClass Ω D t i = O := by
      ext j
      simp only [depthClass, O, Finset.mem_filter]
      constructor
      · rintro ⟨hjm, hjd⟩
        refine ⟨hjm, ?_⟩
        by_contra! hj
        have h := hunequal j i (lt_of_le_of_lt hj hir)
        rw [hsym i j, h] at hjd
        omega
      · rintro ⟨hjm, hjr⟩
        exact ⟨hjm, (lt_min hir hjr).trans_le (hmin i j)⟩
    have hmem : O ∈ classes := heq ▸ Finset.mem_image_of_mem (depthClass Ω D t) him
    exact Finset.single_le_sum (fun C hc => hnonneg hc) hmem
  · rw [Finset.not_nonempty_iff_eq_empty.mp hO]
    simp only [packetForm, Finset.sum_empty]
    exact Finset.sum_nonneg fun C hc => hnonneg hc

end LocalEnergy

section Charges

variable {ι : Type*} [DecidableEq ι]

/-- The charge on a root with background density `x` and selected subset `A`. -/
noncomputable def factorCharge (A : Finset ι) (x : ℝ) (i : ι) : ℝ :=
  (if i ∈ A then 1 else 0) - x

/-- The charge in a packet is its actual occupation minus its expected occupation. -/
theorem packet_charge (A C : Finset ι) (x : ℝ) :
    ∑ i ∈ C, factorCharge A x i = ((C ∩ A).card : ℝ) - C.card * x := by
  simp only [factorCharge, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.filter_mem_eq_inter, nsmul_eq_mul, mul_one, mul_zero, add_zero]

/-- Expanding the rank-one quadratic form over all ordered pairs in a packet. -/
theorem rankOne_packet_energy (A C : Finset ι) (x h : ℝ) :
    h * (∑ i ∈ C, ∑ j ∈ C, factorCharge A x i * factorCharge A x j) =
      h * (((C ∩ A).card : ℝ) - C.card * x)^2 := by
  rw [← packet_charge, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The trace of the rank-one form on a finite root set. -/
theorem charge_square_sum (A Ω : Finset ι) (hA : A ⊆ Ω) (x : ℝ) :
    ∑ i ∈ Ω, (factorCharge A x i)^2 =
      (A.card : ℝ) * (1 - 2*x) + Ω.card*x^2 := by
  have h i : (factorCharge A x i)^2 =
      (if i ∈ A then 1 - 2*x else 0) + x^2 := by
    by_cases hi : i ∈ A
    · simp [factorCharge, hi]; ring
    · simp [factorCharge, hi]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA, nsmul_eq_mul, mul_zero, add_zero]

/-- The choice of the factor density makes the total charge zero. -/
theorem charge_zero (A Ω : Finset ι) (hA : A ⊆ Ω) (hΩ : Ω.Nonempty) :
    ∑ i ∈ Ω, factorCharge A ((A.card : ℝ)/Ω.card) i = 0 := by
  have hn : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast hΩ.card_pos.ne'
  rw [packet_charge, Finset.inter_eq_right.mpr hA]
  field_simp
  ring

/-- Trace normalization `k(n-k)/n` for a rational factor. -/
theorem charge_trace (A Ω : Finset ι) (hA : A ⊆ Ω) (hΩ : Ω.Nonempty) :
    ∑ i ∈ Ω, (factorCharge A ((A.card : ℝ)/Ω.card) i)^2 =
      A.card * ((Ω.card : ℝ) - A.card) / Ω.card := by
  have hn : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast hΩ.card_pos.ne'
  rw [charge_square_sum A Ω hA]
  field_simp
  ring

end Charges

/-- Above half the degree, different square divisors of a short interval have
different multipliers. This is the injection in the prime-square obstruction. -/
theorem distinct_square_multipliers {s n p q k : ℕ} (hpq : p < q) (hp : n ≤ 2*p+1)
    (hk : 0 < k) (hlo : s ≤ k * p^2) (hhi : k*q^2 < s+n) : False := by
  have hsq : p^2 + (2*p+1) ≤ q^2 := by
    calc
      _ = (p+1)^2 := by ring
      _ ≤ q^2 := Nat.pow_le_pow_left hpq 2
  have hgap : k*p^2 + (2*p+1) ≤ k*q^2 := by
    calc
      _ ≤ k*p^2 + k*(2*p+1) := by
        gcongr
        exact Nat.le_mul_of_pos_left _ hk
      _ = k*(p^2 + (2*p+1)) := by ring
      _ ≤ k*q^2 := Nat.mul_le_mul_left k hsq
  omega

/-- The numeric dichotomy at the end of the Farey-packet argument, stated with
fourth powers to avoid a choice of real-root convention. -/
theorem farey_energy_dichotomy {n x A : ℝ} (hx : 0 < x) (hA : 0 < A)
    (h : n * (min (x/2) (1/(4*A^2)))^2 < 1200*x*(1-x)) :
    n*x < 4800 ∨ n < 4800*A^4 := by
  rcases le_total (x/2) (1/(4*A^2)) with h₁ | h₂
  · rw [min_eq_left h₁] at h
    left
    apply lt_of_mul_lt_mul_right (a := x)
    · nlinarith [sq_nonneg x]
    · exact hx.le
  · rw [min_eq_right h₂] at h
    right
    have hb : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have hc : n*(1/(4*A^2))^2 < 300 := by nlinarith
    field_simp at hc
    nlinarith

/-- The reduced denominator of a packet occupation divides both its width and
the valuation exponent. -/
theorem packet_denominator {N k e : ℕ} (hN : 0 < N) (h : N ∣ k*e) :
    N/(k.gcd N) ∣ N ∧ N/(k.gcd N) ∣ e := by
  let g := k.gcd N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hk : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)
  have hN' : g*(N/g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right k N)
  have hred : N/g ∣ (k/g)*e := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hN', ← Nat.mul_assoc, hk]
    exact h
  exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k N),
    (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left hred⟩

/-- The determinant bound for distinct fractions with denominator at most `A`. -/
theorem farey_separation {a b c d : ℕ} {A : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hbA : (b : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A) (hne : (a : ℝ)/b ≠ (c : ℝ)/d) :
    1/A^2 ≤ |(a : ℝ)/b-(c : ℝ)/d| := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA := hb'.trans_le hbA
  have hdet : (a : ℤ)*d - (b : ℤ)*c ≠ 0 := by
    intro e
    apply hne
    apply (div_eq_div_iff hb'.ne' hd'.ne').2
    rw [mul_comm (c : ℝ)]
    exact_mod_cast sub_eq_zero.mp e
  have hdet' : 1 ≤ |(a : ℝ)*d - b*c| := by exact_mod_cast Int.one_le_abs hdet
  rw [div_sub_div _ _ hb'.ne' hd'.ne', abs_div, abs_of_pos (mul_pos hb' hd')]
  apply (div_le_div_iff₀ (sq_pos_of_pos hA) (mul_pos hb' hd')).mpr
  have hmul := mul_le_mul hbA hdA hd'.le hA.le
  calc
    _ = (b : ℝ)*d := by ring
    _ ≤ A^2 := by simpa [sq] using hmul
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hdet') (sq_nonneg A)]

/-- There is at most one distinct fraction with denominator bounded by `A` in
the open interval of radius `1/(4 A²)` about any proposed factor density. -/
theorem farey_close_unique {a b c d : ℕ} {A x : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hbA : (b : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A)
    (h₁ : |(a : ℝ)/b-x| < 1/(4*A^2)) (h₂ : |(c : ℝ)/d-x| < 1/(4*A^2)) :
    (a : ℝ)/b = (c : ℝ)/d := by
  by_contra hne
  have hlo := farey_separation hb hd hbA hdA hne
  have hhi := abs_sub_le ((a : ℝ)/b) x ((c : ℝ)/d)
  rw [abs_sub_comm x] at hhi
  have hA : 0 < A := lt_of_lt_of_le (by exact_mod_cast hb) hbA
  have hfrac : 2*(1/(4*A^2)) < 1/A^2 := by
    field_simp
    norm_num
  linarith

/-- Removing widths divisible by the denominator of the unique close fraction
forces every admissible occupation `k/N` at the remaining widths to stay at
least `η` from the factor density. -/
theorem excluded_width_gap {N k e a b : ℕ} {A x η : ℝ} (hN : 0 < N) (he : 0 < e)
    (hk : N ∣ k*e) (heA : (e : ℝ) ≤ A) (hb : 0 < b) (hbA : (b : ℝ) ≤ A)
    (hr : a.Coprime b) (hwidth : ¬b ∣ N)
    (hη : η ≤ 1/(4*A^2)) (hclose : |(a : ℝ)/b-x| < η) :
    η ≤ |(k : ℝ)/N-x| := by
  let g := k.gcd N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hk' : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)
  have hN' : g*(N/g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right k N)
  have hb' : 0 < N/g := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right k N)) hg
  have hred : (k : ℝ)/N = ((k/g : ℕ) : ℝ)/(N/g : ℕ) := by
    apply (div_eq_div_iff (by exact_mod_cast hN.ne') (by exact_mod_cast hb'.ne')).mpr
    exact_mod_cast (show k*(N/g) = (k/g)*N by
      calc
        _ = (g*(k/g))*(N/g) := congrArg (fun t => t*(N/g)) hk'.symm
        _ = (k/g)*(g*(N/g)) := by ring
        _ = _ := by rw [hN'])
  have hdenA : ((N/g : ℕ) : ℝ) ≤ A := by
    have hle := Nat.le_of_dvd he (packet_denominator hN hk).2
    exact (show ((N/g : ℕ) : ℝ) ≤ e by exact_mod_cast hle).trans heA
  by_contra! h
  have hsame := farey_close_unique hb hb' hbA hdenA (hclose.trans_le hη)
    (show |((k/g : ℕ) : ℝ)/(N/g : ℕ)-x| < 1/(4*A^2) by rw [← hred]; exact h.trans_le hη)
  rw [← hred] at hsame
  have hcross : a*N = k*b := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hN.ne')).mp hsame
  exact hwidth (hr.symm.dvd_of_dvd_mul_left (show b ∣ a*N by rw [hcross]; exact dvd_mul_left _ _))

end Laguerre
