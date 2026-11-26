import Laguerre.EnergyProjectors
import Laguerre.PacketEnergy
import Laguerre.Groups

/-!
# Projectors associated to equal-size block partitions

A partition into equal-size blocks supplies the second admissible matrix in
the general projector proposition. The matrix is constructed as a nonnegative sum of rank-one
forms; its entries, trace and packet energy are then calculated exactly.
-/

noncomputable section
namespace Laguerre.Energy

open Finset
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A fiber of the map labeling the blocks of a partition. -/
def partitionFiber (π : ι → κ) (k : κ) : Finset ι := univ.filter (π · = k)

omit [Fintype κ] [DecidableEq ι] in
@[simp] theorem mem_partitionFiber (π : ι → κ) (k : κ) (i : ι) :
    i ∈ partitionFiber π k ↔ π i = k := by simp [partitionFiber]

/-- The number of points of a packet in a given block. -/
def partitionOccupation (π : ι → κ) (C : Finset ι) (k : κ) : ℕ :=
  (C.filter (π · = k)).card

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem partitionOccupation_sum (π : ι → κ) (C : Finset ι) :
    ∑ k, partitionOccupation π C k = C.card := by
  simpa [partitionOccupation] using sum_card_fiberwise_eq_card_filter C univ π

omit [DecidableEq ι] in
/-- Equal block sizes count every point exactly once. -/
theorem partition_card (π : ι → κ) (b : ℕ)
    (hcard : ∀ k, (partitionFiber π k).card = b) :
    Fintype.card ι = Fintype.card κ * b := by
  have h := partitionOccupation_sum π (univ : Finset ι)
  change (∑ k, (partitionFiber π k).card) = Fintype.card ι at h
  simp only [hcard, sum_const, card_univ, smul_eq_mul] at h
  exact h.symm

/-- The centered projector is a sum of centered characteristic forms. -/
def blockProjector (π : ι → κ) (b : ℕ) : Matrix ι ι ℝ :=
  (1/(b:ℝ)) • ∑ k, chargeMatrix (partitionFiber π k) ((b:ℝ)/Fintype.card ι)

theorem blockProjector_posSemidef (π : ι → κ) (b : ℕ) :
    (blockProjector π b).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity)
  exact Matrix.posSemidef_sum univ (fun k _ => chargeMatrix_posSemidef _ _)

omit [DecidableEq ι] in
private theorem partition_card_pos [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) : 0 < Fintype.card ι := by
  rw [partition_card π b hcard]
  exact Nat.mul_pos Fintype.card_pos hb

/-- The usual entry formula: averaging inside each block, with the constant
line subtracted. -/
theorem blockProjector_apply [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (i j : ι) :
    blockProjector π b i j =
      (if π i = π j then 1/(b:ℝ) else 0) - 1/Fintype.card ι := by
  let t : ℝ := (b:ℝ)/Fintype.card ι
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by
    exact_mod_cast (partition_card_pos π hb hcard).ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc : (Fintype.card ι:ℝ) = Fintype.card κ * (b:ℝ) := by
    exact_mod_cast partition_card π b hcard
  have hterm (k : κ) :
      subsetCharge (partitionFiber π k) t i * subsetCharge (partitionFiber π k) t j =
        (if π i = k then (if π j = k then (1:ℝ) else 0) else 0) -
          (if π i = k then (1:ℝ) else 0)*t -
          (if π j = k then (1:ℝ) else 0)*t + t^2 := by
    by_cases hi : π i = k <;> by_cases hj : π j = k <;>
      simp [subsetCharge,hi,hj] <;> ring
  simp only [blockProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, chargeMatrix]
  change (1/(b:ℝ)) * (∑ k, subsetCharge (partitionFiber π k) t i *
    subsetCharge (partitionFiber π k) t j) = _
  simp_rw [hterm]
  simp only [sum_add_distrib, sum_sub_distrib, ←sum_mul, sum_const, card_univ,
    nsmul_eq_mul]
  simp only [Fintype.sum_ite_eq]
  dsimp [t]
  by_cases hij : π i = π j
  · simp only [hij, if_true]
    rw [hc]
    field_simp; ring
  · have hji : π j ≠ π i := Ne.symm hij
    simp only [hij,hji,if_false]
    rw [hc]
    field_simp; ring

/-- The all-ones vector lies in the kernel of the block projector. -/
theorem blockProjector_row_zero [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (i : ι) :
    ∑ j, blockProjector π b i j = 0 := by
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by
    exact_mod_cast (partition_card_pos π hb hcard).ne'
  simp only [blockProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ←mul_sum]
  rw [sum_comm]
  have hm (k : κ) : ((partitionFiber π k).card:ℝ) =
      ((b:ℝ)/Fintype.card ι)*Fintype.card ι := by
    rw [hcard,div_mul_cancel₀ _ hn]
  simp only [chargeMatrix_row_zero _ _ (hm _),sum_const_zero,mul_zero]

/-- The trace is the number of blocks minus one. -/
theorem blockProjector_trace [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) :
    (blockProjector π b).trace = (Fintype.card κ:ℝ)-1 := by
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by
    exact_mod_cast (partition_card_pos π hb hcard).ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc : (Fintype.card ι:ℝ) = Fintype.card κ * (b:ℝ) := by
    exact_mod_cast partition_card π b hcard
  change (∑ i, blockProjector π b i i) = _
  simp only [blockProjector_apply π hb hcard,if_true,sum_const,card_univ,nsmul_eq_mul]
  rw [hc]
  field_simp

/-- The matrix is an idempotent; together with its proved symmetry this
identifies it as the orthogonal projector onto centered block-constant vectors. -/
theorem blockProjector_idempotent [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) :
    blockProjector π b * blockProjector π b = blockProjector π b := by
  let Q := blockProjector π b
  have hsym (i j : ι) : Q i j = Q j i := by
    simp only [Q,blockProjector_apply π hb hcard,eq_comm]
  have hcol (j : ι) : ∑ k, Q k j = 0 := by
    simp_rw [hsym _ j]
    exact blockProjector_row_zero π hb hcard j
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  ext i j
  change (∑ k, Q i k * Q k j) = Q i j
  have hterm (k : ι) : Q i k * Q k j =
      (1/(b:ℝ)) * (if π k = π i then Q i j else 0) -
        (1/Fintype.card ι)*Q k j := by
    have he : Q i k = (if π i = π k then 1/(b:ℝ) else 0) - 1/Fintype.card ι :=
      blockProjector_apply π hb hcard i k
    rw [he]
    by_cases hk : π k = π i
    · have hQ : Q k j = Q i j := by simp only [Q,blockProjector_apply π hb hcard,hk]
      simp only [hk,if_true,hQ]
      ring
    · simp only [hk,Ne.symm hk,if_false,mul_zero]
      ring
  simp_rw [hterm]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,hcol,mul_zero,sub_zero]
  have hsum : (∑ k, if π k = π i then Q i j else 0) = (b:ℝ)*Q i j := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    change ((partitionFiber π (π i)).card:ℝ)*Q i j = _
    rw [hcard]
  rw [hsum]
  field_simp

/-- A partition with at least two blocks gives a nonzero projector. -/
theorem blockProjector_ne_zero [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (ha : 2 ≤ Fintype.card κ) :
    blockProjector π b ≠ 0 := by
  intro hzero
  have h := blockProjector_trace π hb hcard
  rw [hzero,Matrix.trace_zero] at h
  have ha' : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast ha
  linarith

/-- An equivariant block labeling makes the projector invariant. -/
theorem blockProjector_invariant [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (hπ : ∀ i, π (σ i) = τ (π i)) (i j : ι) :
    blockProjector π b (σ i) (σ j) = blockProjector π b i j := by
  simp only [blockProjector_apply π hb hcard,hπ,Equiv.apply_eq_iff_eq]

omit [DecidableEq κ] in
/-- Linearity of the packet mass in a finite sum of matrices. -/
theorem blockMass_sum_smul (Q : κ → Matrix ι ι ℝ) (c : ℝ) (C : Finset ι) :
    blockMass (c • ∑ k, Q k) C = c * ∑ k, blockMass (Q k) C := by
  have hterm (i j : ι) :
      (if i ∈ C ∧ j ∈ C then c * ∑ k, Q k i j else 0) =
        c * ∑ k, if i ∈ C ∧ j ∈ C then Q k i j else 0 := by
    by_cases h : i ∈ C ∧ j ∈ C <;> simp [h]
  simp only [blockMass,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw [hterm]
  simp only [←mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ k, ∑ j, if i ∈ C ∧ j ∈ C then Q k i j else 0 := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = _ := sum_comm

/-- The packet mass is the variance of its occupations among the blocks. -/
theorem blockProjector_blockMass [Nonempty κ] (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (C : Finset ι) :
    blockMass (blockProjector π b) C =
      (∑ k, (partitionOccupation π C k:ℝ)^2)/(b:ℝ) - (C.card:ℝ)^2/Fintype.card ι := by
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by
    exact_mod_cast (partition_card_pos π hb hcard).ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc : (Fintype.card ι:ℝ) = Fintype.card κ * (b:ℝ) := by
    exact_mod_cast partition_card π b hcard
  have hC (k : κ) : ((partitionFiber π k) ∩ C).card = partitionOccupation π C k := by
    congr 1
    ext i
    simp [and_comm]
  rw [blockProjector,blockMass_sum_smul]
  simp_rw [chargeMatrix_blockMass,hC]
  have ht (k : κ) : ((partitionOccupation π C k:ℝ) -
      (b:ℝ)/Fintype.card ι*C.card)^2 = (partitionOccupation π C k:ℝ)^2 -
        2*((b:ℝ)/Fintype.card ι*C.card)*(partitionOccupation π C k) +
        ((b:ℝ)/Fintype.card ι*C.card)^2 := by ring
  simp_rw [ht]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have hs : (∑ k, (partitionOccupation π C k:ℝ)) = C.card := by
    exact_mod_cast partitionOccupation_sum π C
  rw [hs]
  rw [hc]
  field_simp
  ring

/-- The sharp integral occupation bound, applied to a uniform block
partition. When an order-`P` inertia element fixes the blocks, each
occupation is `P*t k`; Euclidean division of the sum of the `t k` gives
exactly the remainder term in the general projector proposition. -/
theorem blockProjector_occupation_imbalance [Nonempty κ]
    (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (C : Finset ι)
    (P u r : ℤ) (t : κ → ℤ)
    (hocc : ∀ k, (partitionOccupation π C k:ℤ) = P*t k)
    (ht : ∑ k, t k = Fintype.card κ*u+r) :
    (P:ℝ)^2*r*((Fintype.card κ:ℝ)-r)/Fintype.card ι ≤
      blockMass (blockProjector π b) C := by
  let e := (Fintype.equivFin κ).symm
  have ht' : ∑ i, t (e i) = Fintype.card κ*u+r := by
    rw [Equiv.sum_comp]
    exact ht
  have heq : (∑ i, (t (e i))^2) = ∑ k, (t k)^2 :=
    e.sum_comp (fun k => (t k)^2)
  have hv : r*(Fintype.card κ-r) ≤
      Fintype.card κ*(∑ k, (t k)^2) - (∑ k, t k)^2 := by
    simpa only [heq,Equiv.sum_comp] using
      Laguerre.block_occupation_variance (fun i => t (e i)) u r ht'
  have hv' : (r:ℝ)*((Fintype.card κ:ℝ)-r) ≤
      Fintype.card κ*(∑ k, (t k:ℝ)^2) - (∑ k, (t k:ℝ))^2 := by
    exact_mod_cast hv
  have hocc' (k : κ) : (partitionOccupation π C k:ℝ) = (P:ℝ)*(t k:ℝ) := by
    exact_mod_cast hocc k
  have hN : (C.card:ℝ) = (P:ℝ)*(∑ k, (t k:ℝ)) := by
    calc
      _ = ∑ k, (partitionOccupation π C k:ℝ) := by
        exact_mod_cast (partitionOccupation_sum π C).symm
      _ = _ := by simp_rw [hocc']; rw [←mul_sum]
  have hsq : (∑ k, (partitionOccupation π C k:ℝ)^2) =
      (P:ℝ)^2 * ∑ k, (t k:ℝ)^2 := by
    simp_rw [hocc',mul_pow]
    rw [←mul_sum]
  have hn : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast partition_card_pos π hb hcard
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc : (Fintype.card ι:ℝ) = Fintype.card κ*(b:ℝ) := by
    exact_mod_cast partition_card π b hcard
  have he : blockMass (blockProjector π b) C =
      ((Fintype.card κ:ℝ)*(∑ k, (partitionOccupation π C k:ℝ)^2) -
        (C.card:ℝ)^2)/Fintype.card ι := by
    rw [blockProjector_blockMass π hb hcard,hc]
    field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [hsq,hN]
  have hvP := mul_le_mul_of_nonneg_left hv' (sq_nonneg (P:ℝ))
  nlinarith only [hvP]

/-- Divisible occupations give the sharp bound with the actual Euclidean
remainder; the quotient variables are constructed in the proof. -/
theorem blockProjector_imbalance_of_dvd [Nonempty κ]
    (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) (C : Finset ι)
    {P : ℕ} (hP : 0 < P) (hdiv : ∀ k, P ∣ partitionOccupation π C k) :
    let r := (C.card/P) % Fintype.card κ
    (P:ℝ)^2*r*((Fintype.card κ:ℝ)-r)/Fintype.card ι ≤
      blockMass (blockProjector π b) C := by
  let T : κ → ℕ := fun k => partitionOccupation π C k / P
  have hT (k : κ) : partitionOccupation π C k = P*T k :=
    (Nat.mul_div_cancel' (hdiv k)).symm
  have hN : C.card = P*∑ k, T k := by
    rw [←partitionOccupation_sum π C]
    simp_rw [hT]
    rw [mul_sum]
  have hL : ∑ k, T k = C.card/P := by
    rw [hN,Nat.mul_div_cancel_left _ hP]
  have hq : ∑ k, T k = Fintype.card κ*(C.card/P/Fintype.card κ) +
      (C.card/P)%Fintype.card κ := by
    rw [hL]
    simpa only [Nat.add_comm] using (Nat.mod_add_div (C.card/P) (Fintype.card κ)).symm
  exact blockProjector_occupation_imbalance π hb hcard C P
    (C.card/P/Fintype.card κ) ((C.card/P)%Fintype.card κ) (fun k => (T k:ℤ))
    (fun k => by exact_mod_cast hT k) (by exact_mod_cast hq)

omit [Fintype κ] [DecidableEq ι] in
/-- A positive common fiber size forces the labeling to be surjective. -/
theorem partition_surjective (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) : Function.Surjective π := by
  intro k
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (partitionFiber π k).card by rw [hcard]; exact hb)
  exact ⟨i,(mem_partitionFiber π k i).mp hi⟩

/-- Every nontrivial cycle of a permutation killed by a prime has prime
length, so its moved-point count is divisible by that prime. -/
theorem prime_dvd_support_card {p : ℕ} (hp : p.Prime) (σ : Equiv.Perm ι)
    (hpow : σ^p = 1) : p ∣ σ.support.card := by
  rw [← Equiv.Perm.sum_cycleType]
  apply Multiset.dvd_sum
  intro k hk
  have hd : k ∣ p := (Equiv.Perm.dvd_of_mem_cycleType hk).trans
    (orderOf_dvd_of_pow_eq_one hpow)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact ((Equiv.Perm.one_lt_of_mem_cycleType hk).ne h.symm).elim
  · rw [h]

/-- A prime-order element fixing the block labels has prime-divisible
occupation in each block of its support. -/
theorem prime_dvd_partitionOccupation (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    {p : ℕ} (hp : p.Prime) (hfew : Fintype.card κ < p)
    (σ : Equiv.Perm ι) (hpow : σ^p = 1)
    (τ : Equiv.Perm κ) (hπ : Function.Semiconj π σ τ) (k : κ) :
    p ∣ partitionOccupation π σ.support k := by
  have hτpow : τ^p = 1 := by
    ext k
    obtain ⟨i,rfl⟩ := partition_surjective π hb hcard k
    have h := hπ.iterate_right p i
    simpa only [Equiv.Perm.iterate_eq_pow,hpow,Equiv.Perm.one_apply] using h.symm
  have hτ : τ = 1 := Laguerre.perm_eq_one_of_prime_power_eq_one hp hfew τ hτpow
  have hlabel (i : ι) : π (σ i) = π i := by
    simpa only [hτ,Equiv.Perm.one_apply] using hπ i
  have hfiber (i : ι) : π (σ i) = k ↔ π i = k := by rw [hlabel]
  let σk : Equiv.Perm {i // π i = k} := σ.subtypePerm hfiber
  have hpowk : σk^p = 1 := by
    ext i : 1
    apply Subtype.ext
    change (((σ.subtypePerm hfiber ^ p) i : {i // π i = k}) : ι) = i.val
    simp only [Equiv.Perm.subtypePerm_pow,Equiv.Perm.subtypePerm_apply,hpow,Equiv.Perm.one_apply]
  have hmem (i : {i // π i = k}) : i ∈ σk.support ↔ i.val ∈ σ.support := by
    simp only [Equiv.Perm.mem_support]
    constructor
    · intro h he
      apply h
      exact Subtype.ext he
    · intro h he
      exact h (congrArg Subtype.val he)
  have heq : σk.support.card = partitionOccupation π σ.support k := by
    unfold partitionOccupation
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨(hmem i).mp hi,i.property⟩
    · intro i _ j _ hij
      exact Subtype.ext hij
    · intro i hi
      obtain ⟨hi,hik⟩ := mem_filter.mp hi
      exact ⟨⟨i,hik⟩,(hmem ⟨i,hik⟩).mpr hi,rfl⟩
  rw [←heq]
  exact prime_dvd_support_card hp σk hpowk

/-- If the block size is smaller than a prime, a permutation killed by
that prime moves whole orbits of blocks. Its support size is divisible by
the product of the block size and the prime. -/
theorem blockSize_mul_prime_dvd_support (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    {p : ℕ} (hp : p.Prime) (hsmall : b < p)
    (σ : Equiv.Perm ι) (hpow : σ^p = 1)
    (τ : Equiv.Perm κ) (hπ : Function.Semiconj π σ τ) :
    b*p ∣ σ.support.card := by
  have hτpow : τ^p = 1 := by
    ext k
    obtain ⟨i,rfl⟩ := partition_surjective π hb hcard k
    have h := hπ.iterate_right p i
    simpa only [Equiv.Perm.iterate_eq_pow,hpow,Equiv.Perm.one_apply] using h.symm
  have hocc (k : κ) : partitionOccupation π σ.support k =
      if τ k = k then 0 else b := by
    by_cases hfix : τ k = k
    · rw [if_pos hfix]
      have hfiber (i : ι) : π (σ i) = k ↔ π i = k := by
        calc
          _ ↔ τ (π i) = τ k := by rw [hπ i,hfix]
          _ ↔ _ := τ.injective.eq_iff
      let σk : Equiv.Perm {i // π i = k} := σ.subtypePerm hfiber
      have hpowk : σk^p = 1 := by
        ext i : 1
        apply Subtype.ext
        change (((σ.subtypePerm hfiber ^ p) i : {i // π i = k}) : ι) = i.val
        simp only [Equiv.Perm.subtypePerm_pow,Equiv.Perm.subtypePerm_apply,hpow,Equiv.Perm.one_apply]
      have hsize : Fintype.card {i // π i = k} < p := by
        rw [Fintype.card_subtype]
        exact (hcard k) ▸ hsmall
      have hσk : σk = 1 := Laguerre.perm_eq_one_of_prime_power_eq_one hp hsize σk hpowk
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hik⟩ := mem_filter.mp hi
      have hpoint : σ i = i := congrArg Subtype.val (Equiv.congr_fun hσk ⟨i,hik⟩)
      exact (Equiv.Perm.mem_support.mp hi) hpoint
    · rw [if_neg hfix]
      have he : (σ.support.filter (π · = k)) = partitionFiber π k := by
        ext i
        simp only [mem_filter,Equiv.Perm.mem_support,mem_partitionFiber]
        constructor
        · exact And.right
        · intro hik
          refine ⟨?_,hik⟩
          intro hσ
          have ht := hπ i
          rw [hσ,hik] at ht
          exact hfix ht.symm
      exact (congrArg Finset.card he).trans (hcard k)
  have hN : σ.support.card = b*τ.support.card := by
    calc
      _ = ∑ k, partitionOccupation π σ.support k := (partitionOccupation_sum π _).symm
      _ = ∑ k, if τ k = k then 0 else b := by simp only [hocc]
      _ = ∑ k ∈ τ.support, b := by
        rw [Equiv.Perm.support,Finset.sum_filter]
        simp only [ite_not]
      _ = _ := by simp [mul_comm]
  obtain ⟨m,hm⟩ := prime_dvd_support_card hp τ hτpow
  refine ⟨m,?_⟩
  rw [hN,hm]
  ring

/-- The sharp projector imbalance when a prime-order permutation has the
packet as its exact support and there are fewer blocks than that prime. -/
theorem blockProjector_prime_support_imbalance [Nonempty κ]
    (π : ι → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    {p : ℕ} (hp : p.Prime) (hfew : Fintype.card κ < p)
    (σ : Equiv.Perm ι) (hpow : σ^p = 1)
    (τ : Equiv.Perm κ) (hπ : Function.Semiconj π σ τ) :
    let r := (σ.support.card/p) % Fintype.card κ
    (p:ℝ)^2*r*((Fintype.card κ:ℝ)-r)/Fintype.card ι ≤
      blockMass (blockProjector π b) σ.support :=
  blockProjector_imbalance_of_dvd π hb hcard σ.support hp.pos
    (prime_dvd_partitionOccupation π hb hcard hp hfew σ hpow τ hπ)

end Laguerre.Energy

namespace Laguerre.Adelic

open Finset Polynomial Energy
open scoped Classical

variable {E κ : Type*} [Field E] [Algebra ℚ E] [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- The exact local energy of a uniform block partition at a Laguerre node. -/
theorem block_node_weightedEnergy (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    (π : (H n (s:ℚ)).rootSet E → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b) :
    weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (blockProjector π b) p.val =
      (((s+j).factorization p.val:ℝ)/(n-j:ℕ)) *
        ((∑ k, (partitionOccupation π (nodePacket v p n s) k:ℝ)^2)/(b:ℝ) -
          (n-j:ℕ)^2/(n:ℝ)) * Real.log p.val := by
  have hsplit' : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  have hroots : Fintype.card ((H n (s:ℚ)).rootSet E) = n := by
    simpa only [natDegree_H] using
      Polynomial.card_rootSet_eq_natDegree (laguerre_separable n hs) hsplit'
  rw [node_packet_weightedEnergy v p hnp hs hj hnode hsplit]
  apply congrArg (fun z : ℝ => (((s+j).factorization p.val:ℝ)/(n-j:ℕ))*z*Real.log p.val)
  simpa only [nodePacket_card v p hnp hs hj hnode hsplit,hroots] using
    blockProjector_blockMass π hb hcard (nodePacket v p n s)

/-- The uniform global upper bound for a Galois-invariant block partition.
All arithmetic, separation, and matrix positivity hypotheses have been
proved; only the partition and its equivariant action are supplied. -/
theorem block_energy_budget [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (j : E →ₐ[ℚ] ℂ)
    (π : (H n (s:ℚ)).rootSet E → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (hπ : ∀ σ : E ≃ₐ[ℚ] E, ∃ τ : Equiv.Perm κ,
      ∀ a, π (permuteRoots (H n (s:ℚ)) σ a) = τ (π a)) :
    (∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (blockProjector π b) p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
        (blockProjector π b) p = 0) ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (blockProjector π b) p) ≤
        ((Fintype.card κ:ℝ)-1) *
          ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  have hinv (σ : E ≃ₐ[ℚ] E) (a c : (H n (s:ℚ)).rootSet E) :
      blockProjector π b (permuteRoots (H n (s:ℚ)) σ a)
        (permuteRoots (H n (s:ℚ)) σ c) = blockProjector π b a c := by
    obtain ⟨τ,hτ⟩ := hπ σ
    exact blockProjector_invariant π hb hcard _ τ hτ a c
  obtain ⟨hpos,S,hS,hout,hbound⟩ := laguerre_matrix_energy_budget v hn hs hu j
    (blockProjector π b) (blockProjector_posSemidef π b)
    (blockProjector_row_zero π hb hcard) hinv
  refine ⟨hpos,S,hS,hout,?_⟩
  simpa only [blockProjector_trace π hb hcard] using hbound

/-- The complete block-energy criterion at any finite set of distinct
large primes. An explicit packet occupation sum cannot exceed the global
budget. Thus any larger lower bound rules out the proposed block system. -/
theorem block_packet_energy_bound [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (ι : E →ₐ[ℚ] ℂ)
    (hsplit : (H n (s:E)).Splits)
    (π : (H n (s:ℚ)).rootSet E → κ) {b : ℕ} (hb : 0 < b)
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (hπ : ∀ σ : E ≃ₐ[ℚ] E, ∃ τ : Equiv.Perm κ,
      ∀ a, π (permuteRoots (H n (s:ℚ)) σ a) = τ (π a))
    (T : Finset Nat.Primes) (j : Nat.Primes → ℕ)
    (hTn : ∀ p ∈ T, n < p.val) (hTj : ∀ p ∈ T, j p < n)
    (hnode : ∀ p ∈ T, p.val ∣ s+j p) :
    (∑ p ∈ T, (((s+j p).factorization p.val:ℝ)/(n-j p:ℕ)) *
        ((∑ k, (partitionOccupation π (nodePacket v p n s) k:ℝ)^2)/(b:ℝ) -
          (n-j p:ℕ)^2/(n:ℝ)) * Real.log p.val) ≤
      ((Fintype.card κ:ℝ)-1) *
        ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  have hs0 : 0 < s := by omega
  obtain ⟨hpos,S,_,hout,hbound⟩ := block_energy_budget v hn hs hu ι π hb hcard hπ
  let F := weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (blockProjector π b)
  have heq : (∑ p ∈ T, (((s+j p).factorization p.val:ℝ)/(n-j p:ℕ)) *
        ((∑ k, (partitionOccupation π (nodePacket v p n s) k:ℝ)^2)/(b:ℝ) -
          (n-j p:ℕ)^2/(n:ℝ)) * Real.log p.val) = ∑ p ∈ T, F p.val := by
    apply sum_congr rfl
    intro p hp
    exact (block_node_weightedEnergy v p (hTn p hp) hs0 (hTj p hp)
      (hnode p hp) hsplit π hb hcard).symm
  rw [heq]
  apply le_trans _ hbound
  let U := T.image (fun p : Nat.Primes => p.val)
  have him : (∑ p ∈ U, F p) = ∑ p ∈ T, F p.val :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
  have h₁ : (∑ p ∈ U, F p) ≤ ∑ p ∈ U ∪ S, F p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => hpos p)
  have h₂ : (∑ p ∈ S, F p) = ∑ p ∈ U ∪ S, F p :=
    sum_subset subset_union_right (fun p _ hp => hout p hp)
  exact him.symm.trans_le (h₁.trans_eq h₂.symm)

end Laguerre.Adelic
