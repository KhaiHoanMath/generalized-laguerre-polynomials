import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed points in a Cartesian permutation action

This proves the elementary `cartesian-fixed` lemma from the manuscript.
The coordinate action is written explicitly, so the result applies to
every subgroup of a product-action wreath product without any assumptions
on the groups in its individual coordinates.
-/

namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Fixed tuples for a coordinate permutation and a family of letter
permutations. Changing the convention for the inverse coordinate permutation
does not affect any of the counting conclusions below. -/
abbrev CartesianFixedTuples (π : Perm ι) (σ : ι → Perm α) :=
  {x : ι → α // ∀i, σ i (x (π i))=x i}

/-- Number of fixed tuples of the Cartesian action. -/
noncomputable def cartesianFixedCount (π : Perm ι) (σ : ι → Perm α) : ℕ :=
  Fintype.card (CartesianFixedTuples π σ)

/-- The fixed-letter count of a permutation on one coordinate. -/
noncomputable def letterFixedCount (τ : Perm α) : ℕ :=
  Fintype.card {x : α // τ x=x}

theorem letterFixedCount_le (τ : Perm α) : letterFixedCount τ ≤ Fintype.card α :=
  Fintype.card_subtype_le _

/-- Omitting a moved coordinate is injective on the fixed tuples: the
fixed-point equation recovers it from a different coordinate. -/
theorem cartesianFixedCount_le_pow_of_moved_coordinate
    (π : Perm ι) (σ : ι → Perm α) {i : ι} (hi : π i≠i) :
    cartesianFixedCount π σ ≤ (Fintype.card α)^(Fintype.card ι-1) := by
  let f : CartesianFixedTuples π σ → ({j : ι // j≠i} → α) :=
    fun x j => x.val j.val
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    by_cases hji : j=i
    · subst j
      calc
        x.val i = σ i (x.val (π i)) := (x.property i).symm
        _ = σ i (y.val (π i)) := congrArg (σ i) (congrFun h ⟨π i,hi⟩)
        _ = y.val i := y.property i
    · exact congrFun h ⟨j,hji⟩
  have hc : Fintype.card {j : ι // j≠i}=Fintype.card ι-1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simpa only [cartesianFixedCount, Fintype.card_fun,hc] using
    Fintype.card_le_of_injective f hf

/-- A nontrivial coordinate permutation fixes at most half the tuples. -/
theorem twice_cartesianFixedCount_le_of_coordinate_ne_one
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α) (hπ : π≠1) :
    2*cartesianFixedCount π σ ≤ (Fintype.card α)^(Fintype.card ι) := by
  obtain ⟨i,hi⟩ : ∃i,π i≠i := by
    by_contra! h
    exact hπ (Equiv.ext h)
  have ha : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc := cartesianFixedCount_le_pow_of_moved_coordinate π σ hi
  calc
    _ ≤ 2*(Fintype.card α)^(Fintype.card ι-1) := Nat.mul_le_mul_left _ hc
    _ ≤ (Fintype.card α)*(Fintype.card α)^(Fintype.card ι-1) := Nat.mul_le_mul_right _ hm
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel ha]

/-- A fixed-point ratio at least `15/16` forces the coordinate permutation
to be the identity. -/
theorem coordinate_eq_one_of_many_fixed
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι) ≤ 16*cartesianFixedCount π σ) :
    π=1 := by
  by_contra hπ
  have hhalf := twice_cartesianFixedCount_le_of_coordinate_ne_one π σ hm hπ
  have hpos : 0<(Fintype.card α)^(Fintype.card ι) := pow_pos (by omega) _
  omega

/-- In the base group, each coordinate can be chosen independently. -/
theorem cartesianFixedCount_one (σ : ι → Perm α) :
    cartesianFixedCount 1 σ = ∏ i,letterFixedCount (σ i) := by
  let e : CartesianFixedTuples 1 σ ≃ (∀i,{x : α // σ i x=x}) :=
    { toFun := fun x i => ⟨x.val i, by simpa using x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  exact (Fintype.card_congr e).trans Fintype.card_pi

/-- Every coordinate fixes at least `15/16` of its letters if the entire
base-group element fixes that proportion of the tuples. -/
theorem fifteen_mul_card_le_sixteen_mul_letterFixedCount
    (σ : ι → Perm α) (hm : 0<Fintype.card α)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι) ≤ 16*cartesianFixedCount 1 σ)
    (i : ι) : 15*Fintype.card α ≤ 16*letterFixedCount (σ i) := by
  have hprod : ∏ j∈(univ:Finset ι).erase i,letterFixedCount (σ j) ≤
      (Fintype.card α)^(Fintype.card ι-1) := by
    calc
      _ ≤ ∏ _j∈(univ:Finset ι).erase i,Fintype.card α :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => letterFixedCount_le (σ j))
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ]
  have he : cartesianFixedCount 1 σ = letterFixedCount (σ i)*
      ∏ j∈(univ:Finset ι).erase i,letterFixedCount (σ j) := by
    rw [cartesianFixedCount_one,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    simp only [sdiff_singleton_eq_erase]
  have ha : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (Fintype.card α)^(Fintype.card ι)=
      Fintype.card α*(Fintype.card α)^(Fintype.card ι-1) := by
    rw [←pow_succ',Nat.sub_add_cancel ha]
  have hmul : (15*Fintype.card α)*(Fintype.card α)^(Fintype.card ι-1) ≤
      (16*letterFixedCount (σ i))*(Fintype.card α)^(Fintype.card ι-1) := by
    calc
      _ = 15*(Fintype.card α)^(Fintype.card ι) := by rw [hpow,Nat.mul_assoc]
      _ ≤ _ := hfixed
      _ ≤ _ := by rw [he]; nlinarith [Nat.mul_le_mul_left (16*letterFixedCount (σ i)) hprod]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hm _)

/-- Full Cartesian fixed-point lemma: the fixed count factors into large
coordinate fixed counts. -/
theorem cartesian_fixed_point_factorization
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι) ≤ 16*cartesianFixedCount π σ) :
    π=1 ∧ cartesianFixedCount π σ=∏i,letterFixedCount (σ i) ∧
      ∀i,15*Fintype.card α≤16*letterFixedCount (σ i) ∧
        letterFixedCount (σ i)≤Fintype.card α := by
  have hπ := coordinate_eq_one_of_many_fixed π σ hm hfixed
  subst π
  exact ⟨rfl,cartesianFixedCount_one σ,fun i =>
    ⟨fifteen_mul_card_le_sixteen_mul_letterFixedCount σ (by omega) hfixed i,
      letterFixedCount_le (σ i)⟩⟩

/-- The fixed-point count has a divisor in `(m/2,m]`, written without
fractions as `m<2*d`. This is the exact elementary input for the later
divisor-distribution argument. -/
theorem exists_large_divisor_of_cartesian_fixed_count
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α)
    (ha : 0<Fintype.card ι)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι) ≤ 16*cartesianFixedCount π σ) :
    ∃d:ℕ,d∣cartesianFixedCount π σ ∧ Fintype.card α<2*d ∧ d≤Fintype.card α := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ha
  obtain ⟨_,he,hbounds⟩ := cartesian_fixed_point_factorization π σ hm hfixed
  refine ⟨letterFixedCount (σ i),?_,?_,(hbounds i).2⟩
  · rw [he]
    exact dvd_prod_of_mem _ (mem_univ i)
  · have h := (hbounds i).1
    omega

end Laguerre.Primitive
