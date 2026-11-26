import Laguerre.PrimitiveCartesian

/-!
# Common fixed points of a family of Cartesian permutations

The Cartesian divisor argument also applies to a whole inertia subgroup.
It is enough that its common fixed set has size at least `15/16` of the
degree. No generator or cyclicity assumption is needed. We state the finite
result for an arbitrary family, which includes every subgroup action.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

variable {G ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Tuples fixed by every member of the given family. -/
abbrev CartesianCommonFixedTuples (π : G → Perm ι) (σ : G → ι → Perm α) :=
  {x : ι → α // ∀g i,σ g i (x (π g i))=x i}

/-- The common fixed-point count of a family of Cartesian permutations. -/
def cartesianCommonFixedCount (π : G → Perm ι) (σ : G → ι → Perm α) : ℕ :=
  Fintype.card (CartesianCommonFixedTuples π σ)

/-- Number of letters fixed by every member of a family in one coordinate. -/
def commonLetterFixedCount (σ : G → Perm α) : ℕ :=
  Fintype.card {x : α // ∀g,σ g x=x}

omit [DecidableEq α] in
theorem commonLetterFixedCount_le (σ : G → Perm α) :
    commonLetterFixedCount σ≤Fintype.card α := Fintype.card_subtype_le _

/-- Every common fixed tuple is fixed by each individual member. -/
theorem cartesianCommonFixedCount_le_member
    (π : G → Perm ι) (σ : G → ι → Perm α) (g : G) :
    cartesianCommonFixedCount π σ≤cartesianFixedCount (π g) (σ g) := by
  let f : CartesianCommonFixedTuples π σ → CartesianFixedTuples (π g) (σ g) :=
    fun x => ⟨x.val,x.property g⟩
  apply Fintype.card_le_of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : CartesianFixedTuples (π g) (σ g) => z.val) h

/-- A large common fixed set forces every coordinate permutation to be
the identity. The family need not be cyclic or even a group. -/
theorem coordinate_eq_one_of_many_common_fixed
    (π : G → Perm ι) (σ : G → ι → Perm α) (hm : 2≤Fintype.card α)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι)≤16*cartesianCommonFixedCount π σ) :
    ∀g,π g=1 := by
  intro g
  apply coordinate_eq_one_of_many_fixed (π g) (σ g) hm
  exact hfixed.trans (Nat.mul_le_mul_left 16 (cartesianCommonFixedCount_le_member π σ g))

omit [DecidableEq α] in
/-- In the base group, the common fixed points still factor coordinatewise. -/
theorem cartesianCommonFixedCount_one (σ : G → ι → Perm α) :
    cartesianCommonFixedCount (fun _ => 1) σ=∏i,commonLetterFixedCount (fun g=>σ g i) := by
  let e : CartesianCommonFixedTuples (fun _ => 1) σ ≃
      (∀i,{x : α // ∀g,σ g i x=x}) :=
    { toFun := fun x i => ⟨x.val i,fun g => by simpa using x.property g i⟩
      invFun := fun x => ⟨fun i=>(x i).val,fun g i=>(x i).property g⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  exact (Fintype.card_congr e).trans Fintype.card_pi

/-- A large product of nonnegative integer factors forces every factor
to have the same relative lower bound. -/
theorem coordinate_lower_bound_of_large_product
    (a : ι → ℕ) {m : ℕ} (hm : 0<m) (ha : ∀i,a i≤m)
    (hprod : 15*m^(Fintype.card ι)≤16*∏i,a i) (i : ι) : 15*m≤16*a i := by
  have hrest : ∏j∈(univ:Finset ι).erase i,a j≤m^(Fintype.card ι-1) := by
    calc
      _ ≤ ∏_j∈(univ:Finset ι).erase i,m := prod_le_prod (fun _ _=>Nat.zero_le _) (fun j _=>ha j)
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ]
  have hcard : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hp : m^(Fintype.card ι)=m*m^(Fintype.card ι-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hcard]
  have he : (∏j,a j)=a i*∏j∈(univ:Finset ι).erase i,a j := by
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    simp only [sdiff_singleton_eq_erase]
  have hmul : (15*m)*m^(Fintype.card ι-1)≤(16*a i)*m^(Fintype.card ι-1) := by
    rw [hp,he] at hprod
    nlinarith [Nat.mul_le_mul_left (16*a i) hrest]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hm _)

/-- Complete common-fixed-set factorization and coordinate bounds. -/
theorem cartesian_common_fixed_point_factorization
    (π : G → Perm ι) (σ : G → ι → Perm α) (hm : 2≤Fintype.card α)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι)≤16*cartesianCommonFixedCount π σ) :
    (∀g,π g=1) ∧
    cartesianCommonFixedCount π σ=∏i,commonLetterFixedCount (fun g=>σ g i) ∧
    ∀i,15*Fintype.card α≤16*commonLetterFixedCount (fun g=>σ g i) ∧
      commonLetterFixedCount (fun g=>σ g i)≤Fintype.card α := by
  have hπ := coordinate_eq_one_of_many_common_fixed π σ hm hfixed
  have hπfun : π=(fun _=>1) := funext hπ
  have he : cartesianCommonFixedCount π σ=∏i,commonLetterFixedCount (fun g=>σ g i) := by
    rw [hπfun,cartesianCommonFixedCount_one]
  refine ⟨hπ,he,fun i=>⟨?_,commonLetterFixedCount_le _⟩⟩
  apply coordinate_lower_bound_of_large_product _ (by omega)
    (fun j=>commonLetterFixedCount_le (fun g=>σ g j))
  rwa [←he]

/-- The common fixed count has a divisor in `(m/2,m]`. This version can be
applied to an entire inertia subgroup without finding a generator. -/
theorem exists_large_divisor_of_cartesian_common_fixed_count
    (π : G → Perm ι) (σ : G → ι → Perm α) (hm : 2≤Fintype.card α)
    (ha : 0<Fintype.card ι)
    (hfixed : 15*(Fintype.card α)^(Fintype.card ι)≤16*cartesianCommonFixedCount π σ) :
    ∃d:ℕ,d∣cartesianCommonFixedCount π σ ∧ Fintype.card α<2*d ∧ d≤Fintype.card α := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ha
  obtain ⟨_,he,hbounds⟩ := cartesian_common_fixed_point_factorization π σ hm hfixed
  refine ⟨commonLetterFixedCount (fun g=>σ g i),?_,?_,(hbounds i).2⟩
  · rw [he]
    exact dvd_prod_of_mem _ (mem_univ i)
  · have h := (hbounds i).1
    omega

end Laguerre.Primitive
