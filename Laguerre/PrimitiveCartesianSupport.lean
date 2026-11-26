import Laguerre.PrimitiveCartesian

/-!
# Minimum support in a Cartesian action

The explicit Cartesian permutations below have the usual wreath-product
action. A moved coordinate determines at least half the tuples, while a
nontrivial base permutation moves at least two letters in some coordinate.
Consequently no Cartesian action of degree greater than four with at least
two coordinates contains a permutation with support three.
-/

namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The actual permutation underlying the Cartesian fixed-point count. -/
def cartesianPerm (π : Perm ι) (σ : ι → Perm α) : Perm (ι → α) where
  toFun x i := σ i (x (π i))
  invFun y i := (σ (π.symm i)).symm (y (π.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
@[simp] theorem cartesianPerm_apply (π : Perm ι) (σ : ι → Perm α) (x : ι → α) (i : ι) :
    cartesianPerm π σ x i = σ i (x (π i)) := rfl

/-- Fixed letters and moved letters partition the underlying finite set. -/
theorem letterFixedCount_add_support (τ : Perm α) :
    letterFixedCount τ+τ.support.card=Fintype.card α := by
  rw [letterFixedCount,Fintype.card_subtype]
  have he : (univ:Finset α).filter (fun x => ¬τ x=x)=τ.support := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Perm.mem_support]
  simpa only [he,card_univ] using
    card_filter_add_card_filter_not (s:=(univ:Finset α)) (p:=fun x => τ x=x)

/-- The definition of the fixed count agrees with the support of the
actual Cartesian permutation. -/
theorem cartesianFixedCount_add_support (π : Perm ι) (σ : ι → Perm α) :
    cartesianFixedCount π σ+(cartesianPerm π σ).support.card =
      (Fintype.card α)^(Fintype.card ι) := by
  have he : letterFixedCount (cartesianPerm π σ)=cartesianFixedCount π σ := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => funext_iff)
  rw [←he]
  simpa only [Fintype.card_fun] using letterFixedCount_add_support (cartesianPerm π σ)

/-- Fixing all but one coordinate gives the elementary upper bound for
the fixed count of a base-group element. -/
theorem cartesianFixedCount_one_le_mul_pow (σ : ι → Perm α) (i : ι) :
    cartesianFixedCount 1 σ ≤ letterFixedCount (σ i)*
      (Fintype.card α)^(Fintype.card ι-1) := by
  have hprod : ∏ j∈(univ:Finset ι).erase i,letterFixedCount (σ j) ≤
      (Fintype.card α)^(Fintype.card ι-1) := by
    calc
      _ ≤ ∏ _j∈(univ:Finset ι).erase i,Fintype.card α :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => letterFixedCount_le (σ j))
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ]
  rw [cartesianFixedCount_one,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  simpa only [sdiff_singleton_eq_erase] using Nat.mul_le_mul_left (letterFixedCount (σ i)) hprod

/-- Every nontrivial base-group element moves at least two complete
coordinate fibers. -/
theorem two_mul_pow_le_support_of_base_ne_one (σ : ι → Perm α)
    (hσ : cartesianPerm 1 σ≠1) :
    2*(Fintype.card α)^(Fintype.card ι-1) ≤ (cartesianPerm 1 σ).support.card := by
  obtain ⟨i,hi⟩ : ∃i,σ i≠1 := by
    by_contra! h
    apply hσ
    ext x i
    simp [h i]
  have hmoved := Perm.two_le_card_support_of_ne_one hi
  have hletter := letterFixedCount_add_support (σ i)
  have hprod := cartesianFixedCount_one_le_mul_pow σ i
  have htotal := cartesianFixedCount_add_support (1:Perm ι) σ
  have ha : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (Fintype.card α)^(Fintype.card ι)=
      Fintype.card α*(Fintype.card α)^(Fintype.card ι-1) := by
    rw [←pow_succ',Nat.sub_add_cancel ha]
  rw [hpow] at htotal
  nlinarith [Nat.mul_le_mul_right ((Fintype.card α)^(Fintype.card ι-1)) hmoved]

/-- A nontrivial coordinate permutation moves at least half the tuples. -/
theorem card_le_twice_support_of_coordinate_ne_one
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α) (hπ : π≠1) :
    (Fintype.card α)^(Fintype.card ι) ≤ 2*(cartesianPerm π σ).support.card := by
  have h := twice_cartesianFixedCount_le_of_coordinate_ne_one π σ hm hπ
  have he := cartesianFixedCount_add_support π σ
  omega

/-- A nontrivial coordinate permutation moves at least `(m-1)m^(a-1)`
tuples. This slightly sharper form supplies the small-degree margin. -/
theorem coordinate_support_lower_bound
    (π : Perm ι) (σ : ι → Perm α) (hπ : π≠1) :
    (Fintype.card α-1)*(Fintype.card α)^(Fintype.card ι-1) ≤
      (cartesianPerm π σ).support.card := by
  obtain ⟨i,hi⟩ : ∃i,π i≠i := by
    by_contra! h
    exact hπ (Equiv.ext h)
  have hc := cartesianFixedCount_le_pow_of_moved_coordinate π σ hi
  have he := cartesianFixedCount_add_support π σ
  have ha : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  by_cases hm : Fintype.card α=0
  · simp [hm]
  · have hpow : (Fintype.card α)^(Fintype.card ι)=
        Fintype.card α*(Fintype.card α)^(Fintype.card ι-1) := by
      rw [←pow_succ',Nat.sub_add_cancel ha]
    rw [hpow] at he
    have hm1 : Fintype.card α-1+1=Fintype.card α := by omega
    nlinarith

private theorem four_le_coordinate_support_bound {m a : ℕ}
    (hm : 2≤m) (ha : 2≤a) (hdegree : 4<m^a) : 4≤(m-1)*m^(a-1) := by
  by_cases hm2 : m=2
  · subst m
    have ha3 : 3≤a := by
      by_contra! h
      have he : a=2 := by omega
      norm_num [he] at hdegree
    have hp : 2^2≤2^(a-1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hp
  · have hm3 : 3≤m := by omega
    have hm1 : 2≤m-1 := by omega
    have hp : m^1≤m^(a-1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at hp
    nlinarith

/-- In degree greater than four, every nonidentity Cartesian permutation
with at least two coordinates moves at least four tuples. -/
theorem four_le_cartesian_support
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α)
    (ha : 2≤Fintype.card ι) (hdegree : 4<(Fintype.card α)^(Fintype.card ι))
    (hσ : cartesianPerm π σ≠1) : 4≤(cartesianPerm π σ).support.card := by
  by_cases hπ : π=1
  · subst π
    have hlower := two_mul_pow_le_support_of_base_ne_one σ hσ
    have hp : (Fintype.card α)^1≤(Fintype.card α)^(Fintype.card ι-1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at hp
    omega
  · exact (four_le_coordinate_support_bound hm ha hdegree).trans
      (coordinate_support_lower_bound π σ hπ)

/-- In particular, these Cartesian actions have no permutation of support
three, and therefore contain no three-cycle. -/
theorem cartesian_support_ne_three
    (π : Perm ι) (σ : ι → Perm α) (hm : 2≤Fintype.card α)
    (ha : 2≤Fintype.card ι) (hdegree : 4<(Fintype.card α)^(Fintype.card ι)) :
    (cartesianPerm π σ).support.card≠3 := by
  intro h
  have hne : cartesianPerm π σ≠1 := by
    intro he
    simp [he] at h
  have hlower := four_le_cartesian_support π σ hm ha hdegree hne
  omega

end Laguerre.Primitive
