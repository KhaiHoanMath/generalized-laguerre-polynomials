import Laguerre.PrimitiveCartesianFixedSet
import Mathlib.Order.Interval.Finset.Nat

/-!
# Few large common fixed-point counts in a Cartesian action

If at least `(q-1)/q` of the tuples are fixed by a family of Cartesian
permutations, each coordinate has between `m-floor(m/q)` and `m` common
fixed letters. For at least two coordinates, there are at most `4*m^a/q²`
possible products. If `m<q`, the only possible count is the whole degree.
This finite counting argument avoids a divisor-distribution theorem.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

/-- Candidate common fixed counts close to the full Cartesian degree.
For bases smaller than `q`, there is no proper candidate. -/
def cartesianCandidateCounts (m a q : ℕ) : Finset ℕ :=
  if m<q then ∅ else
    (Fintype.piFinset (fun _ : Fin a => Icc (m-m/q) m)).image (fun r => ∏i,r i)

theorem cartesianCandidateCounts_card_le (m a q : ℕ) :
    (cartesianCandidateCounts m a q).card≤(m/q+1)^a := by
  unfold cartesianCandidateCounts
  split_ifs with hm
  · simp
  · apply card_image_le.trans
    have hdiv : m/q≤m := Nat.div_le_self _ _
    simp only [Fintype.card_piFinset,Nat.card_Icc,prod_const,card_univ,Fintype.card_fin]
    have he : m+1-(m-m/q)=m/q+1 := by
      rw [Nat.add_comm m 1,Nat.add_sub_assoc (Nat.sub_le m _),Nat.sub_sub_self hdiv,Nat.add_comm]
    rw [he]

private theorem candidate_power_bound {m a q : ℕ}
    (hq : 2≤q) (hm : q≤m) (ha : 2≤a) : q^2*(m/q+1)^a≤4*m^a := by
  let b := m/q+1
  have hmul : q*(m/q)≤m := Nat.mul_div_le m q
  have hqb : q*b≤2*m := by dsimp [b]; nlinarith
  have hb : b≤m := by dsimp [b]; nlinarith
  have hsq : q^2*b^2≤4*m^2 := by
    have h := Nat.pow_le_pow_left hqb 2
    nlinarith only [h]
  have hp : b^(a-2)≤m^(a-2) := Nat.pow_le_pow_left hb _
  have he : 2+(a-2)=a := by omega
  calc
    q^2*b^a = (q^2*b^2)*b^(a-2) := by rw [mul_assoc,←pow_add,he]
    _ ≤ (4*m^2)*m^(a-2) := Nat.mul_le_mul hsq hp
    _ = 4*m^a := by rw [mul_assoc,←pow_add,he]

/-- The possible common fixed counts have density at most `4/q²`, uniformly
in both the base size and the number of coordinates. -/
theorem cartesianCandidateCounts_card_bound {m a q : ℕ}
    (hq : 2≤q) (ha : 2≤a) : q^2*(cartesianCandidateCounts m a q).card≤4*m^a := by
  by_cases hm : m<q
  · simp [cartesianCandidateCounts,hm]
  · exact (Nat.mul_le_mul_left _ (cartesianCandidateCounts_card_le m a q)).trans
      (candidate_power_bound hq (le_of_not_gt hm) ha)

section CommonFixed
variable {G ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The arbitrary-proportion version of the product-factor bound. -/
theorem coordinate_lower_bound_of_large_product_general
    (a : ι → ℕ) {m q : ℕ} (hm : 0<m) (ha : ∀i,a i≤m)
    (hprod : (q-1)*m^(Fintype.card ι)≤q*∏i,a i) (i : ι) : (q-1)*m≤q*a i := by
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
  have hmul : ((q-1)*m)*m^(Fintype.card ι-1)≤(q*a i)*m^(Fintype.card ι-1) := by
    rw [hp,he] at hprod
    nlinarith [Nat.mul_le_mul_left (q*a i) hrest]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hm _)

omit [DecidableEq α] in
theorem cartesianCommonFixedCount_le_degree (π : G → Perm ι) (σ : G → ι → Perm α) :
    cartesianCommonFixedCount π σ≤(Fintype.card α)^(Fintype.card ι) := by
  simpa only [cartesianCommonFixedCount,CartesianCommonFixedTuples,Fintype.card_fun] using
    Fintype.card_subtype_le (fun x:ι→α => ∀g i,σ g i (x (π g i))=x i)

end CommonFixed

/-- Every proper common fixed count in the indicated proportion belongs
to the explicitly bounded candidate set. This applies to arbitrary
families, in particular to an actual inertia subgroup in Cartesian coordinates. -/
theorem cartesianCommonFixedCount_mem_candidates {G : Type*} {m a q : ℕ}
    (π : G → Perm (Fin a)) (σ : G → Fin a → Perm (Fin m))
    (hm : 2≤m) (hq : 16≤q)
    (hproper : cartesianCommonFixedCount π σ<m^a)
    (hfixed : (q-1)*m^a≤q*cartesianCommonFixedCount π σ) :
    cartesianCommonFixedCount π σ∈cartesianCandidateCounts m a q := by
  have hdegree := cartesianCommonFixedCount_le_degree π σ
  simp only [Fintype.card_fin] at hdegree
  have hq1 : q-1+1=q := by omega
  have h15 : 15*m^a≤16*cartesianCommonFixedCount π σ := by
    have hsub : cartesianCommonFixedCount π σ+(m^a-cartesianCommonFixedCount π σ)=m^a :=
      Nat.add_sub_of_le hdegree
    nlinarith [Nat.mul_le_mul_right (m^a-cartesianCommonFixedCount π σ) hq]
  obtain ⟨hπ,he,_⟩ := cartesian_common_fixed_point_factorization π σ (by simpa using hm)
    (by simpa using h15)
  let r : Fin a → ℕ := fun i=>commonLetterFixedCount (fun g=>σ g i)
  have hr (i : Fin a) : r i≤m := by simpa [r] using commonLetterFixedCount_le (fun g=>σ g i)
  have hprod : cartesianCommonFixedCount π σ=∏i,r i := he
  have hlower (i : Fin a) : m-m/q≤r i := by
    have hbound : (q-1)*m≤q*r i := coordinate_lower_bound_of_large_product_general r
      (by omega) hr (by simpa only [Fintype.card_fin,←hprod] using hfixed) i
    have hsub : r i+(m-r i)=m := Nat.add_sub_of_le (hr i)
    have hquot : m-r i≤m/q := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr
      nlinarith
    omega
  have hlarge : ¬m<q := by
    intro hsmall
    have heach (i : Fin a) : r i=m := by
      have hl := hlower i
      rw [Nat.div_eq_of_lt hsmall,Nat.sub_zero] at hl
      exact Nat.le_antisymm (hr i) hl
    have heq : cartesianCommonFixedCount π σ=m^a := by
      rw [hprod]
      simp [heach]
    exact hproper.ne heq
  rw [cartesianCandidateCounts,if_neg hlarge]
  refine mem_image.mpr ⟨r,?_,hprod.symm⟩
  apply Fintype.mem_piFinset.mpr
  exact fun i=>mem_Icc.mpr ⟨hlower i,hr i⟩

/-- The finite candidate set simultaneously contains all proper common
fixed counts from all Cartesian families, with the required quadratic saving. -/
theorem exists_cartesian_common_fixed_count_set {m a q : ℕ}
    (hm : 2≤m) (ha : 2≤a) (hq : 16≤q) :
    ∃E:Finset ℕ,q^2*E.card≤4*m^a ∧
      ∀(G:Type) (π:G→Perm (Fin a)) (σ:G→Fin a→Perm (Fin m)),
        cartesianCommonFixedCount π σ<m^a →
        (q-1)*m^a≤q*cartesianCommonFixedCount π σ →
        cartesianCommonFixedCount π σ∈E := by
  exact ⟨cartesianCandidateCounts m a q,
    cartesianCandidateCounts_card_bound (by omega) ha,
    fun _ π σ hproper hfixed=>cartesianCommonFixedCount_mem_candidates π σ hm hq hproper hfixed⟩

end Laguerre.Primitive
