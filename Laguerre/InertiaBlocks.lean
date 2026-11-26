import Laguerre.BlockSupport
import Laguerre.RootBlockEnergy
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Inertia fixed points and block occupations

The Laguerre recurrence proves simplicity of every nonzero root in residue
characteristic larger than the degree. Consequently inertia fixes every root
with nonzero reduction. A separate finite-action argument shows that if the
remaining root orbits exceed a block size, the packet must be a union of
entire blocks. No cyclicity or homogeneous-cycle hypothesis is used.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset MulAction Energy
open scoped Classical Pointwise

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ
attribute [local instance] RootBlock.blockIndexDecidableEq

section SimpleReduction

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The recurrence's simplicity argument requires only nonvanishing of
the integers up to the degree, rather than characteristic zero. -/
theorem no_common_nonzero_root_of_cast_ne_zero (n : ℕ) (s : R)
    (hcast : ∀ k : ℕ, 0 < k → k ≤ n → (k:R) ≠ 0) {x : R} (hx : x ≠ 0) :
    ¬((H n s).IsRoot x ∧ (H (n+1) s).IsRoot x) := by
  induction n with
  | zero => simp [IsRoot.def]
  | succ n ih =>
    rintro ⟨h₁,h₂⟩
    have h := congrArg (fun P : R[X] => P.eval x) (recurrence_H n s)
    simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C,h₁.eq_zero,h₂.eq_zero,
      mul_zero,zero_sub,zero_eq_neg] at h
    have hc : (n:R)+1 ≠ 0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hcast (n+1) (by omega) le_rfl
    exact ih (fun k hk hkn => hcast k hk (by omega))
      ⟨(mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)).resolve_left hc,h₁⟩

/-- Nonzero Laguerre roots remain simple when the residue characteristic
is larger than the degree. -/
theorem derivative_ne_zero_at_nonzero_root_of_char_gt {p n : ℕ} [CharP R p]
    (hnp : n < p) (s : R) {x : R} (hx : x ≠ 0) (h : (H n s).IsRoot x) :
    (derivative (H n s)).eval x ≠ 0 := by
  have hcast (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : (k:R) ≠ 0 :=
    (CharP.cast_eq_zero_iff R p k).not.mpr (Nat.not_dvd_of_pos_of_lt hk (hkn.trans_lt hnp))
  cases n with
  | zero => simp [IsRoot.def] at h
  | succ n =>
    rw [derivative_H,eval_mul,eval_C]
    apply mul_ne_zero
    · simpa only [Nat.cast_add,Nat.cast_one] using hcast (n+1) (by omega) le_rfl
    · intro hr
      exact no_common_nonzero_root_of_cast_ne_zero n s
        (fun k hk hkn => hcast k hk (by omega)) hx ⟨hr,h⟩

/-- A root with nonzero residual derivative is the only root reducing
to that residue class. -/
theorem root_eq_of_sub_mem_of_derivative_not_mem (I : Ideal R)
    {f : R[X]} {x y : R} (hx : f.IsRoot x) (hy : f.IsRoot y)
    (hxy : y-x ∈ I) (hd : (derivative f).eval x ∉ I) : y=x := by
  by_contra hne
  obtain ⟨g,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hgy : g.eval y = 0 := by
    have he : (y-x)*g.eval y = 0 := by simpa only [IsRoot.def,eval_mul,eval_sub,eval_X,eval_C] using hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have hder : (derivative ((X-C x)*g)).eval x = g.eval x := by simp
  apply hd
  rw [hder]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he := congrArg (fun z => (g.map (Ideal.Quotient.mk I)).eval z)
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem y x).mpr hxy)
  simpa only [Polynomial.eval_map_apply,hgy,map_zero] using he.symm

omit [IsDomain R] in
/-- Every Laguerre root outside the prime ideal has nonzero residual
derivative in residue characteristic greater than the degree. -/
theorem laguerre_derivative_not_mem (I : Ideal R) [I.IsPrime]
    {p n s : ℕ} [CharP (R ⧸ I) p] (hnp : n < p) {x : R}
    (hx : (H n (s:R)).IsRoot x) (hunit : x ∉ I) :
    (derivative (H n (s:R))).eval x ∉ I := by
  let π := Ideal.Quotient.mk I
  have hr : (H n (s:R ⧸ I)).IsRoot (π x) := by
    simpa only [map_H,map_natCast] using (hx.map (f := π))
  have hπx : π x ≠ 0 := fun h => hunit (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd := derivative_ne_zero_at_nonzero_root_of_char_gt hnp (s:R ⧸ I) hπx hr
  intro hmem
  apply hd
  have hz : π ((derivative (H n (s:R))).eval x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map,map_H,map_natCast] at hz
  exact hz

/-- Actual ideal inertia fixes every Laguerre root with nonzero reduction.
This statement applies directly to the integral roots in a splitting field. -/
theorem inertia_fixes_laguerre_unit_root {G : Type*} [Group G] [MulSemiringAction G R]
    (I : Ideal R) [I.IsPrime] {p n s : ℕ} [CharP (R ⧸ I) p]
    (hnp : n < p) {x : R} (hx : (H n (s:R)).IsRoot x) (hunit : x ∉ I)
    (g : G) (hg : g ∈ I.inertia G) : g • x = x := by
  have hgroot : (H n (s:R)).IsRoot (g • x) := by
    change (H n (s:R)).IsRoot ((MulSemiringAction.toRingHom G R g) x)
    simpa only [map_H,map_natCast] using
      (hx.map (f := MulSemiringAction.toRingHom G R g))
  exact root_eq_of_sub_mem_of_derivative_not_mem I hx hgroot (hg x)
    (laguerre_derivative_not_mem I hnp hx hunit)

end SimpleReduction

namespace Energy

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Group G] [MulAction G ι] [MulAction G κ]

omit [Fintype κ] in
/-- If all points outside a packet are fixed, and packet orbits are larger
than a block, every block is either wholly inside or wholly outside it. -/
theorem partition_occupation_zero_or_full_of_orbits (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (hequiv : ∀ g : G, ∀ x, π (g • x) = g • π x) (C : Finset ι)
    (hfixed : ∀ x ∉ C, ∀ g : G, g • x = x)
    (horbit : ∀ x ∈ C, b < (MulAction.orbit G x).ncard) (k : κ) :
    partitionOccupation π C k = 0 ∨ partitionOccupation π C k = b := by
  by_cases hzero : partitionOccupation π C k = 0
  · exact Or.inl hzero
  right
  obtain ⟨x,hx⟩ := Finset.card_ne_zero.mp hzero
  obtain ⟨hxC,hxk⟩ := mem_filter.mp hx
  have hfull : partitionFiber π k ⊆ C := by
    intro y hy
    have hyk := (mem_partitionFiber π k y).mp hy
    by_contra hyC
    have hfixk (g : G) : g • k = k := by
      have h := hequiv g y
      rw [hfixed y hyC g,hyk] at h
      exact h.symm
    have hsub : MulAction.orbit G x ⊆ (partitionFiber π k : Set ι) := by
      intro z hz
      obtain ⟨g,rfl⟩ := hz
      apply (mem_partitionFiber π k _).mpr
      rw [hequiv,hxk,hfixk]
    have hsize : (MulAction.orbit G x).ncard ≤ b := by
      simpa only [Set.ncard_coe_finset,hcard] using Set.ncard_le_ncard hsub
    exact (horbit x hxC).not_ge hsize
  have he : C.filter (π · = k) = partitionFiber π k := by
    ext x
    simp only [mem_filter,mem_partitionFiber]
    exact ⟨And.right,fun hx => ⟨hfull ((mem_partitionFiber π k x).mpr hx),hx⟩⟩
  exact (congrArg Finset.card he).trans (hcard k)

/-- The block size divides the packet cardinality under the orbit-size
condition. This is the support obstruction without any cyclicity assumption. -/
theorem blockSize_dvd_packet_card_of_orbits (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (hequiv : ∀ g : G, ∀ x, π (g • x) = g • π x) (C : Finset ι)
    (hfixed : ∀ x ∉ C, ∀ g : G, g • x = x)
    (horbit : ∀ x ∈ C, b < (MulAction.orbit G x).ncard) : b ∣ C.card := by
  rw [←partitionOccupation_sum π C]
  apply Finset.dvd_sum
  intro k _
  rcases partition_occupation_zero_or_full_of_orbits π hcard hequiv C hfixed horbit k with h | h
  · rw [h]; exact dvd_zero _
  · rw [h]

end Energy

namespace RootBlock

/-- The orbit obstruction specialized to an actual polynomial Galois
block and any subgroup, in particular an ideal inertia subgroup. -/
theorem size_dvd_packet_card_of_orbits {f : ℚ[X]} (hf : Irreducible f)
    (B : RootBlock f) (I : Subgroup f.Gal) (C : Finset (f.rootSet ℂ))
    (hfixed : ∀ x ∉ C, ∀ g : I, g • x = x)
    (horbit : ∀ x ∈ C, B.size < (MulAction.orbit I x).ncard) : B.size ∣ C.card := by
  apply blockSize_dvd_packet_card_of_orbits (B.complexLabel hf)
    (B.complexLabel_fiber_card hf) _ C hfixed horbit
  intro g x
  exact B.complexLabel_equivariant hf (g : f.Gal) x

/-- The same obstruction on roots in the actual splitting field, before
transport to the complex roots. -/
theorem splitting_size_dvd_packet_card_of_orbits {f : ℚ[X]} (hf : Irreducible f)
    (B : RootBlock f) (I : Subgroup f.Gal) (C : Finset (f.rootSet f.SplittingField))
    (hfixed : ∀ x ∉ C, ∀ g : I, g • x = x)
    (horbit : ∀ x ∈ C, B.size < (MulAction.orbit I x).ncard) : B.size ∣ C.card := by
  apply blockSize_dvd_packet_card_of_orbits (B.splittingLabel hf)
    (B.splittingLabel_fiber_card hf) _ C hfixed horbit
  intro g x
  exact B.splittingLabel_equivariant hf (g : f.Gal) x

end RootBlock
end Laguerre
