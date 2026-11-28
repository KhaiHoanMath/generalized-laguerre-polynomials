import Laguerre.PrimitiveAbelianNormal
import Laguerre.CoprimeInertiaPackets

/-!
# Joining two local orbits with a small-support permutation

This module proves the stronger local statement available in the Laguerre
application: the ambient primitive group already contains permutations
whose support is small compared with both nontrivial local orbits and
with the fixed complement. The argument uses the transitivity of a
nontrivial normal subgroup, conjugation, and Jordan's proved
fixing-subgroup theorem. It does not use a classification of finite
simple groups or a general two-orbit theorem.
-/

noncomputable section
namespace Laguerre.Primitive
open MulAction Equiv Finset
open scoped Classical Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- Two points are related when a permutation in the actual action
moving at most `m` points sends the first to the second. -/
def SmallSupportRelated (G : Type*) [Group G] [MulAction G X]
    (m : ℕ) (x y : X) : Prop :=
  ∃ g : G, (toPerm g : Perm X).support.card ≤ m ∧ g • x = y

theorem smallSupportRelated_refl (m : ℕ) (x : X) :
    SmallSupportRelated G m x x := by
  refine ⟨1, ?_, one_smul G x⟩
  change ((toPermHom G X) 1).support.card ≤ m
  rw [map_one, Perm.support_one, Finset.card_empty]
  exact Nat.zero_le _

/-- Conjugation preserves the relation, with exactly the same support
bound. -/
theorem SmallSupportRelated.smul {m : ℕ} {x y : X}
    (h : SmallSupportRelated G m x y) (k : G) :
    SmallSupportRelated G m (k • x) (k • y) := by
  obtain ⟨g, hg, hxy⟩ := h
  refine ⟨k*g*k⁻¹, ?_, ?_⟩
  · change ((toPermHom G X) (k*g*k⁻¹)).support.card ≤ m
    rw [map_mul, map_mul, map_inv, Perm.card_support_conj]
    exact hg
  · rw [mul_smul, mul_smul, inv_smul_smul, hxy]

/-- If a primitive faithful action contains a nonidentity permutation
moving at most `m` points, a local orbit of more than `m` points has a
small-support connection to every nonempty second local part. The
subgroup must fix the complement of these two parts pointwise. -/
theorem exists_small_support_crossing
    (hprim : IsPreprimitive G X)
    (hfaith : Function.Injective (toPermHom G X))
    (I : Subgroup G) (A B : Finset X) {m : ℕ}
    (hA : m < A.card) (hB : B.Nonempty)
    (hfix : ∀ x ∉ A ∪ B, ∀ g ∈ I, g • x = x)
    (htrans : ∀ x ∈ A, ∀ y ∈ A, ∃ g ∈ I, g • x = y)
    (u : G) (hu : u ≠ 1) (hus : (toPerm u : Perm X).support.card ≤ m) :
    ∃ g : G, (toPerm g : Perm X).support.card ≤ m ∧
      ∃ a ∈ A, g • a ∈ B := by
  let _ : IsPreprimitive G X := hprim
  by_contra! hnone
  let S : Set G := {g | (toPerm g : Perm X).support.card ≤ m}
  let N := Subgroup.normalClosure S
  have hN : N ≠ ⊥ := by
    intro he
    have huN : u ∈ N := Subgroup.subset_normalClosure hus
    rw [he] at huN
    exact hu (Subgroup.mem_bot.mp huN)
  let _ : IsPretransitive N X := isPretransitive_of_normal_ne_bot hfaith hN
  let D : Set X := {x | ∃ a ∈ A, SmallSupportRelated G m a x}
  have hAD : ∀ a ∈ A, a ∈ D := by
    intro a ha
    exact ⟨a, ha, smallSupportRelated_refl m a⟩
  have hBD : ∀ b ∈ B, b ∉ D := by
    rintro b hb ⟨a, ha, g, hg, hgab⟩
    exact hnone g hg a ha (hgab ▸ hb)
  have hspread {x : X} (hx : x ∈ D) (hxA : x ∉ A) :
      ∀ a ∈ A, SmallSupportRelated G m a x := by
    have hxB : x ∉ B := fun h => hBD x h hx
    obtain ⟨a₀, ha₀, hrel⟩ := hx
    intro a ha
    obtain ⟨k, hk, hka⟩ := htrans a₀ ha₀ a ha
    have hkx : k • x = x := hfix x (by simp only [mem_union, not_or]; exact ⟨hxA, hxB⟩) k hk
    simpa only [hka, hkx] using hrel.smul k
  have hmaps : ∀ g ∈ S, ∀ x ∈ D, g • x ∈ D := by
    intro g hg x hx
    by_cases hxA : x ∈ A
    · exact ⟨x, hxA, g, hg, rfl⟩
    · obtain ⟨a, ha, hga⟩ : ∃ a ∈ A, g • a = a := by
        by_contra! hmove
        have hsub : A ⊆ (toPerm g : Perm X).support := by
          intro a ha
          exact Perm.mem_support.mpr (hmove a ha)
        have hc := card_le_card hsub
        change (toPerm g : Perm X).support.card ≤ m at hg
        omega
      refine ⟨a, ha, ?_⟩
      simpa only [hga] using (hspread hx hxA a ha).smul g
  have hconj : Group.conjugatesOfSet S ⊆ S := by
    intro g hg
    obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨k, rfl⟩ := isConj_iff.mp hconj
    change ((toPermHom G X) (k*a*k⁻¹)).support.card ≤ m
    rw [map_mul, map_mul, map_inv, Perm.card_support_conj]
    exact ha
  have hNstab : N ≤ stabilizer G D := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    apply (mem_stabilizer_set' D.toFinite).mpr
    exact hmaps g (hconj hg)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b, hb⟩ := hB
  obtain ⟨g, hgab⟩ := exists_smul_eq N a b
  have hgaD := (mem_stabilizer_set' D.toFinite).mp (hNstab g.property) (hAD a ha)
  exact hBD b hb (hgab ▸ hgaD)

/-- The union of a finite set and its translate adds at most the
number of letters moved by the translating element. -/
theorem card_union_image_le_add_support (C : Finset X) (g : G) :
    (C ∪ C.image (toPerm g : Perm X)).card ≤
      C.card + (toPerm g : Perm X).support.card := by
  have hsub : C ∪ C.image (toPerm g : Perm X) ⊆
      C ∪ (toPerm g : Perm X).support := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      by_cases hgy : (toPerm g : Perm X) y = y
      · exact mem_union_left _ ((congrArg (fun z : X => z ∈ C) hgy).mpr hy)
      · exact mem_union_right _ (Perm.apply_mem_support.mpr (Perm.mem_support.mpr hgy))
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- A small element crossing two locally transitive parts joins them
after conjugation. A fixed point in each part provides the two other
intersections. If the joined packet is proper, Jordan gives double
transitivity. -/
theorem two_pretransitive_of_crossing_two_packets
    (hprim : IsPreprimitive G X) (I : Subgroup G) (A B : Finset X)
    {m : ℕ} (hA : m < A.card) (hB : m < B.card)
    (hcard : 2 ≤ (A ∪ B).card)
    (hproper : (A ∪ B).card + m < Fintype.card X)
    (hfix : ∀ x ∉ A ∪ B, ∀ g ∈ I, g • x = x)
    (htransA : ∀ x ∈ A, ∀ y ∈ A, ∃ g ∈ I, g • x = y)
    (htransB : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ I, g • x = y)
    (g : G) (hg : (toPerm g : Perm X).support.card ≤ m)
    {a : X} (ha : a ∈ A) (hga : g • a ∈ B) :
    IsMultiplyPretransitive G X 2 := by
  let C := A ∪ B
  let U := C ∪ C.image (toPerm g : Perm X)
  let K := fixingSubgroup G ((U : Set X)ᶜ)
  have hI {i : G} (hi : i ∈ I) : i ∈ K := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    change x ∉ U at hx
    exact hfix x (fun h => hx (mem_union_left _ h)) i hi
  have hconj {i : G} (hi : i ∈ I) : g*i*g⁻¹ ∈ K := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    change x ∉ U at hx
    have hxC : g⁻¹ • x ∉ C := by
      intro hh
      apply hx
      apply mem_union_right
      exact mem_image.mpr ⟨g⁻¹ • x, hh, smul_inv_smul g x⟩
    have hix := hfix (g⁻¹ • x) hxC i hi
    rw [mul_smul, mul_smul, hix, smul_inv_smul]
  obtain ⟨a₀, ha₀, hga₀⟩ : ∃ x ∈ A, g • x = x := by
    obtain ⟨x, hx, hxs⟩ := exists_mem_notMem_of_card_lt_card (hg.trans_lt hA)
    exact ⟨x, hx, Perm.notMem_support.mp hxs⟩
  obtain ⟨b₀, hb₀, hgb₀⟩ : ∃ x ∈ B, g • x = x := by
    obtain ⟨x, hx, hxs⟩ := exists_mem_notMem_of_card_lt_card (hg.trans_lt hB)
    exact ⟨x, hx, Perm.notMem_support.mp hxs⟩
  let b := g • a
  have hb : b ∈ B := hga
  have hOB : ∀ x ∈ B, x ∈ orbit K b := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := htransB b hb x hx
    exact ⟨⟨i, hI hi⟩, hix⟩
  have hOgA : ∀ x ∈ A, g • x ∈ orbit K b := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := htransA a ha x hx
    refine ⟨⟨g*i*g⁻¹, hconj hi⟩, ?_⟩
    change (g*i*g⁻¹) • (g • a) = g • x
    rw [mul_smul, mul_smul, inv_smul_smul, hix]
  have hOA : ∀ x ∈ A, x ∈ orbit K b := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := htransA a₀ ha₀ x hx
    have haO : a₀ ∈ orbit K b := by simpa only [hga₀] using hOgA a₀ ha₀
    have h := mem_orbit_of_mem_orbit (⟨i, hI hi⟩ : K) haO
    change i • a₀ ∈ orbit K b at h
    rwa [hix] at h
  have hOgB : ∀ x ∈ B, g • x ∈ orbit K b := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := htransB b₀ hb₀ x hx
    have he : (g*i*g⁻¹) • b₀ = g • x := by
      calc
        _ = (g*i*g⁻¹) • (g • b₀) := congrArg (fun y => (g*i*g⁻¹) • y) hgb₀.symm
        _ = g • (i • b₀) := by rw [mul_smul, mul_smul, inv_smul_smul]
        _ = g • x := congrArg (fun y => g • y) hix
    have h := mem_orbit_of_mem_orbit (⟨g*i*g⁻¹, hconj hi⟩ : K) (hOB b₀ hb₀)
    change (g*i*g⁻¹) • b₀ ∈ orbit K b at h
    rwa [he] at h
  have hOU : ∀ x ∈ U, x ∈ orbit K b := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact hOA x hx
      · exact hOB x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hy with hy | hy
      · exact hOgA y hy
      · exact hOgB y hy
  apply two_pretransitive_of_proper_packet hprim K U
  · exact hcard.trans (card_le_card (subset_union_left : C ⊆ U))
  · have hU := card_union_image_le_add_support C g
    change U.card ≤ C.card + (toPerm g : Perm X).support.card at hU
    exact (hU.trans (Nat.add_le_add_left hg C.card)).trans_lt hproper
  · intro x hx k hk
    rw [mem_fixingSubgroup_iff] at hk
    exact hk x hx
  · intro x hx y hy
    obtain ⟨k, hk⟩ := hOU x hx
    obtain ⟨l, hl⟩ := hOU y hy
    change k • b = x at hk
    change l • b = y at hl
    refine ⟨(l*k⁻¹ : K), (l*k⁻¹).property, ?_⟩
    change (l*k⁻¹) • x = y
    rw [mul_smul, ← hk, inv_smul_smul, hl]

/-- A primitive faithful action with two locally transitive packets is
doubly transitive as soon as a nonidentity element has support smaller
than either packet and than the fixed complement. This is the
classification-free two-orbit statement used by the arithmetic route. -/
theorem two_pretransitive_of_two_packets_and_small_support
    (hprim : IsPreprimitive G X)
    (hfaith : Function.Injective (toPermHom G X))
    (I : Subgroup G) (A B : Finset X) {m : ℕ}
    (hA : m < A.card) (hB : m < B.card)
    (hproper : (A ∪ B).card + m < Fintype.card X)
    (hfix : ∀ x ∉ A ∪ B, ∀ g ∈ I, g • x = x)
    (htransA : ∀ x ∈ A, ∀ y ∈ A, ∃ g ∈ I, g • x = y)
    (htransB : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ I, g • x = y)
    (u : G) (hu : u ≠ 1) (hus : (toPerm u : Perm X).support.card ≤ m) :
    IsMultiplyPretransitive G X 2 := by
  have huperm : (toPerm u : Perm X) ≠ 1 := by
    intro he
    apply hu
    apply hfaith
    exact he.trans (map_one (toPermHom G X)).symm
  have hm : 2 ≤ m := (Perm.two_le_card_support_of_ne_one huperm).trans hus
  obtain ⟨g, hg, a, ha, hga⟩ := exists_small_support_crossing
    hprim hfaith I A B hA (card_pos.mp (by omega)) hfix htransA u hu hus
  have h2 : 2 ≤ (A ∪ B).card :=
    (show 2 ≤ A.card by omega).trans (card_le_card subset_union_left)
  exact two_pretransitive_of_crossing_two_packets hprim I A B hA hB h2
    hproper hfix htransA htransB g hg ha hga

end Laguerre.Primitive
