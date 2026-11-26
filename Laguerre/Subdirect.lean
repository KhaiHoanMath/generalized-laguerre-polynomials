import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The simple-group part of splitting-field independence

A finite family of pairwise nonisomorphic nonabelian simple quotients can
be prescribed simultaneously. The proof uses commutators of the kernels.
In particular the subdirect product of the alternating groups occurring
in the compositum proposition is the complete direct product.
-/

namespace Laguerre.Independence
open Subgroup
open scoped commutatorElement

private theorem kernel_image {P A B : Type*} [Group P] [Group A] [Group B]
    [IsSimpleGroup A] [IsSimpleGroup B] (f : P →* A) (g : P →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hne : IsEmpty (A ≃* B)) :
    f.ker.map g = ⊤ := by
  apply ((inferInstance : f.ker.Normal).map g hg).eq_bot_or_eq_top.resolve_left
  intro hb
  have hle := (Subgroup.map_eq_bot_iff f.ker).mp hb
  let u := f.liftOfSurjective hf ⟨g,hle⟩
  have hu (x : P) : u (f x) = g x := f.liftOfRightInverse_comp_apply _ _ _ x
  have hsur : Function.Surjective u := fun y => by
    obtain ⟨x,hx⟩ := hg y
    exact ⟨f x, (hu x).trans hx⟩
  have hker : u.ker = ⊥ := by
    apply (inferInstance : u.ker.Normal).eq_bot_or_eq_top.resolve_right
    intro ht
    have he := MonoidHom.ker_eq_top_iff.mp ht
    obtain ⟨y,hy⟩ := exists_ne (1 : B)
    obtain ⟨x,rfl⟩ := hsur y
    exact hy (by rw [he]; rfl)
  exact hne.false (MulEquiv.ofBijective u ⟨u.ker_eq_bot_iff.mp hker,hsur⟩)

/-- The simultaneous surjectivity criterion, in a form that applies directly
to the restriction maps of a compositum or of its commutator subgroup. -/
theorem simple_subdirect {ι P : Type*} [Fintype ι] [Group P] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, IsSimpleGroup (G i)]
    (perfect : ∀ i, commutator (G i) = ⊤)
    (distinct : ∀ i j, i ≠ j → IsEmpty (G i ≃* G j))
    (f : ∀ i, P →* G i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (fun x : P => fun i => f i x) := by
  classical
  let K (s : Finset ι) : Subgroup P := ⨅ i ∈ s, (f i).ker
  have normalK (s) : (K s).Normal :=
    Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance
  have hk (s : Finset ι) (i : ι) (hi : i ∉ s) : (K s).map (f i) = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simpa [K, ← MonoidHom.range_eq_map] using MonoidHom.range_eq_top.mpr (hf i)
    | @insert j s hj ih =>
      have hij : j ≠ i := by aesop
      have h₁ := kernel_image (f j) (f i) (hf j) (hf i) (distinct j i hij)
      have h₂ := ih (by aesop)
      have hK : K (insert j s) = (f j).ker ⊓ K s  := by simp only [K, Finset.iInf_insert]
      have hn : (K s).Normal := normalK s
      have hle := Subgroup.map_mono (f := f i) (commutator_le_inf (f j).ker (K s))
      rw [Subgroup.map_commutator, h₁, h₂, ← _root_.commutator_def, perfect i] at hle
      exact hK ▸ top_le_iff.mp hle
  intro target
  have fit (s : Finset ι) : ∃ x : P, ∀ i ∈ s, f i x = target i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx⟩ := ih
      have hm : target i * (f i x)⁻¹ ∈ (K s).map (f i) := by rw [hk s i hi]; trivial
      obtain ⟨y,hy,hey⟩ := hm
      refine ⟨y*x, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [map_mul, hey, inv_mul_cancel_right]
      · have : f j y = 1 := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy j) hj)
        rw [map_mul, this, one_mul, hx j hj]
  obtain ⟨x,hx⟩ := fit Finset.univ
  exact ⟨x, funext (fun i => hx i (Finset.mem_univ _))⟩

/-- The precise alternating-group family in the compositum proposition. -/
theorem alternating_subdirect {ι P : Type*} [Fintype ι] [Group P] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n) (f : ∀ i, P →* alternatingGroup (Fin (n i)))
    (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (fun x : P => fun i => f i x) := by
  let (i : ι) : IsSimpleGroup (alternatingGroup (Fin (n i))) :=
    alternatingGroup.isSimpleGroup (by simpa using h5 i)
  apply simple_subdirect (fun i => commutator_alternatingGroup_eq_top (by simpa using h5 i)) _ f hf
  intro i j hij
  constructor
  intro e
  have : Nontrivial (Fin (n i)) := Fin.nontrivial_iff_two_le.mpr (by have := h5 i; omega)
  have : Nontrivial (Fin (n j)) := Fin.nontrivial_iff_two_le.mpr (by have := h5 j; omega)
  have he := congrArg (2*·) (Nat.card_congr e.toEquiv)
  rw [two_mul_nat_card_alternatingGroup, two_mul_nat_card_alternatingGroup] at he
  simp only [Nat.card_perm, Nat.card_fin] at he
  apply hij
  apply hd
  rcases lt_trichotomy (n i) (n j) with h | h | h
  · exact False.elim ((Nat.factorial_lt_of_lt (by have := h5 i; omega) h).ne he)
  · exact h
  · exact False.elim ((Nat.factorial_lt_of_lt (by have := h5 j; omega) h).ne he.symm)

/-- A subgroup of the product of the permutation groups whose coordinate
images contain their alternating groups contains the entire product of
the alternating groups on distinct degrees at least five. -/
theorem contains_alternating_product {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i))))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤ H.map (Pi.evalMonoidHom _ i))
    (a : ∀ i, alternatingGroup (Fin (n i))) : (fun i => ↑(a i)) ∈ H := by
  let π (i : ι) := (Pi.evalMonoidHom _ i).comp H.subtype
  have hr (i) : (π i).range = H.map (Pi.evalMonoidHom _ i) := by
    dsimp only [π]
    rw [MonoidHom.range_eq_map, ← Subgroup.map_map, ← MonoidHom.range_eq_map, H.range_subtype]
  have himage (i) : (commutator H).map (π i) = alternatingGroup (Fin (n i)) := by
    have h₅ : 5 ≤ Nat.card (Fin (n i)) := by simpa using h5 i
    have hA : alternatingGroup (Fin (n i)) ≤ (π i).range := hr i ▸ hproj i
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map]
    apply le_antisymm
    · rw [← alternatingGroup.commutator_perm_eq h₅, _root_.commutator_def]
      exact commutator_mono le_top le_top
    · conv_lhs => rw [← commutator_alternatingGroup_eq_self h₅]
      exact commutator_mono hA hA
  let f (i : ι) : commutator H →* alternatingGroup (Fin (n i)) :=
    ((π i).comp (commutator H).subtype).codRestrict _ (fun x => himage i ▸ ⟨x,x.property,rfl⟩)
  have hf (i) : Function.Surjective (f i) := by
    intro y
    have hy : y.val ∈ (commutator H).map (π i) := by rw [himage]; exact y.property
    obtain ⟨x,hx,he⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  obtain ⟨x,hx⟩ := alternating_subdirect n h5 hd f hf a
  have he : x.val.val = fun i => ↑(a i) := funext (fun i => congrArg Subtype.val (congrFun hx i))
  exact he ▸ x.val.property

/-- For the compositum group, knowing its allowed sign vectors determines
membership in the entire subgroup. -/
theorem membership_by_signs {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i))))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤ H.map (Pi.evalMonoidHom _ i))
    (x : ∀ i, Equiv.Perm (Fin (n i))) :
    x ∈ H ↔ ∃ y ∈ H, ∀ i, Equiv.Perm.sign (x i) = Equiv.Perm.sign (y i) := by
  refine ⟨fun hx => ⟨x,hx,fun _ => rfl⟩, ?_⟩
  rintro ⟨y,hy,hs⟩
  let a (i : ι) : alternatingGroup (Fin (n i)) :=
    ⟨x i * (y i)⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, mul_inv_cancel]⟩
  have ha := H.mul_mem (contains_alternating_product n h5 hd H hproj a) hy
  simpa [a, ← Pi.mul_apply, ← Pi.inv_apply] using ha

end Laguerre.Independence
