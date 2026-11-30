import Laguerre.Subdirect
import Laguerre.SquareClasses
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Complete parity constraints for distinct alternating factors

The subdirect-product argument leaves an elementary abelian group of signs.
Finite-dimensional duality over `ZMod 2` proves that all relations between
these signs determine that group. Combining this fact with the action on
Vandermonde determinants identifies the complete image of a common finite
Galois extension on root lists of distinct degrees.
-/

noncomputable section
namespace Laguerre.Independence

open Finset
open scoped Classical

private def signBit (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

private theorem signBit_eq_zero (u : ℤˣ) : signBit u = 0 ↔ u = 1 := by
  simp [signBit]

private theorem signBit_mul (u v : ℤˣ) :
    signBit (u * v) = signBit u + signBit v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num [signBit]
  decide

private theorem signBit_injective : Function.Injective signBit := by
  intro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all [signBit]

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem signBit_prod {ι : Type*} (s : Finset ι) (u : ι → ℤˣ) :
    signBit (∏ i ∈ s, u i) = ∑ i ∈ s, signBit (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i s hi ih => simp [hi, signBit_mul, ih]

private theorem sum_signBit_eq_zero {ι : Type*} (s : Finset ι) (u : ι → ℤˣ) :
    (∑ i ∈ s, signBit (u i)) = 0 ↔ ∏ i ∈ s, u i = 1 := by
  rw [← signBit_prod, signBit_eq_zero]

private theorem linearForm_eq_sum {ι : Type*} [Fintype ι]
    (φ : Module.Dual (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2) :
    φ v = ∑ i, v i * φ (Pi.single i 1) := by
  conv_lhs => rw [← (Pi.basisFun (ZMod 2) ι).sum_repr v]
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul]

/-- Every subgroup of a finite binary vector space is determined by the
coordinate-sum relations that vanish on it. -/
theorem mem_binary_subspace_iff {ι : Type*} [Fintype ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2) :
    v ∈ W ↔ ∀ s : Finset ι,
      (∀ w ∈ W, ∑ i ∈ s, w i = 0) → ∑ i ∈ s, v i = 0 := by
  refine ⟨fun hv s hs => hs v hv, ?_⟩
  intro h
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp
  intro φ hφ
  let s := Finset.univ.filter fun i => φ (Pi.single i 1) = 1
  have hsum (w : ι → ZMod 2) : φ w = ∑ i ∈ s, w i := by
    rw [linearForm_eq_sum]
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases bit_cases (φ (Pi.single i 1)) with hi | hi <;> simp [hi]
  rw [hsum]
  apply h s
  intro w hw
  rw [← hsum]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ w hw

/-- The vector space of signs attained by a subgroup of a product of
permutation groups. The scalar field has exactly two elements. -/
def signSpace {ι : Type*} (n : ι → ℕ)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | ∃ x ∈ H, ∀ i, signBit (Equiv.Perm.sign (x i)) = v i}
  zero_mem' := ⟨1, H.one_mem, fun i => by simp [signBit]⟩
  add_mem' := by
    rintro v w ⟨x, hx, hv⟩ ⟨y, hy, hw⟩
    refine ⟨x * y, H.mul_mem hx hy, ?_⟩
    intro i
    change signBit (Equiv.Perm.sign (x i * y i)) = v i + w i
    rw [map_mul, signBit_mul, hv, hw]
  smul_mem' := by
    intro c v hv
    rcases bit_cases c with rfl | rfl
    · refine ⟨1, H.one_mem, fun i => ?_⟩
      simp [signBit]
    · simpa using hv

/-- For distinct degrees at least five, every relation between coordinate
signs is sufficient to describe the entire permutation subgroup. -/
theorem membership_by_parity_relations {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i))))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤ H.map (Pi.evalMonoidHom _ i))
    (x : ∀ i, Equiv.Perm (Fin (n i))) :
    x ∈ H ↔ ∀ s : Finset ι,
      (∀ y ∈ H, ∏ i ∈ s, Equiv.Perm.sign (y i) = 1) →
        ∏ i ∈ s, Equiv.Perm.sign (x i) = 1 := by
  refine ⟨fun hx s hs => hs x hx, ?_⟩
  intro h
  have hx : (fun i => signBit (Equiv.Perm.sign (x i))) ∈ signSpace n H := by
    apply (mem_binary_subspace_iff _ _).mpr
    intro s hs
    apply (sum_signBit_eq_zero s _).mpr
    apply h s
    intro y hy
    apply (sum_signBit_eq_zero s _).mp
    exact hs _ ⟨y, hy, fun i => rfl⟩
  obtain ⟨y, hy, hxy⟩ := hx
  exact (membership_by_signs n h5 hd H hproj x).mpr
    ⟨y, hy, fun i => signBit_injective (hxy i).symm⟩

private def signProjection {ι : Type*} (n : ι → ℕ)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) : H →* (ι → ℤˣ) where
  toFun x i := Equiv.Perm.sign (x.val i)
  map_one' := by ext i; simp
  map_mul' x y := by ext i; simp

private def signKernelEquiv {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i))))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤ H.map (Pi.evalMonoidHom _ i)) :
    (∀ i, alternatingGroup (Fin (n i))) ≃* (signProjection n H).ker where
  toFun a := ⟨⟨fun i => (a i).val, contains_alternating_product n h5 hd H hproj a⟩,
    funext fun i => Equiv.Perm.mem_alternatingGroup.mp (a i).property⟩
  invFun x i := ⟨x.val.val i, Equiv.Perm.mem_alternatingGroup.mpr (congrFun x.property i)⟩
  left_inv a := by rfl
  right_inv x := by rfl
  map_mul' a b := by rfl

private def signRangeEquiv {ι : Type*} (n : ι → ℕ)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) :
    (signProjection n H).range ≃ signSpace n H := by
  let b : (signProjection n H).range → signSpace n H := fun s =>
    ⟨fun i => signBit (s.val i), by
      obtain ⟨x, hx⟩ := s.property
      exact ⟨x.val, x.property, fun i => congrArg signBit (congrFun hx i)⟩⟩
  apply Equiv.ofBijective b
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    exact signBit_injective (congrFun (congrArg Subtype.val h) i)
  · intro v
    obtain ⟨x, hx, hbit⟩ := v.property
    exact ⟨⟨signProjection n H ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩,
      Subtype.ext (funext hbit)⟩

/-- The order of a subgroup with distinct alternating factors consists of
the full alternating-group contribution and the size of its attained sign
space. -/
theorem card_eq_sign_rank {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (h5 : ∀ i, 5 ≤ n i) (hd : Function.Injective n)
    (H : Subgroup (∀ i, Equiv.Perm (Fin (n i))))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤ H.map (Pi.evalMonoidHom _ i)) :
    Nat.card H = 2 ^ Module.finrank (ZMod 2) (signSpace n H) *
      ∏ i, (n i).factorial / 2 := by
  have hker : Nat.card (signProjection n H).ker = ∏ i, (n i).factorial / 2 := by
    rw [← Nat.card_congr (signKernelEquiv n h5 hd H hproj).toEquiv, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    let : Nontrivial (Fin (n i)) := Fin.nontrivial_iff_two_le.mpr (by have := h5 i; omega)
    simp only [nat_card_alternatingGroup, Nat.card_fin]
  have hrange : Nat.card (signProjection n H).range =
      2 ^ Module.finrank (ZMod 2) (signSpace n H) := by
    rw [Nat.card_congr (signRangeEquiv n H), Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
  have h := (signProjection n H).ker.card_mul_index
  rw [Subgroup.index_ker, hker, hrange, mul_comm] at h
  exact h.symm

/-- The binary linear form given by summing a set of coordinates. -/
def coordinateSum {ι : Type*} (s : Finset ι) : Module.Dual (ZMod 2) (ι → ZMod 2) :=
  ∑ i ∈ s, LinearMap.proj i

@[simp] theorem coordinateSum_apply {ι : Type*} (s : Finset ι) (v : ι → ZMod 2) :
    coordinateSum s v = ∑ i ∈ s, v i := by simp [coordinateSum]

private theorem exists_coordinateSum {ι : Type*} [Fintype ι]
    (φ : Module.Dual (ZMod 2) (ι → ZMod 2)) : ∃ s : Finset ι, φ = coordinateSum s := by
  refine ⟨Finset.univ.filter (fun i => φ (Pi.single i 1) = 1), ?_⟩
  apply LinearMap.ext
  intro v
  rw [linearForm_eq_sum, coordinateSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (φ (Pi.single i 1)) with hi | hi <;> simp [hi]

/-- The complete binary relation space of a family of square classes,
using the coordinate basis to identify coefficient vectors and linear forms. -/
def squareRelationSpace {ι K : Type*} [Field K] (d : ι → K) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) (ι → ZMod 2)) :=
  Submodule.span (ZMod 2) {φ | ∃ s : Finset ι,
    IsSquare (∏ i ∈ s, d i) ∧ φ = coordinateSum s}

/-- Rank of the presented square-class span: number of generators minus
the dimension of their complete binary square-product relation space. -/
def squareclassRank {ι K : Type*} [Fintype ι] [Field K] (d : ι → K) : ℕ :=
  Fintype.card ι - Module.finrank (ZMod 2) (squareRelationSpace d)

/-- Trivial sign characters identify the square-product relations with
the annihilator of the attained sign space. -/
theorem squareRelationSpace_eq_annihilator {ι K : Type*} [Fintype ι] [Field K]
    (n : ι → ℕ) (H : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) (d : ι → K)
    (hrel : ∀ s : Finset ι, IsSquare (∏ i ∈ s, d i) ↔
      ∀ x ∈ H, ∏ i ∈ s, Equiv.Perm.sign (x i) = 1) :
    squareRelationSpace d = (signSpace n H).dualAnnihilator := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro φ ⟨s, hs, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    obtain ⟨x, hx, hbit⟩ := hv
    rw [← funext hbit, coordinateSum_apply]
    exact (sum_signBit_eq_zero s _).mpr ((hrel s).mp hs x hx)
  · intro φ hφ
    obtain ⟨s, rfl⟩ := exists_coordinateSum φ
    apply Submodule.subset_span
    refine ⟨s, (hrel s).mpr ?_, rfl⟩
    intro x hx
    apply (sum_signBit_eq_zero s _).mp
    simpa only [coordinateSum_apply] using
      (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨x, hx, fun i => rfl⟩

theorem sign_rank_eq_squareclassRank {ι K : Type*} [Fintype ι] [Field K]
    (n : ι → ℕ) (H : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) (d : ι → K)
    (hrel : ∀ s : Finset ι, IsSquare (∏ i ∈ s, d i) ↔
      ∀ x ∈ H, ∏ i ∈ s, Equiv.Perm.sign (x i) = 1) :
    Module.finrank (ZMod 2) (signSpace n H) = squareclassRank d := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (signSpace n H)
  rw [← squareRelationSpace_eq_annihilator n H d hrel,
    Module.finrank_fintype_fun_eq_card] at h
  dsimp only [squareclassRank]
  omega

private theorem cast_sign_product_eq_one {ι E : Type*} [Field E] [CharZero E]
    (s : Finset ι) (u : ι → ℤˣ) :
    (∏ i ∈ s, ((u i : ℤ) : E)) = 1 ↔ ∏ i ∈ s, u i = 1 := by
  let χ : ℤˣ →* E := (Int.castRingHom E).toMonoidHom.comp (Units.coeHom ℤ)
  have hinj : Function.Injective χ := fun a b h => Units.ext (Int.cast_injective h)
  change (∏ i ∈ s, χ (u i)) = 1 ↔ _
  rw [← map_prod]
  exact ⟨fun h => hinj (h.trans χ.map_one.symm), fun h => by rw [h, map_one]⟩

/-- Exact parity description of the actual Galois image on root lists in
a common finite Galois extension. Each `d i` is the discriminant represented
by that list's Vandermonde determinant. -/
theorem galois_image_by_discriminant_relations
    {ι K E : Type*} [Fintype ι] [Field K] [CharZero K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (n : ι → ℕ) (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (r : ∀ i, Fin (n i) → E) (hsep : ∀ i, Function.Injective (r i))
    (ρ : (E ≃ₐ[K] E) →* (∀ i, Equiv.Perm (Fin (n i))))
    (hact : ∀ (σ : E ≃ₐ[K] E) i j, σ (r i j) = r i (ρ σ i j))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤
      ρ.range.map (Pi.evalMonoidHom _ i))
    (d : ι → K)
    (hdiscr : ∀ i, (Matrix.vandermonde (r i)).det ^ 2 = algebraMap K E (d i))
    (x : ∀ i, Equiv.Perm (Fin (n i))) :
    x ∈ ρ.range ↔ ∀ s : Finset ι, IsSquare (∏ i ∈ s, d i) →
      ∏ i ∈ s, Equiv.Perm.sign (x i) = 1 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hrel (s : Finset ι) : IsSquare (∏ i ∈ s, d i) ↔
      ∀ σ : E ≃ₐ[K] E, ∏ i ∈ s, Equiv.Perm.sign (ρ σ i) = 1 := by
    rw [discriminant_sign_relations n r hsep ρ hact d hdiscr s]
    exact forall_congr' fun σ => cast_sign_product_eq_one s _
  constructor
  · rintro ⟨σ, rfl⟩ s hs
    exact (hrel s).mp hs σ
  · intro h
    apply (membership_by_parity_relations n h5 hdeg ρ.range hproj x).mpr
    intro s hs
    exact h s ((hrel s).mpr fun σ => hs _ ⟨σ, rfl⟩)

/-- The degree formula associated with the full discriminant parity
description. Faithfulness means that the root lists generate the common
extension; the square-class rank is defined by its actual square relations. -/
theorem galois_degree_by_discriminant_relations
    {ι K E : Type*} [Fintype ι] [Field K] [CharZero K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (n : ι → ℕ) (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (r : ∀ i, Fin (n i) → E) (hsep : ∀ i, Function.Injective (r i))
    (ρ : (E ≃ₐ[K] E) →* (∀ i, Equiv.Perm (Fin (n i))))
    (hinj : Function.Injective ρ)
    (hact : ∀ (σ : E ≃ₐ[K] E) i j, σ (r i j) = r i (ρ σ i j))
    (hproj : ∀ i, alternatingGroup (Fin (n i)) ≤
      ρ.range.map (Pi.evalMonoidHom _ i))
    (d : ι → K)
    (hdiscr : ∀ i, (Matrix.vandermonde (r i)).det ^ 2 = algebraMap K E (d i)) :
    Module.finrank K E = 2 ^ squareclassRank d * ∏ i, (n i).factorial / 2 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hrel (s : Finset ι) : IsSquare (∏ i ∈ s, d i) ↔
      ∀ x ∈ ρ.range, ∏ i ∈ s, Equiv.Perm.sign (x i) = 1 := by
    rw [discriminant_sign_relations n r hsep ρ hact d hdiscr s]
    simp only [cast_sign_product_eq_one]
    exact ⟨fun h x ⟨σ, hσ⟩ => hσ ▸ h σ, fun h σ => h _ ⟨σ, rfl⟩⟩
  rw [← IsGalois.card_aut_eq_finrank K E, Nat.card_congr (ρ.ofInjective hinj).toEquiv,
    card_eq_sign_rank n h5 hdeg ρ.range hproj,
    sign_rank_eq_squareclassRank n ρ.range d hrel]

end Laguerre.Independence
