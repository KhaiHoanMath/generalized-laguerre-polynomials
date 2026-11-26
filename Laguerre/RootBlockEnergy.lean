import Laguerre.BlockProjectors
import Laguerre.Alternating

/-!
# Energy matrices of actual Galois blocks

The orbit of a nontrivial root block is a uniform, equivariant partition.
We construct its labeling on the roots in the actual splitting field and
apply the block projector and global energy theorems with canonical finite
places. No partition or matrix properties remain to be supplied.
-/

noncomputable section
namespace Laguerre.RootBlock

open Polynomial Finset MulAction Energy Adelic
open scoped Classical Pointwise

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

variable {f : ℚ[X]} (B : RootBlock f)

/-- The translates of the given root block. -/
abbrev BlockIndex := orbit f.Gal B.carrier

noncomputable instance blockIndexFintype : Fintype B.BlockIndex := Fintype.ofFinite _

local instance blockIndexDecidableEq : DecidableEq B.BlockIndex := Classical.decEq _

instance blockIndexNonempty : Nonempty B.BlockIndex := ⟨⟨B.carrier,mem_orbit_self _⟩⟩

@[simp] theorem card_blockIndex : Fintype.card B.BlockIndex = B.count := by
  rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rfl

/-- Transitivity and the block property give a unique translate containing
each root. -/
def indexedPartition (hf : Irreducible f) : IndexedPartition (fun C : B.BlockIndex => C.val) := by
  let _ := Polynomial.Gal.galAction_isPretransitive f ℂ hf
  have hpart : Setoid.IsPartition (orbit f.Gal B.carrier) :=
    (B.isBlock.isBlockSystem (Set.not_subsingleton_iff.mp B.not_subsingleton).nonempty).1
  refine IndexedPartition.mk' _ ?_ ?_ ?_
  · intro C D hne
    exact hpart.pairwiseDisjoint C.property D.property (fun h => hne (Subtype.ext h))
  · intro C
    exact Setoid.nonempty_of_mem_partition hpart C.property
  · intro x
    obtain ⟨C,⟨hC,hx⟩,_⟩ := hpart.2 x
    exact ⟨⟨C,hC⟩,hx⟩

/-- The block containing a complex root. -/
def complexLabel (hf : Irreducible f) : f.rootSet ℂ → B.BlockIndex :=
  (B.indexedPartition hf).index

@[simp] theorem complexLabel_eq_iff (hf : Irreducible f) (x : f.rootSet ℂ) (C : B.BlockIndex) :
    B.complexLabel hf x = C ↔ x ∈ C.val :=
  (B.indexedPartition hf).mem_iff_index_eq.symm

/-- Every translate has the size of the original block. -/
theorem complexLabel_fiber_card (hf : Irreducible f) (C : B.BlockIndex) :
    (partitionFiber (B.complexLabel hf) C).card = B.size := by
  have he : partitionFiber (B.complexLabel hf) C = C.val.toFinite.toFinset := by
    ext x
    simp
  rw [he,←Set.ncard_eq_toFinset_card]
  obtain ⟨g,hg⟩ := C.property
  change g • B.carrier = C.val at hg
  rw [←hg,Set.ncard_smul_set]
  rfl

/-- The block label commutes with the Galois action. -/
theorem complexLabel_equivariant (hf : Irreducible f) (g : f.Gal) (x : f.rootSet ℂ) :
    B.complexLabel hf (g • x) = g • B.complexLabel hf x := by
  apply (B.complexLabel_eq_iff hf _ _).mpr
  change g • x ∈ g • (B.complexLabel hf x).val
  exact Set.smul_mem_smul_set_iff.mpr ((B.indexedPartition hf).mem_index x)

/-- Transporting the block partition to roots in the splitting field. -/
def splittingLabel (hf : Irreducible f) : f.rootSet f.SplittingField → B.BlockIndex :=
  B.complexLabel hf ∘ Gal.rootsEquivRoots f ℂ

theorem splittingLabel_fiber_card (hf : Irreducible f) (C : B.BlockIndex) :
    (partitionFiber (B.splittingLabel hf) C).card = B.size := by
  let e := Gal.rootsEquivRoots f ℂ
  have he : (partitionFiber (B.splittingLabel hf) C).card =
      (partitionFiber (B.complexLabel hf) C).card := by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro x hx
      refine ⟨e.symm x,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply x⟩
      exact (congrArg (B.complexLabel hf) (e.apply_symm_apply x)).trans (Finset.mem_filter.mp hx).2
  exact he.trans (B.complexLabel_fiber_card hf C)

theorem splittingLabel_equivariant (hf : Irreducible f) (g : f.Gal)
    (x : f.rootSet f.SplittingField) :
    B.splittingLabel hf (permuteRoots f g x) = g • B.splittingLabel hf x := by
  have he : Gal.rootsEquivRoots f ℂ (permuteRoots f g x) = g • Gal.rootsEquivRoots f ℂ x := by
    rw [Gal.smul_def]
    exact (congrArg (fun y => Gal.rootsEquivRoots f ℂ (g • y))
      ((Gal.rootsEquivRoots f ℂ).symm_apply_apply x)).symm
  change B.complexLabel hf (Gal.rootsEquivRoots f ℂ (permuteRoots f g x)) = _
  rw [he,B.complexLabel_equivariant]
  rfl

/-- The canonical energy matrix of an actual block of the Galois action. -/
def energyMatrix (hf : Irreducible f) : Matrix (f.rootSet f.SplittingField)
    (f.rootSet f.SplittingField) ℝ := blockProjector (B.splittingLabel hf) B.size

/-- Matrix admissibility and exact trace for an actual Galois block. -/
theorem energyMatrix_data (hf : Irreducible f) :
    (B.energyMatrix hf).PosSemidef ∧ (∀ x, ∑ y, B.energyMatrix hf x y = 0) ∧
      (B.energyMatrix hf).trace = (B.count:ℝ)-1 ∧
      (∀ (g : f.Gal) x y, B.energyMatrix hf (permuteRoots f g x) (permuteRoots f g y) =
        B.energyMatrix hf x y) := by
  have hb : 0 < B.size := by have := B.size_ge_two; omega
  refine ⟨blockProjector_posSemidef _ _,
    blockProjector_row_zero _ hb (B.splittingLabel_fiber_card hf),?_,?_⟩
  · simpa only [energyMatrix,card_blockIndex] using
      blockProjector_trace (B.splittingLabel hf) hb (B.splittingLabel_fiber_card hf)
  · intro g x y
    exact blockProjector_invariant _ hb (B.splittingLabel_fiber_card hf)
      (permuteRoots f g) (MulAction.toPerm g) (B.splittingLabel_equivariant hf g) x y

/-- The global energy estimate for the actual Galois block, with canonical
finite places of the actual splitting field. -/
theorem laguerre_energy_budget {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) :
    let v := PrimeNorms.canonical (H n (s:ℚ)).SplittingField
    (∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (B.energyMatrix hf) p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (B.energyMatrix hf) p = 0) ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (B.energyMatrix hf) p) ≤
        ((B.count:ℝ)-1) *
          ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  let E := (H n (s:ℚ)).SplittingField
  let _ : IsGalois ℚ E := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (H n (s:ℚ)) (IsSplittingField.splittingField _) hf.separable
  let v := PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hb : 0 < B.size := by have := B.size_ge_two; omega
  have hπ (g : E ≃ₐ[ℚ] E) : ∃ τ : Equiv.Perm B.BlockIndex,
      ∀ a, B.splittingLabel hf (permuteRoots (H n (s:ℚ)) g a) = τ (B.splittingLabel hf a) :=
    ⟨MulAction.toPerm (show (H n (s:ℚ)).Gal from g),B.splittingLabel_equivariant hf g⟩
  simpa only [energyMatrix,card_blockIndex] using
    block_energy_budget v hn hs hu ι (B.splittingLabel hf) hb
      (B.splittingLabel_fiber_card hf) hπ

/-- An explicit packet-energy upper bound for every actual Laguerre block.
The prime norms, splitting field, equal block sizes and invariant projector
are all constructed in the proof. -/
theorem laguerre_packet_energy_bound {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) (T : Finset Nat.Primes) (j : Nat.Primes → ℕ)
    (hTn : ∀ p ∈ T, n < p.val) (hTj : ∀ p ∈ T, j p < n)
    (hnode : ∀ p ∈ T, p.val ∣ s+j p) :
    let v := PrimeNorms.canonical (H n (s:ℚ)).SplittingField
    (∑ p ∈ T, (((s+j p).factorization p.val:ℝ)/(n-j p:ℕ)) *
        ((∑ k : B.BlockIndex,
          (partitionOccupation (B.splittingLabel hf) (nodePacket v p n s) k:ℝ)^2)/(B.size:ℝ) -
          (n-j p:ℕ)^2/(n:ℝ)) * Real.log p.val) ≤
      ((B.count:ℝ)-1) *
        ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  let E := (H n (s:ℚ)).SplittingField
  let _ : IsGalois ℚ E := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (H n (s:ℚ)) (IsSplittingField.splittingField _) hf.separable
  let v := PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hb : 0 < B.size := by have := B.size_ge_two; omega
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  have hπ (g : E ≃ₐ[ℚ] E) : ∃ τ : Equiv.Perm B.BlockIndex,
      ∀ a, B.splittingLabel hf (permuteRoots (H n (s:ℚ)) g a) = τ (B.splittingLabel hf a) :=
    ⟨MulAction.toPerm (show (H n (s:ℚ)).Gal from g),B.splittingLabel_equivariant hf g⟩
  simpa only [card_blockIndex] using
    block_packet_energy_bound v hn hs hu ι hsplit (B.splittingLabel hf) hb
      (B.splittingLabel_fiber_card hf) hπ T j hTn hTj hnode

end Laguerre.RootBlock
