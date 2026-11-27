import Laguerre.PrimitiveSubsetOrbitCounts
import Laguerre.PrimitiveSubsetCandidateBounds

/-!
# A uniform sparse set of common invariant-subset counts

For a fixed base degree and proper subset size, all subgroup common fixed
counts sufficiently close to the full subset degree belong to one finite
set of size quadratic in the allowed relative deficit. The candidate set
is independent of the group and its action. This theorem is the finite
combinatorial input to the arithmetic exclusion of subset root actions.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset
open scoped Classical

/-- A group-independent set containing all near-total common fixed counts
for actions on `ℓ`-subsets of an `m`-element set. -/
def subsetFixedCandidateSet (m ℓ : ℕ) : Finset ℕ :=
  boundedSumValues ℓ (4*m/1000000) (subsetCandidateCount m ℓ)

/-- The candidate set has size at most `64/1000000²` of the subset degree. -/
theorem subsetFixedCandidateSet_card_bound {m ℓ : ℕ}
    (hm : 25000000≤m) (hℓ : 2≤ℓ) (hhalf : 2*ℓ<m) :
    1000000^2*(subsetFixedCandidateSet m ℓ).card≤64*m.choose ℓ := by
  apply (Nat.mul_le_mul_left _ (boundedSumValues_card_le _ _ _)).trans
  exact sparse_histogram_choose_bound hm hℓ hhalf (Nat.mul_div_le _ _)

/-- High common fixed-subset ratio forces membership in the same candidate
set for every finite group and every action on the base letters. -/
theorem commonFixedSubsets_mem_candidateSet
    {G α : Type*} [Group G] [Fintype G] [Fintype α] [DecidableEq α] [MulAction G α]
    {ℓ : ℕ} (hℓ : 1≤ℓ) (hhalf : 2*ℓ≤Fintype.card α)
    (hfixed : 999999*(Fintype.card α).choose ℓ ≤
      1000000*(commonFixedSubsets G α ℓ).card) :
    (commonFixedSubsets G α ℓ).card∈subsetFixedCandidateSet (Fintype.card α) ℓ := by
  have hsupp := commonMovedLetters_bound_of_commonFixedSubsets
    (G:=G) (α:=α) hℓ hhalf (by decide : 1≤1000000) hfixed
  obtain ⟨v,hv,hcount⟩ := exists_commonFixedSubsets_encoding (G:=G) (α:=α) hℓ
  rw [hcount]
  apply mem_boundedSumValues
  rw [hv]
  apply (Nat.le_div_iff_mul_le (by decide : 0<1000000)).mpr
  simpa only [Nat.mul_comm] using hsupp

/-- The sparse candidate theorem, with its uniform quantification over
all finite group actions stated explicitly. -/
theorem exists_sparse_common_fixed_subset_counts {m ℓ : ℕ}
    (hm : 25000000≤m) (hℓ : 2≤ℓ) (hhalf : 2*ℓ<m) :
    ∃ E : Finset ℕ, 1000000^2*E.card≤64*m.choose ℓ ∧
      ∀ (G : Type) [Group G] [Fintype G] [MulAction G (Fin m)],
        999999*m.choose ℓ≤1000000*(commonFixedSubsets G (Fin m) ℓ).card →
        (commonFixedSubsets G (Fin m) ℓ).card∈E := by
  refine ⟨subsetFixedCandidateSet m ℓ,subsetFixedCandidateSet_card_bound hm hℓ hhalf,?_⟩
  intro G _ _ _ hfixed
  have hhalf' : 2*ℓ≤Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using hhalf.le
  have hfixed' : 999999*(Fintype.card (Fin m)).choose ℓ≤
      1000000*(commonFixedSubsets G (Fin m) ℓ).card := by
    simpa only [Fintype.card_fin] using hfixed
  simpa only [Fintype.card_fin] using
    commonFixedSubsets_mem_candidateSet (G:=G) (α:=Fin m) (by omega) hhalf' hfixed'

end Laguerre.Primitive
