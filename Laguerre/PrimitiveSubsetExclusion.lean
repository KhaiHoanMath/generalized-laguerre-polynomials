import Laguerre.PrimitiveSubsetModel
import Laguerre.PrimitiveSubsetOrbitCounts
import Laguerre.PrimitiveSubsetCandidateBounds
import Laguerre.PrimitiveFixedCountGeneral

/-!
# Excluding actual proper-subset root actions

The common invariant subsets of a subgroup are counted by its bounded
orbit histogram. All possible counts lie in a sparse finite set. Actual
inertia and the dense cubic progression theorem produce a common fixed
count outside that set, ruling out the entire subset-action model.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Filter Primitive Finset
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem exists_no_subset_root_action_of_letter_cutoff (L : ℕ)
    (hL : 25000000≤L) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s → Irreducible (H n (s:ℚ)) →
      ¬Nonempty (SubsetActionModel (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ)) := by
  obtain ⟨N,hN⟩ := exists_subgroup_fixed_count_avoids_sparse_set_general
    1000000 64 (by decide) (by decide)
  refine ⟨max N (2^L+1),?_⟩
  intro n s hn hs hlarge hf ⟨M⟩
  have hroots : Fintype.card ((H n (s:ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),natDegree_H]
  have hdegree : n=M.lettersCount.choose M.subsetSize := hroots.symm.trans M.card_eq
  have hthreshold : 2^L<n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    ((le_max_right N (2^L+1)).trans hn)
  have hm := hL.trans (letters_ge_of_large_subset_degree hdegree hthreshold)
  let T := 4*M.lettersCount/1000000
  have hT : 1000000*T≤4*M.lettersCount := Nat.mul_div_le _ _
  obtain ⟨E,hE,hmem⟩ := exists_sparse_bounded_sum_values hm M.subset_two_le
    M.subset_lt_half hT (subsetCandidateCount M.lettersCount M.subsetSize)
  have hE' : 1000000^2*E.card≤64*n := by rwa [hdegree]
  obtain ⟨I,hfixed,_hproper,havoid⟩ := hN n s ((le_max_left ..).trans hn)
    hs hlarge hf E hE'
  let : Fintype I := Fintype.ofFinite I
  let : MulAction I (Fin M.lettersCount) := M.subgroupAction I
  have hcount := M.fixed_count_eq I
  have hℓ : 1≤M.subsetSize := (by decide : 1≤2).trans M.subset_two_le
  have hsupp := commonMovedLetters_bound_of_commonFixedSubsets (G:=I) (α:=Fin M.lettersCount)
    hℓ (by simpa only [Fintype.card_fin] using M.subset_lt_half.le)
    (by decide : 1≤1000000) (by
      simpa only [Fintype.card_fin,←hdegree,←hcount] using hfixed)
  obtain ⟨v,hv,hvcount⟩ := exists_commonFixedSubsets_encoding (G:=I) (α:=Fin M.lettersCount) hℓ
  have hvT : (∑i,v i)≤T := by
    rw [hv]
    apply (Nat.le_div_iff_mul_le (by decide : 0<1000000)).mpr
    simpa only [Fintype.card_fin,Nat.mul_comm] using hsupp
  have hvE := hmem v hvT
  rw [Fintype.card_fin] at hvcount
  rw [←hvcount,←hcount] at hvE
  exact havoid hvE

/-- For sufficiently large degree in the high parameter range, the
actual Galois action on the roots has no proper-subset-action model. -/
theorem exists_no_subset_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s → Irreducible (H n (s:ℚ)) →
      ¬Nonempty (SubsetActionModel (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ)) :=
  exists_no_subset_root_action_of_letter_cutoff 25000000 le_rfl

end Laguerre
