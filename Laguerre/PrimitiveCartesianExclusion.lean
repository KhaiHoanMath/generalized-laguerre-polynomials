import Laguerre.PrimitiveCartesianModel
import Laguerre.PrimitiveCartesianCounts
import Laguerre.PrimitiveFixedCountExclusion

/-!
# Excluding actual Cartesian root actions

The common fixed counts of Cartesian families belong to a small explicit
finite set. Dense cubic progressions and actual inertia produce a common
fixed count outside that set. This completes the Cartesian obstruction
without a tame-generator theorem or a divisor-distribution hypothesis.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Filter Primitive

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- For sufficiently large degree in the high parameter range, the
actual root action admits no Cartesian product-action model. -/
theorem exists_no_cartesian_root_action :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s → Irreducible (H n (s:ℚ)) →
      ¬Nonempty (CartesianActionModel (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ)) := by
  obtain ⟨N,hN⟩ := exists_subgroup_fixed_count_avoids_sparse_set
  refine ⟨N,?_⟩
  intro n s hn hs hlarge hf ⟨M⟩
  have hroots : Fintype.card ((H n (s:ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),natDegree_H]
  have hdegree : n=M.lettersCount^M.coordinateCount := hroots.symm.trans M.card_eq
  let E := cartesianCandidateCounts M.lettersCount M.coordinateCount 100000
  have hE : 100000^2*E.card≤4*n := by
    rw [hdegree]
    exact cartesianCandidateCounts_card_bound (by decide : 2≤100000) M.coordinates_two_le
  obtain ⟨I,hfixed,hproper,havoid⟩ := hN n s hn hs hlarge hf E hE
  have hcount := M.fixed_count_eq I
  have hmem := cartesianCommonFixedCount_mem_candidates
    (fun g:I=>M.coordinates g) (fun g:I=>M.letters g) M.letters_two_le
    (by decide : 16≤100000)
    (by rw [←hcount,←hdegree]; exact hproper)
    (by rw [←hcount,←hdegree]; exact hfixed)
  rw [←hcount] at hmem
  exact havoid hmem

end Laguerre
