import Laguerre.PrimitiveDoubleTransitive
import Laguerre.PrimitiveSmallSupport
import Laguerre.CubicAlternating

/-!
# Alternating containment from actual double transitivity

Above the cubic parameter boundary, the proved progression and inertia
arguments supply a nonidentity permutation moving at most one tenth of
the roots. The elementary doubly transitive support bound then applies.
Below that boundary the existing prime-cycle proof gives containment.
No finite-group classification or logarithmic estimate is assumed here.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Uniformly for large degree, actual double transitivity suffices for
alternating containment, with no classification hypothesis. -/
theorem exists_two_pretransitive_containsAlternating :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      IsMultiplyPretransitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) 2 →
      ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Ns,hs⟩ := exists_smallSupport 10 (by decide)
  obtain ⟨Nc,hc⟩ := exists_cubic_containsAlternating
  refine ⟨max Ns Nc,?_⟩
  intro n s hn hpos hf htwo
  by_cases hsmall : (s:ℝ)≤(n:ℝ)^3/(10*Real.log n)
  · exact hc n s ((le_max_right ..).trans hn) hpos hsmall hf
  obtain ⟨g,hgne,hgsupport⟩ := hs n s ((le_max_left ..).trans hn) hpos
    (lt_of_not_ge hsmall) hf
  have hperm : (toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ))≠1 := by
    intro h
    apply hgne
    apply Gal.galActionHom_injective (H n (s:ℚ)) ℂ
    rw [map_one]
    exact h
  have hcard : Fintype.card ((H n (s:ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),
      natDegree_H]
  exact Primitive.alternatingGroup_le_range_of_two_pretransitive_small_support
    htwo g hperm (by simpa only [hcard] using hgsupport)

end Laguerre
