import Laguerre.EffectiveLargeParameter
import Laguerre.MultiformGaloisConsequences
import Laguerre.ReducibleExceptions

/-!
# The unconditional uniform arithmetic theorem

The varying-rank prime logarithm bound and the simultaneous logarithm bound
are proved inside the import graph. They supply uniform irreducibility and
alternating containment for every positive integral parameter. This proves
the existential arithmetic conclusion of Theorem 1.1 with no additional
mathematical hypothesis.

The file also gives the actual normalized Padé-table corollary, the full
symmetric image in the two negative-discriminant degree classes, and the
finiteness of the reducible positive integral pairs. Extracting an effective
numerical degree threshold and handling the fixed-degree Galois exceptions
via effective Runge theory are separate from the statements proved here.
-/

noncomputable section
namespace Laguerre
open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The arithmetic conclusion of Theorem 1.1: one absolute degree threshold
works for every positive integral parameter. No logarithmic-form or
group-theoretic estimate remains a hypothesis. -/
theorem theorem_one_one : ∃ N : ℕ,UniformFrom N := by
  obtain ⟨Ns,hs⟩ := EffectiveCutoff.uniform_irreducible_with_explicit_large_cutoff
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_irreducible
  let Ni : ℕ := max
    (max 2 ((11+EffectiveCutoff.nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16))
    (max Ns (3^10000))
  exact ⟨max Ni Ng,uniformFrom_max Ni Ng hs hg⟩

/-- The same theorem with the actual Galois permutation action written out. -/
theorem theorem_one_one_explicit :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s →
      Irreducible (H n (s : ℚ)) ∧
        alternatingGroup ((H n (s : ℚ)).rootSet ℂ)≤
          (Gal.galActionHom (H n (s : ℚ)) ℂ).range := by
  classical
  exact theorem_one_one

/-- Uniform eventual irreducibility over the rational field, with no bound
on the positive integral parameter. -/
theorem uniform_irreducibility :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → Irreducible (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := theorem_one_one
  exact ⟨N,fun n s hn hs=>(hN n s hn hs).1⟩

/-- Corollary 1.4 for both actual normalized exponential Padé polynomials.
The same threshold is uniform in the other table index. -/
theorem padeTable_uniform_proved :
    ∃ N : ℕ,
      (∀ a b : ℕ,N≤a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ,N≤b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) := by
  obtain ⟨N,hN⟩ := theorem_one_one
  exact ⟨N,padeTable_uniform hN⟩

/-- In degrees two or three modulo four, the actual Galois image is the
full symmetric group for every positive integral parameter above one
absolute degree threshold. -/
theorem uniform_symmetric_mod_four :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → (n%4=2 ∨ n%4=3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range=⊤ := by
  obtain ⟨N,hN⟩ := theorem_one_one
  refine ⟨N,?_⟩
  intro n s hn hs hmod
  obtain ⟨hi,hg⟩ := hN n s hn hs
  exact ⟨hi,galois_image_eq_top_of_mod_four hs hmod hg⟩

/-- The reducibility part of Corollary 1.2 is unconditional. This assertion
does not include irreducible specializations with exceptional Galois image. -/
theorem reducible_pairs_finite :
    {p : ℕ × ℕ | 0<p.1 ∧ 0<p.2 ∧ ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite := by
  obtain ⟨N,hN⟩ := uniform_irreducibility
  apply (reduciblePairsBelow N).finite_toSet.subset
  intro p hp
  exact (mem_reduciblePairsBelow_of_uniform N hN p.1 p.2).mpr hp

/-- A threshold exists for which the executable bounded-row search lists
exactly every reducible positive integral pair. The threshold is existential;
this theorem does not extract a numerical value for it. -/
theorem exists_exact_reducible_pairs :
    ∃ N : ℕ,∀ n s : ℕ,(n,s)∈reduciblePairsBelow N ↔
      0<n ∧ 0<s ∧ ¬Irreducible (H n (s : ℚ)) := by
  obtain ⟨N,hN⟩ := uniform_irreducibility
  exact ⟨N,mem_reduciblePairsBelow_of_uniform N hN⟩

end Laguerre
