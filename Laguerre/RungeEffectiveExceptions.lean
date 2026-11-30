import Laguerre.TheoremOneOne
import Laguerre.LowDegreeArithmetic
import Laguerre.RungeLaguerreInfinityOrbits
import Laguerre.RungeLaguerreSpecializationPoints
import Laguerre.RungeLaguerreSpecializationImage

/-!
# Assembly of the finite arithmetic exception set

The effective uniform degree cutoff leaves only finitely many degrees.
The low degrees have no exceptions, and the reducible pairs already have
an exact finite enumeration. Consequently the remaining task is the
fixed-degree finiteness of irreducible specializations whose actual
Galois action misses the alternating group.
-/

noncomputable section
namespace Laguerre.RungeEffective

open Polynomial
open RungeInfinity
open scoped Classical

/-- The actual specialized image gives a rational point of its own
fixed-field cover. No proper-group classification enters this step. -/
theorem canonical_image_has_rational_specialization (n : ℕ) (s : ℚ) (hs : 0 < s) :
    ∃ ψ : integralClosure ℚ[X]
        (IntermediateField.fixedField (laguerreCanonicalSpecializationEmbedding n s hs).range)
          →ₐ[ℚ] ℚ,
      ψ (algebraMap ℚ[X] _ X) = s := by
  apply (laguerre_canonical_rationalSpecialization_iff_specialized_containment n s hs
    (laguerreCanonicalSpecializationEmbedding n s hs).range).mpr
  refine ⟨1, ?_⟩
  intro g hg
  exact ⟨g, hg, by simp⟩

/-- A finite union over the actual generic subgroups converts
fixed-field rational-point finiteness into an irreducible exception row. -/
theorem irreducible_galois_row_finite_of_fixedFields (n : ℕ) (hn : 5 ≤ n)
    (hfixed : ∀ U : Subgroup (Gal(GenericField n / Base)),
      MulAction.IsPretransitive (U.map (rootAction (by omega : 0 < n))) (Nodes n) →
      ¬alternatingGroup (Nodes n) ≤ U.map (rootAction (by omega : 0 < n)) →
      Set.Finite {s : ℕ | 0 < s ∧
        ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
          ψ (algebraMap ℚ[X] _ X) = (s : ℚ)}) :
    Set.Finite {s : ℕ | 0 < s ∧ Irreducible (H n (s : ℚ)) ∧
      ¬ContainsAlternating (H n (s : ℚ))} := by
  let hpos : 0 < n := by omega
  let I := {U : Subgroup (Gal(GenericField n / Base)) //
    MulAction.IsPretransitive (U.map (rootAction hpos)) (Nodes n) ∧
      ¬alternatingGroup (Nodes n) ≤ U.map (rootAction hpos)}
  let points : I → Set ℕ := fun U ↦ {s | 0 < s ∧
    ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U.val) →ₐ[ℚ] ℚ,
      ψ (algebraMap ℚ[X] _ X) = (s : ℚ)}
  have hfin : (⋃ U : I, points U).Finite :=
    Set.finite_iUnion (fun U ↦ hfixed U.val U.property.1 U.property.2)
  apply hfin.subset
  rintro s ⟨hs, hi, hbad⟩
  have hsQ : 0 < (s : ℚ) := by exact_mod_cast hs
  let U := (laguerreCanonicalSpecializationEmbedding n (s : ℚ) hsQ).range
  have htrans : MulAction.IsPretransitive (U.map (rootAction hpos)) (Nodes n) :=
    specialized_image_isPretransitive hpos (s : ℚ) hsQ hi
  have hmiss : ¬alternatingGroup (Nodes n) ≤ U.map (rootAction hpos) :=
    specialized_image_not_containsAlternating hpos (s : ℚ) hsQ hbad
  exact Set.mem_iUnion.mpr ⟨⟨U, htrans, hmiss⟩, hs,
    canonical_image_has_rational_specialization n (s : ℚ) hsQ⟩

/-- Finite irreducible Galois-exception rows, together with the proved
uniform theorem, give finitely many Galois-exception pairs. -/
theorem galois_exception_pairs_finite_of_rows
    (hrows : ∀ n : ℕ, 5 ≤ n →
      Set.Finite {s : ℕ | 0 < s ∧ Irreducible (H n (s : ℚ)) ∧
        ¬ContainsAlternating (H n (s : ℚ))}) :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      ¬ContainsAlternating (H p.1 (p.2 : ℚ))} := by
  let row : ℕ → Set ℕ := fun n ↦ {s | 0 < n ∧ 0 < s ∧
    Irreducible (H n (s : ℚ)) ∧ ¬ContainsAlternating (H n (s : ℚ))}
  have hrow : ∀ n, (row n).Finite := by
    intro n
    by_cases hn : 5 ≤ n
    · exact (hrows n hn).subset (fun _ hs ↦ hs.2)
    · apply Set.finite_empty.subset
      intro s hs
      exact (hn (five_le_degree_of_arithmetic_exception hs.1 hs.2.1
        (Or.inr hs.2.2.2))).elim
  let S : Set (ℕ × ℕ) := ⋃ n ∈ (Finset.range theoremOneOneCutoff : Set ℕ),
    (Prod.mk n) '' row n
  have hS : S.Finite :=
    (Finset.range theoremOneOneCutoff).finite_toSet.biUnion
      (fun n _ ↦ (hrow n).image (Prod.mk n))
  apply (reducible_pairs_finite.union hS).subset
  rintro ⟨n, s⟩ ⟨hn, hs, hbad⟩
  by_cases hi : Irreducible (H n (s : ℚ))
  · right
    have hncut : n < theoremOneOneCutoff := by
      by_contra! hncut
      exact hbad (theorem_one_one_effective n s hncut hs).2
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hncut, ?_⟩⟩
    exact Set.mem_image_of_mem (Prod.mk n) ⟨hn, hs, hi, hbad⟩
  · exact Or.inl ⟨hn, hs, hi⟩

/-- Reducibility and failure of alternating containment form a finite
combined exception set once the irreducible Galois rows are finite. -/
theorem arithmetic_exception_pairs_finite_of_rows
    (hrows : ∀ n : ℕ, 5 ≤ n →
      Set.Finite {s : ℕ | 0 < s ∧ Irreducible (H n (s : ℚ)) ∧
        ¬ContainsAlternating (H n (s : ℚ))}) :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      (¬Irreducible (H p.1 (p.2 : ℚ)) ∨ ¬ContainsAlternating (H p.1 (p.2 : ℚ)))} := by
  apply (reducible_pairs_finite.union (galois_exception_pairs_finite_of_rows hrows)).subset
  rintro ⟨n, s⟩ ⟨hn, hs, hbad⟩
  exact hbad.elim (fun h ↦ Or.inl ⟨hn, hs, h⟩) (fun h ↦ Or.inr ⟨hn, hs, h⟩)

/-- The only analytic input to the global Galois conclusion is finiteness
of the actual eligible fixed-field covers at positive integral parameters. -/
theorem galois_exception_pairs_finite_of_fixedFields
    (hfixed : ∀ (n : ℕ) (hn : 5 ≤ n) (U : Subgroup (Gal(GenericField n / Base))),
      MulAction.IsPretransitive (U.map (rootAction (by omega : 0 < n))) (Nodes n) →
      ¬alternatingGroup (Nodes n) ≤ U.map (rootAction (by omega : 0 < n)) →
      Set.Finite {s : ℕ | 0 < s ∧
        ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
          ψ (algebraMap ℚ[X] _ X) = (s : ℚ)}) :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      ¬ContainsAlternating (H p.1 (p.2 : ℚ))} :=
  galois_exception_pairs_finite_of_rows (fun n hn ↦
    irreducible_galois_row_finite_of_fixedFields n hn (hfixed n hn))

/-- The same fixed-field input gives finiteness of all positive integral
arithmetic exceptions in Corollary 1.2. -/
theorem arithmetic_exception_pairs_finite_of_fixedFields
    (hfixed : ∀ (n : ℕ) (hn : 5 ≤ n) (U : Subgroup (Gal(GenericField n / Base))),
      MulAction.IsPretransitive (U.map (rootAction (by omega : 0 < n))) (Nodes n) →
      ¬alternatingGroup (Nodes n) ≤ U.map (rootAction (by omega : 0 < n)) →
      Set.Finite {s : ℕ | 0 < s ∧
        ∃ ψ : integralClosure ℚ[X] (IntermediateField.fixedField U) →ₐ[ℚ] ℚ,
          ψ (algebraMap ℚ[X] _ X) = (s : ℚ)}) :
    Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      (¬Irreducible (H p.1 (p.2 : ℚ)) ∨ ¬ContainsAlternating (H p.1 (p.2 : ℚ)))} :=
  arithmetic_exception_pairs_finite_of_rows (fun n hn ↦
    irreducible_galois_row_finite_of_fixedFields n hn (hfixed n hn))

end Laguerre.RungeEffective
