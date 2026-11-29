import Laguerre.EffectiveTheoremOneOne
import Laguerre.ExplicitChebyshev
import Laguerre.PadeTable
import Laguerre.PositiveDiscriminant
import Laguerre.ReducibleExceptions

/-!
# The effective uniform arithmetic theorem

`theoremOneOneCutoff` is a closed, computable natural-number expression.
The explicit Chebyshev estimate and all logarithmic, factor, and finite-group
estimates are proved inside the import graph. Theorem 1.1 therefore has an
absolute effective degree cutoff, uniform over every positive integral
parameter, with no additional mathematical hypothesis.

The same cutoff gives the normalized Padé-table corollary and the full
symmetric image in the two negative-discriminant degree classes. The
computable finite set `effectiveReduciblePairs` contains exactly the
reducible positive integral pairs. Its enormous finite search has not been
executed. Fixed-degree exceptional Galois images and their effective Runge
analysis are separate from the statements proved here.
-/

namespace Laguerre

/-- A closed natural expression for an effective absolute cutoff in
Theorem 1.1. It uses natural arithmetic, powers, factorials, maxima, and
finite recursions; no chosen real asymptotic threshold occurs in it. -/
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

/-- An executable finite set with exactly the reducible positive integral
pairs. This definition specifies the search; it does not execute it. -/
def effectiveReduciblePairs : Finset (ℕ × ℕ) :=
  reduciblePairsBelow theoremOneOneCutoff

end Laguerre

noncomputable section
namespace Laguerre
open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The complete effective conclusion of Theorem 1.1, at the named
computable absolute cutoff and with no analytic or arithmetic premise. -/
theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff :=
  EffectiveCutoff.uniformFrom_explicit_of_theta (T := 2000000)
    (fun _ hx => ExplicitPNT.theta_error hx)

/-- The effective theorem with the actual Galois permutation action
written out, and with the same fixed cutoff for every positive parameter. -/
theorem theorem_one_one_effective_explicit :
    ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧
        alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
          (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  theorem_one_one_effective

/-- The existential form of Theorem 1.1, with the explicit cutoff as its
witness. No logarithmic-form or group-theoretic estimate remains a premise. -/
theorem theorem_one_one : ∃ N : ℕ, UniformFrom N :=
  ⟨theoremOneOneCutoff, theorem_one_one_effective⟩

/-- The same existential theorem with the actual root action written out. -/
theorem theorem_one_one_explicit :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧
        alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
          (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  theorem_one_one

/-- Uniform irreducibility at the same computable degree cutoff. -/
theorem uniform_irreducibility_effective :
    ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) :=
  fun n s hn hs => (theorem_one_one_effective n s hn hs).1

/-- Uniform eventual irreducibility over the rational field, with no
bound on the positive integral parameter. -/
theorem uniform_irreducibility :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) :=
  ⟨theoremOneOneCutoff, uniform_irreducibility_effective⟩

/-- Effective Corollary 1.4 for both actual normalized exponential Padé
polynomials. The cutoff is uniform in the other table index. -/
theorem padeTable_uniform_effective :
    (∀ a b : ℕ, theoremOneOneCutoff ≤ a →
      Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b)) ∧
    (∀ a b : ℕ, theoremOneOneCutoff ≤ b →
      Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b)) :=
  padeTable_uniform theorem_one_one_effective

/-- The existential form of the actual normalized Padé-table corollary. -/
theorem padeTable_uniform_proved :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) :=
  ⟨theoremOneOneCutoff, padeTable_uniform_effective⟩

/-- In degrees two or three modulo four, the actual Galois image is the
full symmetric group at the same computable absolute degree cutoff. -/
theorem uniform_symmetric_mod_four_effective :
    ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s → (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  intro n s hn hs hmod
  obtain ⟨hi, hg⟩ := theorem_one_one_effective n s hn hs
  exact ⟨hi, galois_image_eq_top_of_mod_four hs hmod hg⟩

/-- The existential form of the uniform symmetric-image consequence. -/
theorem uniform_symmetric_mod_four :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  ⟨theoremOneOneCutoff, uniform_symmetric_mod_four_effective⟩

/-- The computable search has exactly the intended mathematical meaning.
This concerns reducibility, not exceptional irreducible Galois images. -/
theorem mem_effectiveReduciblePairs (n s : ℕ) :
    (n, s) ∈ effectiveReduciblePairs ↔
      0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ)) :=
  mem_reduciblePairsBelow_of_uniform theoremOneOneCutoff
    uniform_irreducibility_effective n s

/-- The reducibility part of Corollary 1.2 is unconditional and has a
computable finite-set witness. The search need not be run for this proof. -/
theorem reducible_pairs_finite :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite := by
  -- Keep the finite-set argument symbolic so elaboration never evaluates
  -- the enormous, but computable, global exception search.
  have hfinite (F : Finset (ℕ × ℕ))
      (hF : ∀ n s : ℕ, (n, s) ∈ F ↔
        0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ))) :
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite := by
    apply F.finite_toSet.subset
    rintro ⟨n, s⟩ hp
    exact (hF n s).mpr hp
  exact hfinite effectiveReduciblePairs mem_effectiveReduciblePairs

/-- The bounded-row search at the extracted degree cutoff lists exactly
all reducible positive integral pairs. The enormous search is specified,
but is not executed by this theorem. -/
theorem exists_exact_reducible_pairs :
    ∃ N : ℕ, ∀ n s : ℕ, (n, s) ∈ reduciblePairsBelow N ↔
      0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ)) :=
  ⟨theoremOneOneCutoff,
    mem_reduciblePairsBelow_of_uniform theoremOneOneCutoff uniform_irreducibility_effective⟩

end Laguerre
