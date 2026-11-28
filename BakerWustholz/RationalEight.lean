/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic021
public import BakerWustholz.RationalBWInterface
@[expose] public section

/-!
# The unconditional rational fixed-eight consequence of Baker–Wüstholz

The checked universal theorem supplies the literal degree-one premise of
`RationalBWInterface`. No transcendence hypothesis remains in the theorem below.
The explicit constant is `2^128`; this is a fixed-rank consequence and does not
assert the arbitrary-rank Matveev estimate used elsewhere in the Laguerre project.
-/

noncomputable section
namespace LaguerreBWRational
open scoped BigOperators

theorem literalRationalBakerWustholz : LiteralRationalBakerWustholz := by
  intro n hn α hα c N hN hc hne
  simpa [rationalBWConstant, rationalModifiedHeight, BakerWustholz.C,
    BakerWustholz.modifiedHeight] using
      Submission.bakerWustholz_linearForms_logs hn (Rat.castHom ℂ) α hα c hN hc hne

/-- An unconditional eight-term rational logarithmic lower bound. -/
theorem rational_eight_logarithm_lower_bound
    {ι : Type} [Fintype ι] (ht : Fintype.card ι ≤ 8)
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ 1 ≤ A i)
    (hB : 1 ≤ B) (hc : ∀ i, |(c i : ℝ)| ≤ B)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^128 * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| :=
  fixed_eight_of_literal_baker_wustholz literalRationalBakerWustholz
    ht a b c A B ha hb hA hB hc hne

#print axioms literalRationalBakerWustholz
#print axioms rational_eight_logarithm_lower_bound
end LaguerreBWRational
