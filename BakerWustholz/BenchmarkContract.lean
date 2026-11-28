/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic021
public import BakerWustholz.BenchmarkFixture
public import BakerWustholz.BenchmarkStatement
@[expose] public section
namespace BWBenchmarkContract
theorem bakerWustholz_linearForms_logs {n : ℕ} (hn : 0 < n)
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (b : Fin n → ℤ) {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B)
    (hΛ_ne_zero : (∑ i, (b i : ℂ) * Complex.log (φ (α i))) ≠ 0) :
    Real.log ‖∑ i, (b i : ℂ) * Complex.log (φ (α i))‖
      ≥ -(BWBenchmarkFixture.BakerWustholz.C n (Module.finrank ℚ K)
          * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BWBenchmarkFixture.BakerWustholz.modifiedHeight φ (α i)) :=
  Submission.bakerWustholz_linearForms_logs hn φ α hα b hB hbB hΛ_ne_zero
end BWBenchmarkContract
#print axioms BWBenchmarkContract.bakerWustholz_linearForms_logs

namespace BWBenchmarkContract
/-- The full proposition is elaborated in an environment importing only the benchmark fixture. -/
theorem exact_universal_contract : BWBenchmarkSpecification.Statement :=
  @Submission.bakerWustholz_linearForms_logs
end BWBenchmarkContract
#print axioms BWBenchmarkContract.exact_universal_contract
