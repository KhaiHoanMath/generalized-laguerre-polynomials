import Laguerre.GaloisPrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# Certifying a splitting field by polynomial identities

An irreducible modulus `f`, a complete factorization over `ℚ[X]/(f)`,
and an expression for its generator in the listed roots certify that the
quotient is the actual splitting field. Thus its degree, and alternating
containment, follow from exact polynomial data.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset

/-- A quotient presentation with a complete root factorization and an
explicit generation identity is an actual splitting field. -/
theorem isSplittingField_of_root_presentation
    {n : ℕ} (p f : ℚ[X]) (hp : p ≠ 0) (hf : Irreducible f)
    (r : Fin n → ℚ[X]) (t : ℕ)
    (hfactor : p.map (AdjoinRoot.of f) =
      ∏ i : Fin n, (X - C (AdjoinRoot.mk f (r i))))
    (hgen : f ∣ (∑ i : Fin n, C ((t : ℚ) ^ i.val) * r i) - X) :
    let : Fact (Irreducible f) := ⟨hf⟩
    p.IsSplittingField ℚ (AdjoinRoot f) := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let z : Fin n → AdjoinRoot f := fun i => AdjoinRoot.mk f (r i)
  have hz (i : Fin n) : z i ∈ p.rootSet (AdjoinRoot f) := by
    apply mem_rootSet.mpr
    refine ⟨hp, ?_⟩
    rw [← eval_map_algebraMap]
    change (p.map (AdjoinRoot.of f)).eval (z i) = 0
    rw [hfactor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])
  have hroot : AdjoinRoot.root f = weightedRootSum z t := by
    have hg := (AdjoinRoot.mk_eq_zero (f := f)).mpr hgen
    rw [map_sub, map_sum, AdjoinRoot.mk_X] at hg
    apply (sub_eq_zero.mp hg).symm.trans
    simp only [weightedRootSum, map_mul, AdjoinRoot.mk_C]
    congr 1
    ext i
    simp only [map_pow, map_natCast, z]
  refine ⟨?_, ?_⟩
  · change (p.map (AdjoinRoot.of f)).Splits
    rw [hfactor]
    exact Splits.prod (fun i _ => Splits.X_sub_C (z i))
  · let A := Algebra.adjoin ℚ (p.rootSet (AdjoinRoot f))
    have hmem : AdjoinRoot.root f ∈ A := by
      rw [hroot]
      apply Subalgebra.sum_mem
      intro i _
      apply Subalgebra.mul_mem
      · exact Subalgebra.pow_mem A (Subalgebra.natCast_mem A t) i.val
      · exact Algebra.subset_adjoin (hz i)
    have hle : Algebra.adjoin ℚ {AdjoinRoot.root f} ≤ A := by
      rw [Algebra.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hmem
    rw [AdjoinRoot.adjoinRoot_eq_top] at hle
    exact top_le_iff.mp hle

/-- The certified field degree is exactly the degree of the irreducible
modulus, so alternating containment reduces to natural arithmetic. -/
theorem containsAlternating_iff_of_root_presentation
    {n : ℕ} (p f : ℚ[X]) (hsep : p.Separable) (hdeg : 2 ≤ p.natDegree)
    (hf : Irreducible f) (r : Fin n → ℚ[X]) (t : ℕ)
    (hfactor : p.map (AdjoinRoot.of f) =
      ∏ i : Fin n, (X - C (AdjoinRoot.mk f (r i))))
    (hgen : f ∣ (∑ i : Fin n, C ((t : ℚ) ^ i.val) * r i) - X) :
    ContainsAlternating p ↔ p.natDegree.factorial ≤ 2 * f.natDegree := by
  let : Fact (Irreducible f) := ⟨hf⟩
  have hp : p ≠ 0 := by intro h; simp [h] at hdeg
  have : p.IsSplittingField ℚ (AdjoinRoot f) :=
    isSplittingField_of_root_presentation p f hp hf r t hfactor hgen
  rw [containsAlternating_iff_factorial_le_two_mul_finrank hsep hdeg (AdjoinRoot f)]
  change p.natDegree.factorial ≤
    2 * Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) ↔ _
  rw [finrank_quotient_span_eq_natDegree]

end Laguerre
