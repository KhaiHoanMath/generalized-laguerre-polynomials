import Laguerre.ExactMonicFactorSearch
import Laguerre.ExactLinearProduct
import Laguerre.GaloisSplittingPresentation
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi

/-!
# Executable verification of splitting-field certificates

The certificate consists entirely of natural numbers and finite integer
or rational polynomial expressions. The verifier checks irreducibility of
the modulus, the coefficients of a complete linear factorization modulo
that modulus, and a generation identity. Its soundness theorem identifies
the resulting field with the actual splitting field.
-/

namespace Laguerre
open Polynomial Finset
set_option backward.isDefEq.respectTransparency.types false

/-- Finite exact data presenting a degree-`n` polynomial's splitting field.
The quotients witness polynomial divisibilities, so checking them needs
only rational arithmetic. -/
structure GaloisSplittingCertificate (n : ℕ) where
  modulus : ExactPolynomialCode ℤ
  roots : Fin n → ExactPolynomialCode ℚ
  factorQuotients : Fin (n + 1) → ExactPolynomialCode ℚ
  separator : ℕ
  generatorQuotient : ExactPolynomialCode ℚ
  deriving Encodable

namespace GaloisSplittingCertificate
open ExactPolynomialCode

/-- The integer modulus interpreted with rational coefficients. -/
def rationalModulus {n : ℕ} (c : GaloisSplittingCertificate n) : ExactPolynomialCode ℚ :=
  c.modulus.map (Int.castRingHom ℚ)

/-- The difference between the proposed primitive combination and `X`. -/
def generatorDifference {n : ℕ} (c : GaloisSplittingCertificate n) : ExactPolynomialCode ℚ :=
  add (sumFin fun i : Fin n => mul (const ((c.separator : ℚ) ^ i.val)) (c.roots i))
    (neg var)

/-- Exact verification of every datum, including the complete factorization. -/
def verify {n : ℕ} (p : ExactPolynomialCode ℤ) (c : GaloisSplittingCertificate n) : Bool :=
  c.modulus.irreducibleMonic && decide (p.natDegree = n) &&
    decide (∀ k : Fin (n + 1),
      (mul c.rationalModulus (c.factorQuotients k)).equal
        (add (linearProductCoeff (List.ofFn c.roots) k)
          (neg (const (((p.map (Int.castRingHom ℚ)).coeff k))))) = true) &&
    (mul c.rationalModulus c.generatorQuotient).equal c.generatorDifference

theorem verify_iff {n : ℕ} (p : ExactPolynomialCode ℤ) (c : GaloisSplittingCertificate n) :
    c.verify p = true ↔
      (c.modulus.polynomial.Monic ∧ Irreducible c.rationalModulus.polynomial) ∧
      p.polynomial.natDegree = n ∧
      (∀ k : Fin (n + 1),
        c.rationalModulus.polynomial * (c.factorQuotients k).polynomial =
          (linearProductCoeff (List.ofFn c.roots) k).polynomial -
            C ((p.polynomial.map (Int.castRingHom ℚ)).coeff k)) ∧
      c.rationalModulus.polynomial * c.generatorQuotient.polynomial =
        (∑ i : Fin n, C ((c.separator : ℚ) ^ i.val) * (c.roots i).polynomial) - X := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, irreducibleMonic_eq_true,
    natDegree_eq, equal_eq_true, generatorDifference, polynomial_sumFin,
    polynomial, ← sub_eq_add_neg, rationalModulus, polynomial_map,
    ← coeff_polynomial]
  tauto

noncomputable section

/-- Verified coefficient identities give the complete factorization in
the quotient field, rather than merely a list of roots. -/
theorem factorization {n : ℕ} (p : ExactPolynomialCode ℤ)
    (c : GaloisSplittingCertificate n) (hc : c.verify p = true) :
    (p.polynomial.map (Int.castRingHom ℚ)).map (AdjoinRoot.of c.rationalModulus.polynomial) =
      ∏ i : Fin n, (X - C (AdjoinRoot.mk c.rationalModulus.polynomial (c.roots i).polynomial)) := by
  classical
  obtain ⟨⟨_, hi⟩, hn, hfactor, _⟩ := (verify_iff p c).mp hc
  let f := c.rationalModulus.polynomial
  have : Fact (Irreducible f) := ⟨hi⟩
  have h := map_eq_linearProduct_of_coeff (AdjoinRoot.mk f)
    (p.polynomial.map (Int.castRingHom ℚ)) (List.ofFn c.roots) ?_ ?_
  · simpa only [AdjoinRoot.of, List.map_ofFn, List.prod_ofFn, Function.comp_def, f] using h
  · rw [natDegree_map_eq_of_injective Int.cast_injective, hn, List.length_ofFn]
  · intro k
    have hk : k.val < n + 1 := by simpa only [List.length_ofFn] using k.isLt
    have hdiv : f ∣ (linearProductCoeff (List.ofFn c.roots) k.val).polynomial -
        C ((p.polynomial.map (Int.castRingHom ℚ)).coeff k.val) :=
      ⟨(c.factorQuotients ⟨k.val, hk⟩).polynomial, (hfactor ⟨k.val, hk⟩).symm⟩
    exact (AdjoinRoot.mk_eq_mk (f := f)).mpr hdiv

/-- The actual splitting field has exactly the modulus degree recorded by
a successfully verified certificate. -/
theorem splittingDegree_eq {n : ℕ} (p : ExactPolynomialCode ℤ)
    (c : GaloisSplittingCertificate n) (hc : c.verify p = true)
    (hp : p.polynomial ≠ 0) :
    Module.finrank ℚ (p.polynomial.map (Int.castRingHom ℚ)).SplittingField =
      c.modulus.natDegree := by
  obtain ⟨⟨hm, hi⟩, _, _, hg⟩ := (verify_iff p c).mp hc
  let f := c.rationalModulus.polynomial
  let q := p.polynomial.map (Int.castRingHom ℚ)
  have : Fact (Irreducible f) := ⟨hi⟩
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have : q.IsSplittingField ℚ (AdjoinRoot f) :=
    isSplittingField_of_root_presentation q f hq hi (fun i => (c.roots i).polynomial)
      c.separator (c.factorization p hc) ⟨c.generatorQuotient.polynomial, hg.symm⟩
  rw [← (IsSplittingField.algEquiv (AdjoinRoot f) q).toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) = _
  rw [finrank_quotient_span_eq_natDegree, natDegree_eq]
  simpa only [f, rationalModulus, polynomial_map] using hm.natDegree_map (Int.castRingHom ℚ)

/-- The accepted finite certificate decides containment for the actual
Galois action on complex roots. -/
theorem containsAlternating_iff {n : ℕ} (p : ExactPolynomialCode ℤ)
    (c : GaloisSplittingCertificate n) (hc : c.verify p = true)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable)
    (hn : 2 ≤ n) :
    ContainsAlternating (p.polynomial.map (Int.castRingHom ℚ)) ↔
      n.factorial ≤ 2 * c.modulus.natDegree := by
  have hdegree := ((verify_iff p c).mp hc).2.1
  have hp : p.polynomial ≠ 0 := by intro h; simp [h] at hdegree; omega
  have hqdegree : (p.polynomial.map (Int.castRingHom ℚ)).natDegree = n := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, hdegree]
  rw [containsAlternating_iff_factorial_le_two_mul_splittingDegree hsep
    (by omega), hqdegree, c.splittingDegree_eq p hc hp]

end
end GaloisSplittingCertificate
end Laguerre
