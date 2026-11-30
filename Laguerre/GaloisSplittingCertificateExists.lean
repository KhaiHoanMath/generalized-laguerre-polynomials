import Laguerre.GaloisSplittingCertificate
import Laguerre.GaloisSplittingPresentationExists

/-!
# Terminating search for a verified splitting-field certificate

Every separable monic integer polynomial admits finite data accepted by
the exact verifier. Constructive search on the encodable data type then
returns a certificate. Its existence proof may use classical algebra;
the search and the verifier perform only exact, computable arithmetic.
-/

namespace Laguerre
open Polynomial Finset ExactPolynomialCode

namespace GaloisSplittingCertificate
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

private theorem factorCoeff_dvd {n : ℕ} (p f : ℚ[X])
    (r : Fin n → ExactPolynomialCode ℚ)
    (hf : p.map (AdjoinRoot.of f) =
      ∏ i : Fin n, (X - C (AdjoinRoot.mk f (r i).polynomial))) (k : ℕ) :
    f ∣ (linearProductCoeff (List.ofFn r) k).polynomial - C (p.coeff k) := by
  apply (AdjoinRoot.mk_eq_mk (f := f)).mp
  calc
    AdjoinRoot.mk f (linearProductCoeff (List.ofFn r) k).polynomial =
        ((linearProductPolynomial (List.ofFn r)).map (AdjoinRoot.mk f)).coeff k := by
      rw [coeff_map, polynomial_linearProductCoeff]
    _ = (∏ i : Fin n, (X - C (AdjoinRoot.mk f (r i).polynomial))).coeff k := by
      rw [map_linearProductPolynomial]
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
    _ = (p.map (AdjoinRoot.of f)).coeff k := congrArg (fun q => q.coeff k) hf.symm
    _ = AdjoinRoot.mk f (C (p.coeff k)) := by rw [coeff_map, AdjoinRoot.mk_C]

/-- Existence is proved from primitive elements and monic minimal
polynomials; no Galois-group computation is assumed. -/
theorem exists_verified (p : ExactPolynomialCode ℤ) (hp : p.polynomial.Monic)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable) :
    ∃ c : GaloisSplittingCertificate p.natDegree, c.verify p = true := by
  classical
  obtain ⟨f, hfm, hfi, r, t, hfactor, hgen⟩ :=
    exists_integral_root_presentation p.polynomial hp hsep
  have hd : p.natDegree = p.polynomial.natDegree := p.natDegree_eq
  rw [hd]
  obtain ⟨fc, hfc⟩ := ExactPolynomialCode.exists_code f
  have hrc : ∀ i, ∃ c : ExactPolynomialCode ℚ, c.polynomial = r i :=
    fun i => ExactPolynomialCode.exists_code (r i)
  choose rc hrc using hrc
  have hfactor' : (p.polynomial.map (Int.castRingHom ℚ)).map
        (AdjoinRoot.of (f.map (Int.castRingHom ℚ))) =
      ∏ i, (X - C (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (rc i).polynomial)) := by
    simpa only [hrc] using hfactor
  have hquot : ∀ k : Fin (p.polynomial.natDegree + 1),
      ∃ c : ExactPolynomialCode ℚ,
        f.map (Int.castRingHom ℚ) * c.polynomial =
          (linearProductCoeff (List.ofFn rc) k.val).polynomial -
            C ((p.polynomial.map (Int.castRingHom ℚ)).coeff k.val) := by
    intro k
    obtain ⟨u, hu⟩ := factorCoeff_dvd _ _ rc hfactor' k.val
    obtain ⟨c, hc⟩ := ExactPolynomialCode.exists_code u
    exact ⟨c, hc ▸ hu.symm⟩
  choose qc hqc using hquot
  obtain ⟨u, hu⟩ := hgen
  obtain ⟨uc, huc⟩ := ExactPolynomialCode.exists_code u
  let c : GaloisSplittingCertificate p.polynomial.natDegree :=
    ⟨fc, rc, qc, t, uc⟩
  refine ⟨c, (verify_iff p c).mpr ?_⟩
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩
  · simpa only [c, hfc] using hfm
  · simpa only [c, rationalModulus, polynomial_map, hfc] using hfi
  · intro k
    simpa only [c, rationalModulus, polynomial_map, hfc] using hqc k
  · simpa only [c, rationalModulus, polynomial_map, hfc, huc, hrc] using hu.symm

end

/-- A terminating executable search for a complete splitting-field
certificate. The search is theoretical and is not run in the proofs. -/
def find (p : ExactPolynomialCode ℤ) (hp : p.polynomial.Monic)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable) :
    GaloisSplittingCertificate p.natDegree :=
  Encodable.choose (exists_verified p hp hsep)

theorem find_verified (p : ExactPolynomialCode ℤ) (hp : p.polynomial.Monic)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable) :
    (find p hp hsep).verify p = true :=
  Encodable.choose_spec (exists_verified p hp hsep)

/-- The exact splitting-field degree computed by exhaustive certified
search, without a factorization or Galois-group oracle. -/
def splittingDegree (p : ExactPolynomialCode ℤ) (hp : p.polynomial.Monic)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable) : ℕ :=
  (find p hp hsep).modulus.natDegree

theorem splittingDegree_spec (p : ExactPolynomialCode ℤ) (hp : p.polynomial.Monic)
    (hsep : (p.polynomial.map (Int.castRingHom ℚ)).Separable) :
    splittingDegree p hp hsep =
      Module.finrank ℚ (p.polynomial.map (Int.castRingHom ℚ)).SplittingField :=
  ((find p hp hsep).splittingDegree_eq p (find_verified p hp hsep) hp.ne_zero).symm

end GaloisSplittingCertificate
end Laguerre
