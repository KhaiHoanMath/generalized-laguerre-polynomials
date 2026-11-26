import Laguerre.Fibers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Integral subset-trace polynomials and base change

A single universal symmetric expression over ℤ[Z] encodes all subset sums
of a tuple of roots, with each position counted even when some roots coincide.
The fundamental theorem of symmetric polynomials writes it in the elementary
symmetric functions. Substitution of the signed coefficients works over any
commutative ring, in particular after reduction modulo a prime.
-/

namespace Laguerre

open Polynomial

private theorem powerset_map_fun {A B : Type*} (f : A → B) (s : Multiset A) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp [Multiset.powerset_cons, ih, Multiset.map_map]

private noncomputable def traceValue {A : Type*} [CommRing A] (z : A) (s : Multiset A) : A :=
  (s.powerset.map fun t => z - t.sum).prod

private theorem map_traceValue {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (z : A) (s : Multiset A) : f (traceValue z s) = traceValue (f z) (s.map f) := by
  simp only [traceValue, powerset_map_fun, Multiset.map_map, ← Multiset.prod_hom',
    Function.comp_def, map_sub, map_multiset_sum]

private theorem traceValue_X {A : Type*} [CommRing A] (s : Multiset A) :
    traceValue (X : A[X]) (s.map (C : A → A[X])) = subsetTracePoly s := by
  simp [traceValue, subsetTracePoly, powerset_map_fun, Multiset.map_map, map_multiset_sum]

private abbrev RootRing (n : ℕ) := MvPolynomial (Fin n) ℤ[X]

private noncomputable def raw (n : ℕ) : RootRing n :=
  traceValue (MvPolynomial.C X) (Finset.univ.val.map MvPolynomial.X)

private theorem raw_symmetric (n : ℕ) : (raw n).IsSymmetric := by
  intro e
  let φ : RootRing n →+* RootRing n := (MvPolynomial.rename e).toRingHom
  change φ (traceValue _ _) = traceValue _ _
  rw [map_traceValue]
  have hC : φ (MvPolynomial.C X) = MvPolynomial.C X := MvPolynomial.rename_C e _
  have hx : φ ∘ MvPolynomial.X = MvPolynomial.X ∘ e := by
    funext i
    exact MvPolynomial.rename_X e i
  rw [hC, Multiset.map_map, hx, ← Multiset.map_map, Multiset.map_univ_val_equiv]

private noncomputable def elementaryForm (n : ℕ) : RootRing n :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℤ[X] (Fintype.card_fin n)).symm ⟨raw n, raw_symmetric n⟩

private theorem elementary_identity (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ[X] (i+1))
      (elementaryForm n) = raw n := by
  rw [← MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℤ[X] (Fintype.card_fin n)).apply_symm_apply ⟨raw n, raw_symmetric n⟩)

private def signCoeff {A : Type*} [CommRing A] (n : ℕ) (P : A[X]) (i : Fin n) : A :=
  (-1) ^ (i.val+1) * P.coeff (n-(i.val+1))

/-- The universal integral subset-trace polynomial at a fixed degree. For a
monic input of degree `n` it counts all `2^n` subset sums of its roots. -/
noncomputable def integralSubsetTrace {A : Type*} [CommRing A] (n : ℕ) (P : A[X]) : A[X] :=
  MvPolynomial.eval₂Hom (mapRingHom (Int.castRingHom A)) (fun i => C (signCoeff n P i))
    (elementaryForm n)

/-- Specializing the coefficients commutes with forming the subset-trace polynomial. -/
theorem map_integralSubsetTrace {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (n : ℕ) (P : A[X]) :
    (integralSubsetTrace n P).map φ = integralSubsetTrace n (P.map φ) := by
  let baseA := mapRingHom (Int.castRingHom A)
  let baseB := mapRingHom (Int.castRingHom B)
  let evA := MvPolynomial.eval₂Hom baseA (fun i => C (signCoeff n P i))
  let evB := MvPolynomial.eval₂Hom baseB (fun i => C (signCoeff n (P.map φ) i))
  suffices he : (mapRingHom φ).comp evA = evB from DFunLike.congr_fun he _
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [evA, evB, baseA, baseB]
    rw [Subsingleton.elim (φ.comp (Int.castRingHom A)) (Int.castRingHom B)]
  · intro i
    simp [evA, evB, signCoeff, coeff_map]

private theorem from_roots {A : Type*} [CommRing A] (n : ℕ) (roots : Fin n → A) :
    let r := Finset.univ.val.map roots
    integralSubsetTrace n (r.map (fun a => X - C a)).prod = subsetTracePoly r := by
  let r := Finset.univ.val.map roots
  let P : A[X] := (r.map (fun a => X - C a)).prod
  let base := mapRingHom (Int.castRingHom A)
  let ev := MvPolynomial.eval₂Hom base (fun i => C (roots i))
  let elem : RootRing n →ₐ[ℤ[X]] RootRing n := MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ[X] (i+1))
  have hcard : r.card = n := by simp [r]
  have hsign (i : Fin n) : signCoeff n P i = r.esymm (i.val+1) := by
    have hi : i.val+1 ≤ n := i.isLt
    simp only [signCoeff, P, Multiset.prod_X_sub_C_coeff r (show n-(i.val+1) ≤ r.card by omega),
      hcard, Nat.sub_sub_self hi]
    rw [← mul_assoc, ← mul_pow]
    simp
  have hes (i : Fin n) : ev (MvPolynomial.esymm (Fin n) ℤ[X] (i+1)) = C (r.esymm (i.val+1)) := by
    simp only [ev, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval₂Hom_X', r,
      Finset.esymm_map_val]
  have hcomp : ev.comp elem.toRingHom = MvPolynomial.eval₂Hom base (fun i => C (signCoeff n P i)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [ev, elem, MvPolynomial.algebraMap_eq]
    · intro i
      simp [elem, hsign, hes]
  have hraw : ev (raw n) = subsetTracePoly r := by
    rw [raw, map_traceValue]
    have hC : ev (MvPolynomial.C X) = X := by simp [ev, base]
    have hX : ev ∘ MvPolynomial.X = (C : A → A[X]) ∘ roots := by
      funext i
      exact MvPolynomial.eval₂Hom_X' _ _ _
    rw [hC, Multiset.map_map, hX, ← Multiset.map_map, traceValue_X]
  change MvPolynomial.eval₂Hom base _ (elementaryForm n) = subsetTracePoly r
  rw [← hcomp, RingHom.comp_apply, hraw.symm]
  exact congrArg ev (elementary_identity n)

/-- Factorization of the universal polynomial at an indexed multiset of
roots. This identity is also valid in rings with zero divisors. -/
theorem integralSubsetTrace_multiset {A : Type*} [CommRing A] (r : Multiset A) :
    integralSubsetTrace r.card (r.map fun a => X - C a).prod = subsetTracePoly r := by
  obtain ⟨a, ha⟩ : ∃ a : Fin r.card → A, Finset.univ.val.map a = r := by
    induction r using Quotient.inductionOn with
    | h l =>
      refine ⟨l.get, ?_⟩
      change Finset.univ.val.map (l.get : Fin l.length → A) = (l : Multiset A)
      rw [Fin.univ_val_map, List.ofFn_get]
  simpa only [ha] using from_roots r.card a

/-- In any splitting field, the universal polynomial on the coefficients
is the actual product over all subset sums of the roots. -/
theorem integralSubsetTrace_eq_roots {K : Type*} [Field K] (P : K[X])
    (hm : P.Monic) (hs : P.Splits) :
    integralSubsetTrace P.natDegree P = subsetTracePoly P.roots := by
  obtain hd := splits_iff_card_roots.mp hs
  calc
    integralSubsetTrace P.natDegree P =
      integralSubsetTrace P.roots.card (P.roots.map fun a => X - C a).prod := by
        rw [hd, ← hs.eq_prod_roots_of_monic hm]
    _ = _ := integralSubsetTrace_multiset P.roots

/-- Monicity and exact degree of the product of all subset-trace factors. -/
theorem subsetTracePoly_monic_degree {A : Type*} [CommRing A] [Nontrivial A] (r : Multiset A) :
    (subsetTracePoly r).Monic ∧ (subsetTracePoly r).natDegree = 2^r.card := by
  refine ⟨monic_multiset_prod_of_monic r.powerset _ (fun t _ => monic_X_sub_C t.sum), ?_⟩
  have he : subsetTracePoly r = ((r.powerset.map Multiset.sum).map fun a => X - C a).prod := by
    simp only [subsetTracePoly, Multiset.map_map, Function.comp_def]
  rw [he, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Multiset.card_powerset]

/-- Over any integral domain the universal trace polynomial of a monic
input of degree `n` is monic of degree `2^n`. -/
theorem integralSubsetTrace_monic_degree {A : Type*} [CommRing A] [IsDomain A] (P : A[X])
    (hm : P.Monic) :
    (integralSubsetTrace P.natDegree P).Monic ∧
      (integralSubsetTrace P.natDegree P).natDegree = 2^P.natDegree := by
  let K := AlgebraicClosure (FractionRing A)
  let φ : A →+* K := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
  have hinj : Function.Injective φ := (algebraMap (FractionRing A) K).injective.comp
    (IsFractionRing.injective A (FractionRing A))
  have hs := IsAlgClosed.splits (P.map φ)
  have he : (integralSubsetTrace P.natDegree P).map φ = subsetTracePoly (P.map φ).roots := by
    rw [map_integralSubsetTrace, ← natDegree_map_eq_of_injective hinj (p := P)]
    exact integralSubsetTrace_eq_roots _ (hm.map φ) hs
  obtain ⟨hmonic, hdegree⟩ := subsetTracePoly_monic_degree (P.map φ).roots
  rw [← he] at hmonic hdegree
  rw [natDegree_map_eq_of_injective hinj, splits_iff_card_roots.mp hs,
    natDegree_map_eq_of_injective hinj] at hdegree
  exact ⟨hinj.monic_map_iff.mpr hmonic, hdegree⟩

end Laguerre
