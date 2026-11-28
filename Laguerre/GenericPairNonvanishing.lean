import Laguerre.GenericGalois
import Laguerre.SymmetricPairProduct
import Mathlib.Tactic.LinearCombination

/-!
# Nonvanishing of the generic ordered-pair numerator

In a doubly transitive action on at least three roots, an equivariant
function cannot have two distinct opposite values unless it vanishes
identically. Applying this to `W(x)/P'(x)` proves nonvanishing of the
universal ordered-pair numerator for every nonzero polynomial `W` of
degree below the generic Laguerre degree.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Finset
open scoped Classical

/-- A doubly transitive orbit of at least three field elements cannot
contain an opposite pair, unless every element is zero. -/
theorem equivariant_add_ne_zero_of_two_pretransitive
    {G ι K : Type*} [Group G] [Fintype ι] [MulAction G ι]
    [Field K] [CharZero K] [MulSemiringAction G K]
    (ht : IsMultiplyPretransitive G ι 2) (hcard : 2 < Fintype.card ι)
    (f : ι → K) (hf : ∀ (g : G) (i : ι), f (g • i) = g • f i)
    (hne : ∃ i, f i ≠ 0) {a b : ι} (hab : a ≠ b) : f a + f b ≠ 0 := by
  intro hzero
  have hpairs (i j : ι) (hij : i ≠ j) : f i + f j = 0 := by
    obtain ⟨g,hga,hgb⟩ := is_two_pretransitive_iff.mp ht hab hij
    rw [← hga, ← hgb, hf, hf, ← smul_add, hzero, smul_zero]
  obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp hcard
  have hi : f i = 0 := by
    have h₁ := hpairs i j hij
    have h₂ := hpairs i k hik
    have h₃ := hpairs j k hjk
    linear_combination (h₁+h₂-h₃)/2
  obtain ⟨z,hz⟩ := hne
  by_cases hzi : z = i
  · exact hz (hzi ▸ hi)
  · have h := hpairs z i hzi
    rw [hi, add_zero] at h
    exact hz h

/-- Clearing the denominators preserves the preceding obstruction. -/
theorem symmetricPairProduct_ne_zero_of_two_pretransitive
    {G ι K : Type*} [Group G] [Fintype ι] [MulAction G ι]
    [Field K] [CharZero K] [MulSemiringAction G K]
    (ht : IsMultiplyPretransitive G ι 2) (hcard : 2 < Fintype.card ι)
    (u d : ι → K) (hu : ∀ (g : G) (i : ι), u (g • i) = g • u i)
    (hd : ∀ (g : G) (i : ι), d (g • i) = g • d i)
    (hd0 : ∀ i, d i ≠ 0) (hu0 : ∃ i, u i ≠ 0) :
    symmetricPairProduct u d ≠ 0 := by
  have hf (g : G) (i : ι) :
      u (g • i)/d (g • i) = g • (u i/d i) := by
    rw [hu, hd, smul_div₀']
  have hne : ∃ i, u i/d i ≠ 0 := by
    obtain ⟨i,hi⟩ := hu0
    exact ⟨i,div_ne_zero hi (hd0 i)⟩
  unfold symmetricPairProduct
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij]
    have h := equivariant_add_ne_zero_of_two_pretransitive ht hcard
      (fun i => u i/d i) hf hne hij
    intro he
    apply h
    rw [div_add_div _ _ (hd0 i) (hd0 j), mul_comm (d i) (u j), he, zero_div]

variable (F : Type*) [Field F] [CharZero F]
variable (L : Type*) [Field L] [Algebra (RatFunc F) L]
  [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L]

omit [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
/-- The actual generic roots cannot annihilate a nonzero polynomial of
smaller root degree. The coefficients may be arbitrary parameter
polynomials. -/
theorem exists_generic_root_eval₂_ne_zero {n : ℕ}
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)
    (hn : 0 < n) (W : F[X][X]) (hW : W ≠ 0) (hdeg : W.natDegree < n) :
    ∃ x : (genericLaguerrePolynomial F n).rootSet L,
      W.eval₂ (algebraMap F[X] L) (x:L) ≠ 0 := by
  have hsep : (genericLaguerrePolynomial F n).Separable :=
    (Effective.generic_irreducible (K := F) hn).separable
  have hcard : Fintype.card ((genericLaguerrePolynomial F n).rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact natDegree_H _ _
  by_contra h
  push Not at h
  have hinj : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) L]
    exact (algebraMap (RatFunc F) L).injective.comp
      (IsFractionRing.injective F[X] (RatFunc F))
  have hz : W.map (algebraMap F[X] L) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      _ (Subtype.val_injective : Function.Injective
        (fun x : (genericLaguerrePolynomial F n).rootSet L => (x:L)))
    · intro x
      simpa only [Polynomial.eval_map] using h x
    · rw [hcard, natDegree_map_eq_of_injective hinj]
      exact hdeg
  exact hW ((Polynomial.map_injective _ hinj) (by simpa using hz))

/-- Generic nonvanishing of the ordered-pair numerator, evaluated at
the actual roots in any finite Galois splitting field. -/
theorem generic_root_symmetricPairProduct_ne_zero {n : ℕ} (hn : 3 ≤ n)
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)
    (W : F[X][X]) (hW : W ≠ 0) (hdeg : W.natDegree < n) :
    symmetricPairProduct
      (fun x : (genericLaguerrePolynomial F n).rootSet L =>
        W.eval₂ (algebraMap F[X] L) (x:L))
      (fun x : (genericLaguerrePolynomial F n).rootSet L =>
        ((H n (algebraMap F[X] L X)).derivative).eval (x:L)) ≠ 0 := by
  let : CharZero L := Algebra.charZero_of_charZero (RatFunc F) L
  let P := genericLaguerrePolynomial F n
  have hsep : P.Separable := (Effective.generic_irreducible (K := F) (by omega)).separable
  have hcard : Fintype.card (P.rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact natDegree_H _ _
  apply symmetricPairProduct_ne_zero_of_two_pretransitive
    (generic_galois_two_pretransitive F L (by omega) hsplit)
    (by change 2 < Fintype.card (P.rootSet L); omega)
  · intro g x
    change W.eval₂ (algebraMap F[X] L) (g (x:L)) =
      g (W.eval₂ (algebraMap F[X] L) (x:L))
    exact (Polynomial.algHom_eval₂_algebraMap W
      (g.restrictScalars F[X]).toAlgHom (x:L)).symm
  · intro g x
    change (H n (algebraMap F[X] L X)).derivative.eval (g (x:L)) =
      g ((H n (algebraMap F[X] L X)).derivative.eval (x:L))
    change (H n (algebraMap F[X] L X)).derivative.eval (g (x:L)) =
      g.toRingHom ((H n (algebraMap F[X] L X)).derivative.eval (x:L))
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, map_H]
    have hs : g.toRingHom (algebraMap F[X] L X) = algebraMap F[X] L X :=
      (g.restrictScalars F[X]).commutes X
    rw [hs]
    rfl
  · intro x
    have hp : (H n (algebraMap F[X] L X)).Separable := by
      simpa only [P, genericLaguerrePolynomial, map_H,
        ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) L] using
        hsep.map (f := algebraMap (RatFunc F) L)
    simpa only [eval₂_id] using hp.eval₂_derivative_ne_zero
      (RingHom.id L) (generic_root_isRoot F L n x).eq_zero
  · exact exists_generic_root_eval₂_ne_zero F L hsplit (by omega) W hW hdeg

/-- An explicit indexing of a separable root set gives its monic
factorization. This is convenient for specializing symmetric expressions. -/
theorem monic_rootSet_factorization {K E : Type*} [Field K] [Field E] [Algebra K E]
    {P : K[X]} (hm : P.Monic) (hs : P.Separable)
    (ht : (P.map (algebraMap K E)).Splits) {n : ℕ}
    (e : Fin n ≃ P.rootSet E) :
    P.map (algebraMap K E) = ∏ i, (X-C (e i).val) := by
  rw [← Fintype.prod_equiv e.symm (fun a : P.rootSet E => X-C a.val)
    (fun i => X-C (e i).val) (by simp)]
  rw [← Finset.prod_subtype (p := fun x => x ∈ P.rootSet E) ((P.aroots E).toFinset)
    (by simp [rootSet_def]) (fun a : E => X-C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  exact ht.eq_prod_roots_of_monic (hm.map _)

/-- The ordered-pair expression is a nonzero parameter polynomial for
every nonzero root polynomial of degree below `n`. -/
theorem integralPairProduct_generic_ne_zero {n : ℕ} (hn : 3 ≤ n)
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)
    (W : F[X][X]) (hW : W ≠ 0) (hdeg : W.natDegree < n) :
    integralPairProduct n (H n (X:F[X])) W (H n (X:F[X])).derivative ≠ 0 := by
  let P := genericLaguerrePolynomial F n
  have hsep : P.Separable := (Effective.generic_irreducible (K := F) (by omega)).separable
  have hcard : Fintype.card (P.rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact natDegree_H _ _
  let e : Fin n ≃ P.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  have hP : (H n (X:F[X])).map (algebraMap F[X] L) =
      ∏ i, (X-C (e i).val) := by
    have h := monic_rootSet_factorization (monic_H _ _) hsep hsplit e
    convert h using 1
    · simp only [map_H,
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) L]
    · rfl
  have he := integralPairProduct_specialize (algebraMap F[X] L) n
    (H n (X:F[X])) W (H n (X:F[X])).derivative
    (fun i => (e i:L)) hP
  have hne := generic_root_symmetricPairProduct_ne_zero F L hn hsplit W hW hdeg
  intro hzero
  rw [hzero, map_zero] at he
  apply hne
  have hreindex := symmetricPairProduct_reindex e
    (fun x : P.rootSet L => W.eval₂ (algebraMap F[X] L) (x:L))
    (fun x : P.rootSet L => (H n (algebraMap F[X] L X)).derivative.eval (x:L))
  rw [← hreindex]
  simp only [← Polynomial.eval_map, ← derivative_map, map_H] at he
  simpa only [Function.comp_def, ← Polynomial.eval_map] using he.symm

omit [Algebra (RatFunc F) L] [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
/-- Nonvanishing with the splitting field constructed internally. -/
theorem integralPairProduct_generic_ne_zero_unconditional
    {n : ℕ} (hn : 3 ≤ n) (W : F[X][X]) (hW : W ≠ 0) (hdeg : W.natDegree < n) :
    integralPairProduct n (H n (X:F[X])) W (H n (X:F[X])).derivative ≠ 0 := by
  let P := genericLaguerrePolynomial F n
  let E := P.SplittingField
  have hsep : P.Separable := (Effective.generic_irreducible (K := F) (by omega)).separable
  let : IsGalois (RatFunc F) E := IsGalois.of_separable_splitting_field hsep
  exact integralPairProduct_generic_ne_zero F E hn (Polynomial.SplittingField.splits P)
    W hW hdeg

omit [Algebra (RatFunc F) L] [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
/-- The same nonvanishing for a numerator written in the centered
coordinate `Z=X+S`. Translation preserves the degree and nonzero condition. -/
theorem integralPairProduct_centered_ne_zero
    {n : ℕ} (hn : 3 ≤ n) (W : F[X][X]) (hW : W ≠ 0) (hdeg : W.natDegree < n) :
    integralPairProduct n (H n (X:F[X]))
      (W.comp (X+C (X:F[X]))) (H n (X:F[X])).derivative ≠ 0 := by
  apply integralPairProduct_generic_ne_zero_unconditional F hn _
    (Polynomial.comp_X_add_C_ne_zero_iff.mpr hW)
  simpa only [natDegree_comp, natDegree_X_add_C, mul_one] using hdeg

end Laguerre
