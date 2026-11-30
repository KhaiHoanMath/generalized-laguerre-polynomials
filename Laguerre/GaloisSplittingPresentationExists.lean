import Laguerre.GaloisSplittingPresentation
import Laguerre.GenericPairNonvanishing

/-!
# Existence of finite splitting-field presentations

Every separable monic integer polynomial has an integral primitive-element
modulus, a complete list of rational polynomial representatives for its
roots, and an explicit generation identity. Together with the executable
verifier, this proves termination of a search for splitting-field data.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
set_option backward.isDefEq.respectTransparency.types false

/-- Integral primitive-element data exist for every separable monic
integer polynomial, including the constant polynomial `1`. -/
theorem exists_integral_root_presentation (p : ℤ[X]) (hp : p.Monic)
    (hsep : (p.map (Int.castRingHom ℚ)).Separable) :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      ∃ (r : Fin p.natDegree → ℚ[X]) (t : ℕ),
        (p.map (Int.castRingHom ℚ)).map (AdjoinRoot.of (f.map (Int.castRingHom ℚ))) =
          ∏ i : Fin p.natDegree,
            (X - C (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (r i))) ∧
        f.map (Int.castRingHom ℚ) ∣
          (∑ i : Fin p.natDegree, C ((t : ℚ) ^ i.val) * r i) - X := by
  classical
  let q := p.map (Int.castRingHom ℚ)
  let L := q.SplittingField
  let : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _ q
    (IsSplittingField.splittingField q) hsep
  have hcard : Fintype.card (q.rootSet L) = p.natDegree := by
    exact (card_rootSet_eq_natDegree (K := L) (p := q) hsep
      (SplittingField.splits q)).trans (hp.natDegree_map (Int.castRingHom ℚ))
  let e : Fin p.natDegree ≃ q.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  let z : Fin p.natDegree → L := fun i => (e i).val
  have hzrange : Set.range z = q.rootSet L := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [z]⟩
  have hzgen : Algebra.adjoin ℚ (Set.range z) = ⊤ := by
    rw [hzrange]
    exact SplittingField.adjoin_rootSet q
  have hzintegral (i : Fin p.natDegree) : IsIntegral ℤ (z i) := by
    refine ⟨p, hp, ?_⟩
    change aeval (z i) p = 0
    rw [← aeval_map_algebraMap ℚ]
    exact (mem_rootSet.mp (e i).property).2
  obtain ⟨t, ht⟩ := exists_weighted_primitive_element z hzgen
  let α := weightedRootSum z t
  have hα : IsIntegral ℤ α := isIntegral_weightedRootSum z t hzintegral
  have hαQ : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hαgen : Algebra.adjoin ℚ {α} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hαQ.isAlgebraic ht
  let f := minpoly ℤ α
  let g := f.map (Int.castRingHom ℚ)
  have hg : g = minpoly ℚ α := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα).symm
  have hfm : f.Monic := minpoly.monic hα
  have hgi : Irreducible g := hg ▸ minpoly.irreducible hαQ
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hr : ∀ i : Fin p.natDegree, ∃ r : ℚ[X], aeval α r = z i := by
    intro i
    exact Algebra.adjoin_mem_exists_aeval ℚ α (by rw [hαgen]; exact Algebra.mem_top)
  choose r hr using hr
  refine ⟨f, hfm, hgi, r, t, ?_, ?_⟩
  · let j : AdjoinRoot g →ₐ[ℚ] L :=
      AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ L) α (by rw [hg]; exact minpoly.aeval ℚ α)
    have hj (i : Fin p.natDegree) : j (AdjoinRoot.mk g (r i)) = z i := by
      change aeval α (r i) = z i
      exact hr i
    have hjbase : j.toRingHom.comp (AdjoinRoot.of g) = algebraMap ℚ L := by
      ext x
      exact j.commutes x
    apply Polynomial.map_injective j.toRingHom j.injective
    rw [Polynomial.map_map, hjbase]
    have hprod : q.map (algebraMap ℚ L) = ∏ i : Fin p.natDegree, (X - C (e i).val) :=
      monic_rootSet_factorization (E := L) (hp.map (Int.castRingHom ℚ)) hsep
        (SplittingField.splits q) e
    change q.map (algebraMap ℚ L) = _
    rw [hprod]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    apply Finset.prod_congr rfl
    intro i _
    change X - C (z i) = X - C (j (AdjoinRoot.mk g (r i)))
    rw [hj]
  · change g ∣ _
    rw [hg]
    apply minpoly.dvd ℚ α
    simp only [map_sub, map_sum, map_mul, aeval_X, map_pow, map_natCast, hr]
    exact sub_self α

end Laguerre
