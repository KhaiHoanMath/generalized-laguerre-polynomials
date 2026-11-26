import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The sign of the polynomial Galois action

For a monic separable polynomial, the Vandermonde determinant of its roots
squares to the polynomial discriminant. Galois automorphisms act on this
determinant by their permutation signs. The fixed-field theorem therefore
detects square discriminants in the base field. The conclusion is independent
of the ambient extension used to realize the roots.
-/

namespace Laguerre.GaloisSign

open Polynomial Matrix Finset

private theorem upperTriangle_card (n : ℕ) :
    ∑ i : Fin n, (Ioi i).card = n*(n-1)/2 := by
  calc
    _ = ∑ i : Fin n, (Fin.rev i).val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.card_Ioi, Fin.rev, Nat.sub_sub, Nat.add_comm]
    _ = ∑ i : Fin n, i.val := Equiv.sum_comp (Fin.revPerm) _
    _ = _ := by rw [← Finset.sum_range (f := fun i ↦ i), Finset.sum_range_id]

private theorem squared_vandermonde {E : Type*} [Field E] {n : ℕ} (v : Fin n → E) :
    (-1 : E)^(n*(n-1)/2) * (vandermonde v).det^2 =
      ∏ i, ∏ j ∈ (univ.erase i), (v i - v j) := by
  classical
  calc
    _ = ∏ i, ∏ j ∈ Ioi i, (-1 : E) * (v j - v i)^2 := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, prod_pow_eq_pow_sum,
        upperTriangle_card, Finset.prod_pow, det_vandermonde]
    _ = ∏ i, ∏ j ∈ Ioi i, (v i - v j) * (v j - v i) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simpa only [Finset.compl_singleton] using
        (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j ↦ v j-v i))

/-- For a monic polynomial written as its product of linear factors, the
discriminant is the square of the Vandermonde determinant of its roots. -/
theorem map_discr_eq_vandermonde {F E : Type*} [Field F] [Field E] (j : F →+* E)
    (f : F[X]) (hm : f.Monic) {n : ℕ} (hn : f.natDegree = n) (hnp : 0 < n)
    (v : Fin n → E) (hv : f.map j = ∏ i, (X-C (v i))) :
    j f.discr = (vandermonde v).det ^ 2 := by
  classical
  let q := f.map j
  have hqn : q.natDegree = n := (natDegree_map_eq_of_injective j.injective f).trans hn
  have hd : q.derivative.natDegree ≤ n-1 := hqn ▸ natDegree_derivative_le q
  have heval (i : Fin n) : q.derivative.eval (v i) =
      ∏ k ∈ univ.erase i, (v i - v k) := by
    have hprod := Finset.mul_prod_erase univ (fun k : Fin n ↦ X-C (v k)) (mem_univ i)
    rw [show q = _ from hv, ← hprod]
    simp [derivative_mul, eval_prod]
  have hr := resultant_prod_left univ (fun i ↦ X - C (v i)) q.derivative (n-1)
    (by simp) hd
  rw [← hv] at hr
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hd] at hr
  have hr' : j (f.resultant f.derivative f.natDegree (f.natDegree-1)) =
      ∏ i, ∏ k ∈ univ.erase i, (v i - v k) := by
    rw [← resultant_map_map, ← derivative_map f j, hn]
    simpa only [heval, natDegree_map_eq_of_injective j.injective, hn] using hr
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (hn ▸ hnp)), hm.leadingCoeff,
    mul_one, map_mul, map_pow, map_neg, map_one, hn, ← squared_vandermonde v] at hr'
  exact mul_left_cancel₀ (pow_ne_zero _ (by simp)) hr'

private theorem rootSet_factorization {F E : Type*} [Field F] [Field E] [Algebra F E]
    {f : F[X]} (hm : f.Monic) (hs : f.Separable) (ht : (f.map (algebraMap F E)).Splits)
    {n : ℕ} (e : Fin n ≃ f.rootSet E) :
    f.map (algebraMap F E) = ∏ i, (X - C (e i).val) := by
  classical
  rw [← Fintype.prod_equiv e.symm (fun a : f.rootSet E ↦ X - C a.val)
    (fun i ↦ X - C (e i).val) (by simp)]
  rw [← Finset.prod_subtype (p := fun x ↦ x ∈ f.rootSet E) ((f.aroots E).toFinset)
    (by simp [rootSet_def]) (fun a : E ↦ X - C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  exact ht.eq_prod_roots_of_monic (hm.map _)

private theorem map_vandermonde {E F : Type*} [Field E] [Field F] [Algebra F E] {n : ℕ}
    (v : Fin n → E) (γ : E ≃ₐ[F] E) (τ : Equiv.Perm (Fin n)) (hγ : ∀ i, γ (v i) = v (τ i)) :
    γ (vandermonde v).det = (Equiv.Perm.sign τ : ℤ) * (vandermonde v).det := by
  rw [← Matrix.det_permute]
  have he : (γ.toRingEquiv.toRingHom.mapMatrix (vandermonde v)) =
      (vandermonde v).submatrix τ id := by
    ext i k
    simp [vandermonde_apply, hγ]
  exact (RingHom.map_det _ _).trans (congrArg Matrix.det he)

/-- A nonzero discriminant is equivalent to separability for a positive-degree
monic polynomial over a characteristic-zero field. -/
theorem discr_ne_zero_iff_separable {F : Type*} [Field F] [CharZero F]
    (f : F[X]) (hm : f.Monic) (hn : 0 < f.natDegree) : f.discr ≠ 0 ↔ f.Separable := by
  have hr := resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)
  rw [← natDegree_derivative, hm.leadingCoeff, mul_one] at hr
  rw [← not_iff_not]
  simp only [not_not]
  constructor
  · intro hd
    rw [hd, mul_zero] at hr
    exact (resultant_eq_zero_iff.mp hr).2
  · intro hs
    have hzero : f.resultant f.derivative = 0 :=
      resultant_eq_zero_iff.mpr ⟨Or.inl hm.ne_zero, hs⟩
    rw [hzero, eq_comm, mul_eq_zero] at hr
    exact hr.resolve_left (pow_ne_zero _ (by simp))

/-- For a separable monic polynomial over a field of characteristic zero,
the discriminant is a square precisely when its Galois permutations are even. -/
theorem square_discr_iff_gal_le_alternating {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hm : f.Monic) (hs : f.Separable) (hn : 0 < f.natDegree) :
    IsSquare f.discr ↔ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  classical
  let j := algebraMap F E
  have ht : (f.map j).Splits := Fact.out
  let e := (Fintype.equivFin (f.rootSet E)).symm
  let v := fun i ↦ (e i).val
  let δ := (vandermonde v).det
  have he := card_rootSet_eq_natDegree hs ht
  have hδ : j f.discr = δ^2 := map_discr_eq_vandermonde j f hm he.symm (by omega) v
    (rootSet_factorization hm hs ht e)
  have hδ₀ : δ ≠ 0 := det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  have hsign (γ : E ≃ₐ[F] E) : γ δ =
      (Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E γ)) : ℤ) * δ := by
    let τ := Gal.galActionHom f E (Gal.restrict f E γ)
    have he' := map_vandermonde v γ (e.symm.permCongr τ) (fun i ↦ by
      simpa [v, Equiv.permCongr_apply] using (Gal.galActionHom_restrict f E γ (e i)).symm)
    simpa [τ, Equiv.Perm.sign_permCongr] using he'
  have hchar : CharZero E := charZero_of_injective_algebraMap (RingHom.injective j)
  constructor
  · rintro ⟨w, hw⟩ τ ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := Gal.restrict_surjective f E g
    rw [Equiv.Perm.mem_alternatingGroup]
    rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E γ))) with h | h
    · exact h
    · have hval : γ δ = -δ := by simp [hsign, h]
      have heq : δ^2 = (j w)^2 := by rw [← hδ, hw, map_mul, sq]
      have hfix : γ δ = δ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hw | hw <;> simp [hw, j]
      have hz : (2 : E)*δ = 0 := by linear_combination hval - hfix
      exact False.elim ((mul_ne_zero (by norm_num) hδ₀) hz)
  · intro hall
    have hfix : ∀ γ : E ≃ₐ[F] E, γ δ = δ := by
      intro γ
      rw [hsign, Equiv.Perm.mem_alternatingGroup.mp (hall ⟨_, rfl⟩)]
      simp
    obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) δ).mpr hfix
    refine ⟨w, j.injective ?_⟩
    rw [hδ, map_mul, ← hw, sq]

open Equiv.Perm

/-- Changing the ambient field containing the roots conjugates the
permutation representation and preserves its sign. -/
private theorem sign_galActionHom {F : Type*} [Field F] (f : F[X])
    (E : Type*) [Field E] [Algebra F E] [Fact ((f.map (algebraMap F E)).Splits)]
    [DecidableEq (f.rootSet E)] [DecidableEq (f.rootSet f.SplittingField)] (γ : f.Gal) :
    sign (Gal.galActionHom f E γ) =
      sign (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) γ) := by
  let e := Gal.rootsEquivRoots f E
  exact (sign_permCongr e (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) γ))

/-- The parity criterion works over any ambient extension containing all
roots, such as the complex numbers for a rational polynomial. -/
theorem square_discr_iff_gal_le_alternating_of_splits
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hm : f.Monic) (hs : f.Separable) (hn : 0 < f.natDegree) :
    IsSquare f.discr ↔ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  classical
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hs
  rw [square_discr_iff_gal_le_alternating (E := f.SplittingField) f hm hs hn]
  constructor
  · rintro h _ ⟨g, rfl⟩
    rw [mem_alternatingGroup, sign_galActionHom, ← sign_galActionHom f f.SplittingField]
    exact mem_alternatingGroup.mp (h ⟨g, rfl⟩)
  · rintro h _ ⟨g, rfl⟩
    rw [mem_alternatingGroup, sign_galActionHom, ← sign_galActionHom f E]
    exact mem_alternatingGroup.mp (h ⟨g, rfl⟩)


/-- Once alternating containment is known, the discriminant distinguishes the
two possible permutation groups. -/
theorem galois_image_of_alternating_containment
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hm : f.Monic) (hs : f.Separable) (hn : 0 < f.natDegree)
    (ha : alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range) :
    (IsSquare f.discr → (Gal.galActionHom f E).range = alternatingGroup (f.rootSet E)) ∧
    (¬ IsSquare f.discr → (Gal.galActionHom f E).range = ⊤) := by
  let G := (Gal.galActionHom f E).range
  have hsquare := square_discr_iff_gal_le_alternating_of_splits (E := E) f hm hs hn
  refine ⟨fun h ↦ le_antisymm (hsquare.mp h) ha, ?_⟩
  intro hf
  have hmiss : ¬ G ≤ alternatingGroup (f.rootSet E) := fun h ↦ hf (hsquare.mpr h)
  nontriviality f.rootSet E
  have hd := Subgroup.index_dvd_of_le ha
  rw [alternatingGroup.index_eq_two] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact Subgroup.index_eq_one.mp h
  · exact False.elim (hmiss (eq_alternatingGroup_of_index_eq_two h).le)

end Laguerre.GaloisSign
