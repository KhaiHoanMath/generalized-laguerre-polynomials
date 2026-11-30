import Laguerre.CompositumParity
import Laguerre.GaloisSign
import Mathlib.FieldTheory.Perfect

/-!
# The actual Galois image of a polynomial compositum

The representation below is the simultaneous action on the actual roots,
numbered by arbitrary equivalences. The parity criterion consequently applies
to polynomial discriminants, not to supplied quadratic characters.
-/

noncomputable section
namespace Laguerre.Independence

open Polynomial Finset
open scoped Classical

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Alternating containment in the natural splitting-field action is
equivalent to containment after realizing the roots in a larger field. -/
theorem native_alternating_iff (p : K[X])
    [Fact ((p.map (algebraMap K E)).Splits)] :
    (alternatingGroup (p.rootSet p.SplittingField) ≤
      (MulAction.toPermHom p.Gal (p.rootSet p.SplittingField)).range) ↔
    alternatingGroup (p.rootSet E) ≤ (Gal.galActionHom p E).range := by
  let e := Gal.rootsEquivRoots p E
  constructor
  · intro h a ha
    have hb : e.symm.permCongr a ∈ alternatingGroup (p.rootSet p.SplittingField) := by
      simpa only [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr] using ha
    obtain ⟨g, hg⟩ := h hb
    refine ⟨g, ?_⟩
    change e.permCongr ((MulAction.toPermHom p.Gal _) g) = a
    rw [hg]
    ext x
    simp [Equiv.permCongr_apply]
  · intro h a ha
    have hb : e.permCongr a ∈ alternatingGroup (p.rootSet E) := by
      simpa only [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr] using ha
    obtain ⟨g, hg⟩ := h hb
    refine ⟨g, ?_⟩
    apply e.permCongrHom.injective
    exact hg

/-- Simultaneous permutation action of a common extension on enumerated
polynomial roots. -/
def polynomialRootAction (f : ι → K[X])
    [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (n : ι → ℕ) (e : ∀ i, Fin (n i) ≃ (f i).rootSet E) :
    (E ≃ₐ[K] E) →* (∀ i, Equiv.Perm (Fin (n i))) where
  toFun σ i := (e i).symm.permCongr
    (Gal.galActionHom (f i) E (Gal.restrict (f i) E σ))
  map_one' := by
    funext i
    ext j
    simp [Equiv.permCongr_apply]
  map_mul' σ τ := by
    funext i
    ext j
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]

theorem polynomialRootAction_apply (f : ι → K[X])
    [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (n : ι → ℕ) (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (σ : E ≃ₐ[K] E) (i : ι) (j : Fin (n i)) :
    σ (e i j).val = (e i (polynomialRootAction f n e σ i j)).val := by
  simpa [polynomialRootAction, Equiv.permCongr_apply] using
    (Gal.galActionHom_restrict (f i) E σ (e i j)).symm

theorem polynomialRootAction_projection [Normal K E] (f : ι → K[X])
    [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (n : ι → ℕ) (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (hA : ∀ i, alternatingGroup ((f i).rootSet E) ≤ (Gal.galActionHom (f i) E).range)
    (i : ι) : alternatingGroup (Fin (n i)) ≤
      (polynomialRootAction f n e).range.map (Pi.evalMonoidHom _ i) := by
  intro a ha
  have he : (e i).permCongr a ∈ alternatingGroup ((f i).rootSet E) := by
    simpa only [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr] using ha
  obtain ⟨g, hg⟩ := hA i he
  obtain ⟨σ, hσ⟩ := Gal.restrict_surjective (f i) E g
  refine ⟨polynomialRootAction f n e σ, ⟨σ, rfl⟩, ?_⟩
  ext j
  simp [polynomialRootAction, hσ, hg, Equiv.permCongr_apply]

private theorem rootList_factorization (f : K[X])
    [Fact ((f.map (algebraMap K E)).Splits)]
    (hm : f.Monic) (hs : f.Separable) {n : ℕ} (e : Fin n ≃ f.rootSet E) :
    f.map (algebraMap K E) = ∏ i, (X - C (e i).val) := by
  rw [← Fintype.prod_equiv e.symm (fun a : f.rootSet E => X - C a.val)
    (fun i => X - C (e i).val) (by simp)]
  rw [← Finset.prod_subtype (p := fun x => x ∈ f.rootSet E) ((f.aroots E).toFinset)
    (by simp [rootSet_def]) (fun a : E => X - C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  exact (Fact.out : (f.map (algebraMap K E)).Splits).eq_prod_roots_of_monic (hm.map _)

variable [Fintype ι]

/-- In any common finite Galois splitting extension, the simultaneous
root-permutation image is exactly the subgroup satisfying all square
relations between the actual polynomial discriminants. -/
theorem polynomial_compositum_image [CharZero K] [FiniteDimensional K E] [IsGalois K E]
    (f : ι → K[X]) [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (hA : ∀ i, alternatingGroup ((f i).rootSet E) ≤ (Gal.galActionHom (f i) E).range)
    (x : ∀ i, Equiv.Perm (Fin (n i))) :
    x ∈ (polynomialRootAction f n e).range ↔
      ∀ s : Finset ι, IsSquare (∏ i ∈ s, (f i).discr) →
        ∏ i ∈ s, Equiv.Perm.sign (x i) = 1 := by
  apply galois_image_by_discriminant_relations n h5 hdeg
    (fun i j => (e i j).val)
    (fun i => Subtype.val_injective.comp (e i).injective)
    (polynomialRootAction f n e)
    (polynomialRootAction_apply f n e)
    (polynomialRootAction_projection f n e hA) (fun i => (f i).discr)
  intro i
  exact (Laguerre.GaloisSign.map_discr_eq_vandermonde (algebraMap K E)
    (f i) (hm i) (hn i) (by have := h5 i; omega)
    (fun j => (e i j).val) (rootList_factorization (f i) (hm i) (hs i) (e i))).symm

omit [Fintype ι] in
/-- The simultaneous root action is faithful when those roots generate the
extension. This is precisely the additional condition for the common
extension to be the compositum itself. -/
theorem polynomialRootAction_injective (f : ι → K[X])
    [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (n : ι → ℕ) (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (hgen : Algebra.adjoin K (⋃ i, (f i).rootSet E) = ⊤) :
    Function.Injective (polynomialRootAction f n e) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro z
  apply (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom z).mp
  have htop : σ.toAlgHom.equalizer τ.toAlgHom = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := (e i).surjective ⟨z, hi⟩
    have he := congrArg (fun p => (e i (p i j)).val) h
    rw [← polynomialRootAction_apply, ← polynomialRootAction_apply] at he
    exact (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom z).mpr
      (by simpa only [AlgEquiv.coe_toAlgHom, hj] using he)
  rw [htop]
  exact Algebra.mem_top

/-- Degree of the actual compositum. The exponent of two is computed
intrinsically from the binary square-product relations among the polynomial
discriminants. -/
theorem polynomial_compositum_degree [CharZero K] [FiniteDimensional K E] [IsGalois K E]
    (f : ι → K[X]) [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (hA : ∀ i, alternatingGroup ((f i).rootSet E) ≤ (Gal.galActionHom (f i) E).range)
    (hgen : Algebra.adjoin K (⋃ i, (f i).rootSet E) = ⊤) :
    Module.finrank K E = 2 ^ squareclassRank (fun i => (f i).discr) *
      ∏ i, (n i).factorial / 2 := by
  apply galois_degree_by_discriminant_relations n h5 hdeg
    (fun i j => (e i j).val)
    (fun i => Subtype.val_injective.comp (e i).injective)
    (polynomialRootAction f n e)
    (polynomialRootAction_injective f n e hgen)
    (polynomialRootAction_apply f n e)
    (polynomialRootAction_projection f n e hA) (fun i => (f i).discr)
  intro i
  exact (Laguerre.GaloisSign.map_discr_eq_vandermonde (algebraMap K E)
    (f i) (hm i) (hn i) (by have := h5 i; omega)
    (fun j => (e i j).val) (rootList_factorization (f i) (hm i) (hs i) (e i))).symm

/-- The subgroup specified by every square relation among a family of
discriminants. Singleton relations enforce evenness in alternating factors. -/
def discriminantParitySubgroup (n : ι → ℕ) (d : ι → K) :
    Subgroup (∀ i, Equiv.Perm (Fin (n i))) where
  carrier := {x | ∀ s : Finset ι, IsSquare (∏ i ∈ s, d i) →
    ∏ i ∈ s, Equiv.Perm.sign (x i) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy s hs
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib, hx s hs, hy s hs,
      mul_one]
  inv_mem' := by
    intro x hx s hs
    simp only [Pi.inv_apply, map_inv, Finset.prod_inv_distrib, hx s hs, inv_one]

/-- The full compositum Galois group, identified by restriction with the
subgroup cut out by its discriminant square relations. The generation
hypothesis specifies that `E` is the compositum of the splitting fields,
rather than a larger common Galois extension. -/
def polynomialCompositumEquiv [CharZero K] [FiniteDimensional K E] [IsGalois K E]
    (f : ι → K[X]) [∀ i, Fact (((f i).map (algebraMap K E)).Splits)]
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (e : ∀ i, Fin (n i) ≃ (f i).rootSet E)
    (hA : ∀ i, alternatingGroup ((f i).rootSet E) ≤ (Gal.galActionHom (f i) E).range)
    (hgen : Algebra.adjoin K (⋃ i, (f i).rootSet E) = ⊤) :
    (E ≃ₐ[K] E) ≃* discriminantParitySubgroup n (fun i => (f i).discr) := by
  let ρ := polynomialRootAction f n e
  have himage := polynomial_compositum_image f hm hs n hn h5 hdeg e hA
  let ρ' : (E ≃ₐ[K] E) →* discriminantParitySubgroup n (fun i => (f i).discr) :=
    ρ.codRestrict _ fun σ => (himage (ρ σ)).mp ⟨σ, rfl⟩
  apply MulEquiv.ofBijective ρ'
  constructor
  · intro σ τ h
    exact polynomialRootAction_injective f n e hgen (congrArg Subtype.val h)
  · intro x
    obtain ⟨σ, hσ⟩ := (himage x.val).mpr x.property
    exact ⟨σ, Subtype.ext hσ⟩

/-- The roots of a nonzero finite product are exactly the union of the
root sets of its factors, in any extension field. -/
theorem rootSet_prod (f : ι → K[X]) (hf : ∀ i, f i ≠ 0) :
    (∏ i, f i).rootSet E = ⋃ i, (f i).rootSet E := by
  have hp : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  ext z
  rw [Polynomial.mem_rootSet_of_ne hp, map_prod]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Set.mem_iUnion,
    Polynomial.mem_rootSet_of_ne (hf _)]

/-- Full compositum theorem over a characteristic-zero field. A splitting
field of the product is the compositum; all common-extension, generation,
and enumeration data are constructed internally. -/
def splittingFieldCompositumEquiv [CharZero K]
    (f : ι → K[X]) [IsSplittingField K E (∏ i, f i)]
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (hA : ∀ i, alternatingGroup ((f i).rootSet (f i).SplittingField) ≤
      (MulAction.toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)).range) :
    (E ≃ₐ[K] E) ≃* discriminantParitySubgroup n (fun i => (f i).discr) := by
  let q : K[X] := ∏ i, f i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne_zero
  letI : FiniteDimensional K E := IsSplittingField.finiteDimensional E q
  letI : Normal K E := Normal.of_isSplittingField q
  letI : IsGalois K E := ⟨⟩
  letI (i : ι) : Fact (((f i).map (algebraMap K E)).Splits) :=
    ⟨(IsSplittingField.splits E q).of_dvd (Polynomial.map_ne_zero hq)
      ((Polynomial.map_dvd_map' _).mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))⟩
  let e (i : ι) : Fin (n i) ≃ (f i).rootSet E :=
    (Fintype.equivFinOfCardEq
      ((card_rootSet_eq_natDegree (hs i) (Fact.out : ((f i).map (algebraMap K E)).Splits)).trans
        (hn i))).symm
  apply polynomialCompositumEquiv f hm hs n hn h5 hdeg e
  · intro i
    exact (native_alternating_iff (f i)).mp (hA i)
  · rw [← rootSet_prod f (fun i => (hm i).ne_zero)]
    exact IsSplittingField.adjoin_rootSet E q

/-- The degree formula in a splitting field of the product, with no
root enumeration or generation premise left to supply. -/
theorem splittingField_compositum_degree [CharZero K]
    (f : ι → K[X]) [IsSplittingField K E (∏ i, f i)]
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (hA : ∀ i, alternatingGroup ((f i).rootSet (f i).SplittingField) ≤
      (MulAction.toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)).range) :
    Module.finrank K E = 2 ^ squareclassRank (fun i => (f i).discr) *
      ∏ i, (n i).factorial / 2 := by
  let q : K[X] := ∏ i, f i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne_zero
  let : FiniteDimensional K E := IsSplittingField.finiteDimensional E q
  let : Normal K E := Normal.of_isSplittingField q
  let : IsGalois K E := ⟨⟩
  let (i : ι) : Fact (((f i).map (algebraMap K E)).Splits) :=
    ⟨(IsSplittingField.splits E q).of_dvd (Polynomial.map_ne_zero hq)
      ((Polynomial.map_dvd_map' _).mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))⟩
  let e (i : ι) : Fin (n i) ≃ (f i).rootSet E :=
    (Fintype.equivFinOfCardEq
      ((card_rootSet_eq_natDegree (hs i) (Fact.out : ((f i).map (algebraMap K E)).Splits)).trans
        (hn i))).symm
  apply polynomial_compositum_degree f hm hs n hn h5 hdeg e
  · intro i
    exact (native_alternating_iff (f i)).mp (hA i)
  · rw [← rootSet_prod f (fun i => (hm i).ne_zero)]
    exact IsSplittingField.adjoin_rootSet E q

end Laguerre.Independence
