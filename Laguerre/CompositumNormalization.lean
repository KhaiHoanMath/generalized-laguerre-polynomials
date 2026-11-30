import Laguerre.CompositumGalois

/-!
# Composita without a monicity assumption

Multiplying a nonzero polynomial by the inverse of its leading coefficient
preserves its roots and multiplies its discriminant by a nonzero square.
Consequently it preserves every binary square-product relation. Applying
the monic compositum theorem in the original product's splitting field
removes the monicity assumption from the general splitting-field result.
-/

noncomputable section
namespace Laguerre.Independence

open Polynomial Finset
open scoped Classical

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The monic scalar normalization, with the same roots as the original
nonzero polynomial. -/
def compositumMonic (f : K[X]) : K[X] := C f.leadingCoeff⁻¹ * f

theorem compositumMonic_monic (f : K[X]) (hf : f ≠ 0) :
    (compositumMonic f).Monic := by
  simpa only [compositumMonic, mul_comm] using monic_mul_leadingCoeff_inv hf

theorem compositumMonic_separable (f : K[X]) (hf : f.Separable) :
    (compositumMonic f).Separable :=
  hf.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))))

@[simp] theorem natDegree_compositumMonic (f : K[X]) (hf : f ≠ 0) :
    (compositumMonic f).natDegree = f.natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))

@[simp] theorem rootSet_compositumMonic (f : K[X]) (hf : f ≠ 0) :
    (compositumMonic f).rootSet E = f.rootSet E := by
  simp only [compositumMonic, rootSet_def,
    aroots_C_mul f (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))]

/-- Multiplication by a nonzero scalar multiplies a positive-degree
polynomial's discriminant by the square of that scalar to degree minus one. -/
theorem discr_C_mul_eq_square_mul (f : K[X]) (hf : 0 < f.natDegree)
    (a : K) (ha : a ≠ 0) :
    (C a * f).discr = (a ^ (f.natDegree - 1)) ^ 2 * f.discr := by
  have hfn : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have hdegree : 0 < (C a * f).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_C_mul ha]
    exact hf
  have hr := resultant_deriv hdegree
  rw [natDegree_C_mul ha, derivative_C_mul, resultant_C_mul_left,
    resultant_C_mul_right, resultant_deriv (natDegree_pos_iff_degree_pos.mp hf),
    leadingCoeff_mul, leadingCoeff_C] at hr
  have hpow : a ^ f.natDegree = a ^ (f.natDegree - 1) * a := by
    conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow] at hr
  have hc : (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * a *
      f.leadingCoeff ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha)
    (leadingCoeff_ne_zero.mpr hfn)
  apply mul_left_cancel₀ hc
  linear_combination -hr

/-- The normalization changes the discriminant by a nonzero square. -/
theorem discr_compositumMonic (f : K[X]) (hf : 0 < f.natDegree) :
    (compositumMonic f).discr =
      (f.leadingCoeff⁻¹ ^ (f.natDegree - 1)) ^ 2 * f.discr :=
  discr_C_mul_eq_square_mul f hf _
    (inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)))

private theorem isSquare_square_mul_iff (a b : K) (ha : a ≠ 0) :
    IsSquare (a ^ 2 * b) ↔ IsSquare b := by
  constructor
  · intro h
    have hh := h.div (IsSquare.sq a)
    simpa [ha, mul_div_cancel_left₀] using hh
  · exact (IsSquare.sq a).mul

/-- All square-product relations are preserved, including the empty product. -/
theorem square_discr_prod_compositumMonic_iff (f : ι → K[X])
    (hf : ∀ i, 0 < (f i).natDegree) (s : Finset ι) :
    IsSquare (∏ i ∈ s, (compositumMonic (f i)).discr) ↔
      IsSquare (∏ i ∈ s, (f i).discr) := by
  simp_rw [discr_compositumMonic _ (hf _)]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  apply isSquare_square_mul_iff
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
    (inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hf i))))

/-- The full binary relation subspace, rather than just its dimension,
is unchanged by monic normalization. -/
theorem squareRelationSpace_compositumMonic (f : ι → K[X])
    (hf : ∀ i, 0 < (f i).natDegree) :
    squareRelationSpace (fun i => (compositumMonic (f i)).discr) =
      squareRelationSpace (fun i => (f i).discr) := by
  unfold squareRelationSpace
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq, square_discr_prod_compositumMonic_iff f hf]

@[simp] theorem squareclassRank_compositumMonic [Fintype ι] (f : ι → K[X])
    (hf : ∀ i, 0 < (f i).natDegree) :
    squareclassRank (fun i => (compositumMonic (f i)).discr) =
      squareclassRank (fun i => (f i).discr) := by
  unfold squareclassRank
  rw [squareRelationSpace_compositumMonic f hf]

theorem discriminantParitySubgroup_compositumMonic [Fintype ι]
    (n : ι → ℕ) (f : ι → K[X]) (hf : ∀ i, 0 < (f i).natDegree) :
    discriminantParitySubgroup n (fun i => (compositumMonic (f i)).discr) =
      discriminantParitySubgroup n (fun i => (f i).discr) := by
  ext x
  simp only [discriminantParitySubgroup, Subgroup.mem_mk,
    square_discr_prod_compositumMonic_iff f hf]

/-- Alternating containment transports along equality of the actual root
sets in a common normal extension. The automorphisms are lifted from the
first splitting field and restricted to the second. -/
theorem alternating_containment_of_same_roots [Normal K E] (f g : K[X])
    [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact ((g.map (algebraMap K E)).Splits)]
    (hroots : g.rootSet E = f.rootSet E)
    (hA : alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range) :
    alternatingGroup (g.rootSet E) ≤ (Gal.galActionHom g E).range := by
  let e : f.rootSet E ≃ g.rootSet E := Equiv.setCongr hroots.symm
  intro a ha
  have hb : e.symm.permCongr a ∈ alternatingGroup (f.rootSet E) := by
    simpa only [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr] using ha
  obtain ⟨σ, hσ⟩ := hA hb
  obtain ⟨τ, hτ⟩ := Gal.restrict_surjective f E σ
  refine ⟨Gal.restrict g E τ, ?_⟩
  apply e.symm.permCongrHom.injective
  have he : e.symm.permCongr (Gal.galActionHom g E (Gal.restrict g E τ)) =
      Gal.galActionHom f E σ := by
    ext x
    change (Gal.galActionHom g E (Gal.restrict g E τ) (e x)).val =
      (Gal.galActionHom f E σ x).val
    rw [Gal.galActionHom_restrict, ← hτ, Gal.galActionHom_restrict]
    rfl
  exact he.trans hσ

/-- The native splitting-field alternating-containment hypothesis is
unchanged by scalar normalization. -/
theorem native_alternating_compositumMonic (f : K[X]) (hf : f ≠ 0)
    (hA : alternatingGroup (f.rootSet f.SplittingField) ≤
      (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)).range) :
    alternatingGroup ((compositumMonic f).rootSet (compositumMonic f).SplittingField) ≤
      (MulAction.toPermHom (compositumMonic f).Gal
        ((compositumMonic f).rootSet (compositumMonic f).SplittingField)).range := by
  let E := f.SplittingField
  let : Fact ((f.map (algebraMap K E)).Splits) := ⟨IsSplittingField.splits E f⟩
  let : Fact (((compositumMonic f).map (algebraMap K E)).Splits) := by
    constructor
    simp only [compositumMonic, Polynomial.map_mul, Polynomial.map_C]
    exact (IsSplittingField.splits E f).C_mul _
  apply (native_alternating_iff (E := E) (compositumMonic f)).mpr
  exact alternating_containment_of_same_roots f (compositumMonic f)
    (rootSet_compositumMonic f hf) ((native_alternating_iff (E := E) f).mp hA)

/-- The original splitting field of the product is also a splitting field
of the product of the monic normalizations. -/
theorem compositumMonic_isSplittingField [Fintype ι] (f : ι → K[X])
    (hf : ∀ i, f i ≠ 0) [IsSplittingField K E (∏ i, f i)] :
    IsSplittingField K E (∏ i, compositumMonic (f i)) := by
  constructor
  · rw [Polynomial.map_prod]
    apply Splits.prod
    intro i _
    simp only [compositumMonic, Polynomial.map_mul, Polynomial.map_C]
    apply Splits.C_mul
    exact (IsSplittingField.splits E (∏ i, f i)).of_dvd
      (Polynomial.map_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hf i))
      ((Polynomial.map_dvd_map' _).mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  · rw [rootSet_prod (fun i => compositumMonic (f i))
      (fun i => (compositumMonic_monic (f i) (hf i)).ne_zero)]
    simp_rw [rootSet_compositumMonic _ (hf _)]
    rw [← rootSet_prod f hf]
    exact IsSplittingField.adjoin_rootSet E (∏ i, f i)

variable [Fintype ι]

/-- Full parity description for arbitrary separable polynomials of distinct
degrees at least five. The field is the actual splitting field of their
product; monicity and square-class independence are not assumptions. -/
def splittingFieldCompositumEquiv_of_separable [CharZero K]
    (f : ι → K[X]) [IsSplittingField K E (∏ i, f i)]
    (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (hA : ∀ i, alternatingGroup ((f i).rootSet (f i).SplittingField) ≤
      (MulAction.toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)).range) :
    (E ≃ₐ[K] E) ≃* discriminantParitySubgroup n (fun i => (f i).discr) := by
  have hpos (i : ι) : 0 < (f i).natDegree := by rw [hn i]; have := h5 i; omega
  let : IsSplittingField K E (∏ i, compositumMonic (f i)) :=
    compositumMonic_isSplittingField f (fun i => (hs i).ne_zero)
  exact (splittingFieldCompositumEquiv (E := E) (fun i => compositumMonic (f i))
    (fun i => compositumMonic_monic _ (hs i).ne_zero)
    (fun i => compositumMonic_separable _ (hs i)) n
    (fun i => (natDegree_compositumMonic _ (hs i).ne_zero).trans (hn i)) h5 hdeg
    (fun i => native_alternating_compositumMonic _ (hs i).ne_zero (hA i))).trans
      (MulEquiv.subgroupCongr (discriminantParitySubgroup_compositumMonic n f hpos))

/-- The compositum degree formula for arbitrary separable polynomials,
with the rank computed from the original discriminants. -/
theorem splittingField_compositum_degree_of_separable [CharZero K]
    (f : ι → K[X]) [IsSplittingField K E (∏ i, f i)]
    (hs : ∀ i, (f i).Separable)
    (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
    (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
    (hA : ∀ i, alternatingGroup ((f i).rootSet (f i).SplittingField) ≤
      (MulAction.toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)).range) :
    Module.finrank K E = 2 ^ squareclassRank (fun i => (f i).discr) *
      ∏ i, ((n i).factorial / 2) := by
  have hpos (i : ι) : 0 < (f i).natDegree := by rw [hn i]; have := h5 i; omega
  let : IsSplittingField K E (∏ i, compositumMonic (f i)) :=
    compositumMonic_isSplittingField f (fun i => (hs i).ne_zero)
  have h := splittingField_compositum_degree (E := E) (fun i => compositumMonic (f i))
    (fun i => compositumMonic_monic _ (hs i).ne_zero)
    (fun i => compositumMonic_separable _ (hs i)) n
    (fun i => (natDegree_compositumMonic _ (hs i).ne_zero).trans (hn i)) h5 hdeg
    (fun i => native_alternating_compositumMonic _ (hs i).ne_zero (hA i))
  rwa [squareclassRank_compositumMonic f hpos] at h

end Laguerre.Independence
