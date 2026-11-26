import Laguerre.PrimitiveSmallSupportLocal

/-!
# The common fixed set of actual inertia

If a prime divisor of a node width does not divide its valuation, no point
of the Newton packet is fixed by the entire inertia subgroup. Every point
outside the packet is fixed. Hence the common fixed set has exactly the
complementary node label as its cardinality. This gives a route to the
Cartesian divisor obstruction without choosing a tame inertia generator.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset IsDedekindDomain NumberField Equiv MulAction
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An equivariant bijection transports the common fixed set. -/
theorem fixedPoints_ncard_eq_of_equivariant {G α β : Type*} [Group G]
    [MulAction G α] [MulAction G β] (e : α ≃ β)
    (he : ∀g:G,∀x:α,e (g • x)=g • e x) :
    (fixedPoints G α).ncard=(fixedPoints G β).ncard := by
  have himage : e '' fixedPoints G α=fixedPoints G β := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      intro g
      rw [←he,hx g]
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      intro g
      apply e.injective
      rw [he,e.apply_symm_apply,hy g]
  rw [←himage,Set.ncard_image_of_injective _ e.injective]

section AtPrime
variable {n s : ℕ} [NumberField (H n (s:ℚ)).SplittingField]

/-- The actual inertia common fixed set is exactly the packet complement. -/
theorem inertia_fixedPoints_eq_heightOnePacket_compl
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    fixedPoints (w.asIdeal.inertia (H n (s:ℚ)).Gal)
      ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)=
        (heightOnePacket n s w : Set _)ᶜ := by
  ext x
  constructor
  · intro hx hxpacket
    have horbit := heightOnePacket_orbit_card_ge hf hp w hnp hs hj hnode hP hPN hPe x hxpacket
    have hsub : orbit (w.asIdeal.inertia (H n (s:ℚ)).Gal) x⊆{x} := by
      rintro y ⟨g,rfl⟩
      exact Set.mem_singleton_iff.mpr (hx g)
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at hcard
    have := hP.two_le
    omega
  · intro hx g
    exact inertia_fixes_outside_heightOnePacket hp w hnp x hx g

/-- The common fixed-point count of the actual inertia group is the
node label `j`, not just an upper or lower bound. -/
theorem inertia_fixedPoints_card
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    (fixedPoints (w.asIdeal.inertia (H n (s:ℚ)).Gal)
      ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)).ncard=j := by
  have hsum := Set.ncard_add_ncard_compl
    (↑(heightOnePacket n s w) : Set ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField))
  rw [←inertia_fixedPoints_eq_heightOnePacket_compl hf hp w hnp hs hj hnode hP hPN hPe,
    Set.ncard_coe_finset,heightOnePacket_card hf hp w hnp hs hj hnode,
    Nat.card_eq_fintype_card] at hsum
  have hroot : Fintype.card ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)=n := by
    exact (Polynomial.card_rootSet_eq_natDegree hf.separable
      (SplittingField.splits (H n (s:ℚ)))).trans (natDegree_H _ _)
  omega

/-- The same exact common fixed count holds on the complex roots. -/
theorem inertia_complex_fixedPoints_card
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    (fixedPoints (w.asIdeal.inertia (H n (s:ℚ)).Gal)
      ((H n (s:ℚ)).rootSet ℂ)).ncard=j := by
  let e := Gal.rootsEquivRoots (H n (s:ℚ)) ℂ
  have he : ∀g:w.asIdeal.inertia (H n (s:ℚ)).Gal,
      ∀x:(H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField,e (g • x)=g • e x := by
    intro g x
    change e (Adelic.permuteRoots (H n (s:ℚ)) (g:(H n (s:ℚ)).Gal) x)=
      (g:(H n (s:ℚ)).Gal) • e x
    rw [Gal.smul_def]
    exact (congrArg (fun y => e ((g:(H n (s:ℚ)).Gal) • y)) (e.symm_apply_apply x)).symm
  rw [←fixedPoints_ncard_eq_of_equivariant e he]
  exact inertia_fixedPoints_card hf hp w hnp hs hj hnode hP hPN hPe

end AtPrime

/-- An actual inertia subgroup with the exact common fixed count exists
whenever a width prime does not divide the large-prime node valuation. -/
theorem exists_subgroup_fixedPoints_card_of_node {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    ∃I:Subgroup (H n (s:ℚ)).Gal,
      (fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard=j := by
  let L := (H n (s:ℚ)).SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let v := Newton.rationalPrimeHeight p hp
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q,hQ,hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) v.asIdeal
  let := hQ
  let := hQv
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let : w.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := hQv
  exact ⟨w.asIdeal.inertia _,inertia_complex_fixedPoints_card hf hp w hnp hs hj hnode hP hPN hPe⟩

end Laguerre
