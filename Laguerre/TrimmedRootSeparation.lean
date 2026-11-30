import Laguerre.TrimmedInertia
import Laguerre.ValuationRootSeparation

/-!
# Pairwise root valuations at trimmed exponential nodes

The exact derivative valuation forces equality in every ultrametric
root-difference bound.  Two roots in the node packet are separated by
their common root valuation; all other pairs have unit difference.
The statement covers every positive node width, including composite
widths and heights not coprime to the width.
-/

noncomputable section
namespace Laguerre.Trimmed
open Polynomial Finset IsDedekindDomain NumberField WithZero
open scoped Classical

/-- The constant coefficient is a positive product, so every actual
root is nonzero. -/
theorem splittingField_root_ne_zero (n u : ℕ)
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) :
    x.val ≠ 0 := by
  intro hz
  have hx := (root_isRoot n u x).eq_zero
  rw [hz, ← coeff_zero_eq_eval_zero, coeff_map, coeff_polynomial,
    if_pos (Nat.zero_le n)] at hx
  have hc : (coefficient n u 0 : (rationalPolynomial n u).SplittingField) ≠ 0 := by
    exact_mod_cast (coefficient_pos n u 0).ne'
  exact hc (by simpa using hx)

/-- The nonunit roots of a node all have the same valuation, including
when the width and height have a common factor. -/
theorem inertiaPacket_valuation_eq
    (n u N p : ℕ) (hp : p.Prime)
    [NumberField (rationalPolynomial n u).SplittingField]
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (x y : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hx : x ∈ inertiaPacket n u w) (hy : y ∈ inertiaPacket n u w) :
    w.valuation (rationalPolynomial n u).SplittingField x.val =
      w.valuation (rationalPolynomial n u).SplittingField y.val := by
  apply (pow_left_inj₀ zero_le zero_le hN0.ne').mp
  exact (node_root_valuation n u N p hp w hnp hN0 hN hnode
    (root_isRoot n u x) (Finset.mem_filter.mp hx).2).trans
    (node_root_valuation n u N p hp w hnp hN0 hN hnode
      (root_isRoot n u y) (Finset.mem_filter.mp hy).2).symm

/-- At an arbitrary large-prime node, the difference of two distinct
actual splitting-field roots has the maximum of their valuations. -/
theorem node_root_difference_valuation
    (n u N p : ℕ) (hp : p.Prime)
    [NumberField (rationalPolynomial n u).SplittingField]
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (x y : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hxy : x ≠ y) :
    w.valuation (rationalPolynomial n u).SplittingField (x.val-y.val) =
      max (w.valuation (rationalPolynomial n u).SplittingField x.val)
        (w.valuation (rationalPolynomial n u).SplittingField y.val) := by
  let L := (rationalPolynomial n u).SplittingField
  let P := (polynomial n u).map (Int.castRingHom L)
  have hmap : (rationalPolynomial n u).map (algebraMap ℚ L) = P := by
    simp only [rationalPolynomial, Polynomial.map_map, RingHom.eq_intCast', P]
  have hm : P.Monic := (monic_polynomial n u).map _
  have hs : P.Splits := hmap ▸ SplittingField.splits (rationalPolynomial n u)
  have hsep : P.Separable := hmap ▸
    (separable_of_large_prime_node n u N p hp hnp hN0 hN hnode).map
  have hroot (z : (rationalPolynomial n u).rootSet L) : P.IsRoot z.val := by
    have hz := Polynomial.aeval_eq_zero_of_mem_rootSet z.property
    simpa only [IsRoot.def, ← eval_map_algebraMap, hmap] using hz
  have hintegral (z : L) (hz : z ∈ P.roots) : w.valuation L z ≤ 1 := by
    let zO : 𝓞 L := ⟨z, by
      refine ⟨polynomial n u, monic_polynomial n u, ?_⟩
      rw [eval₂_eq_eval_map, algebraMap_int_eq]
      exact ((Polynomial.mem_roots hm.ne_zero).mp hz).eq_zero⟩
    exact w.valuation_le_one zO
  have hequal (z : L) (hz : z ∈ P.roots) (t : L) (ht : t ∈ P.roots)
      (hzv : w.valuation L z < 1) (htv : w.valuation L t < 1) :
      w.valuation L z = w.valuation L t := by
    apply (pow_left_inj₀ zero_le zero_le hN0.ne').mp
    exact (node_root_valuation n u N p hp w hnp hN0 hN hnode
      ((Polynomial.mem_roots hm.ne_zero).mp hz) hzv).trans
      (node_root_valuation n u N p hp w hnp hN0 hN hnode
        ((Polynomial.mem_roots hm.ne_zero).mp ht) htv).symm
  have hcard : (P.roots.toFinset.filter (fun z => w.valuation L z < 1)).card = N := by
    rw [← inertiaPacket_card n u N p hp w hnp hN0 hN hnode]
    symm
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm.ne_zero).mpr (hroot z)),
          (Finset.mem_filter.mp hz).2⟩
    · intro z _ t _ hzt
      exact Subtype.ext hzt
    · intro z hz
      have hzroot : P.IsRoot z := (Polynomial.mem_roots hm.ne_zero).mp
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
      have hzset : z ∈ (rationalPolynomial n u).rootSet L := by
        rw [Polynomial.mem_rootSet]
        exact ⟨(monic_polynomial n u).map (Int.castRingHom ℚ) |>.ne_zero,
          by simpa only [← eval_map_algebraMap, hmap] using hzroot.eq_zero⟩
      refine ⟨⟨z, hzset⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  exact Newton.valuation_root_difference_of_derivative (w.valuation L) P hm hs hsep N
    hintegral hequal hcard
    (fun z hz => node_derivative_valuation n u N p hp w hnp hN0 hN hnode
      ((Polynomial.mem_roots hm.ne_zero).mp hz))
    (hroot x) (hroot y) (fun h => hxy (Subtype.ext h))

/-- Any pair involving a root outside the zero packet has unit
difference. In particular, the nonzero residual roots are distinct. -/
theorem node_root_difference_eq_one_of_unit
    (n u N p : ℕ) (hp : p.Prime)
    [NumberField (rationalPolynomial n u).SplittingField]
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (x y : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hxy : x ≠ y) (hx : w.valuation (rationalPolynomial n u).SplittingField x.val = 1)
    (hy : w.valuation (rationalPolynomial n u).SplittingField y.val ≤ 1) :
    w.valuation (rationalPolynomial n u).SplittingField (x.val-y.val) = 1 := by
  rw [node_root_difference_valuation n u N p hp w hnp hN0 hN hnode x y hxy,
    hx, max_eq_left hy]

end Laguerre.Trimmed
