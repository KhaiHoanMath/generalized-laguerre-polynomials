import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Root separation from exact derivative valuations

For integral roots with one common nonunit valuation, the ultrametric
inequality bounds each root difference.  If the derivative attains the
product of these bounds, every individual bound is an equality.  This
recovers pairwise root separation directly from the polynomial, without
assuming a Hensel factorization or a cyclic inertia group.
-/

noncomputable section
namespace Laguerre.Newton
open Polynomial Finset
open scoped Classical

/-- Equality in a positive product of ultrametric bounds forces equality
at each factor. -/
theorem valuation_sub_eq_of_prod_eq
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (S : Finset K) {x : K}
    (hprod : (∏ y ∈ S.erase x, v (x-y)) =
      ∏ y ∈ S.erase x, max (v x) (v y))
    {y : K} (hy : y ∈ S) (hxy : x ≠ y) :
    v (x-y) = max (v x) (v y) := by
  apply le_antisymm (v.map_sub x y)
  by_contra h
  have hlt : v (x-y) < max (v x) (v y) := lt_of_not_ge h
  have hprodlt := Finset.prod_lt_prod
    (s := S.erase x) (f := fun z => v (x-z))
    (g := fun z => max (v x) (v z))
    (fun z hz => v.pos_iff.mpr (sub_ne_zero.mpr
      (Finset.mem_erase.mp hz).1.symm))
    (fun z _ => v.map_sub x z)
    ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hlt⟩
  exact (ne_of_lt hprodlt) hprod

/-- The derivative is the product of the differences from the other
distinct roots, expressed as a finite set. -/
theorem valuation_derivative_eq_prod_root_differences
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (P : K[X]) (hm : P.Monic)
    (hs : P.Splits) (hsep : P.Separable)
    {x : K} (hx : P.IsRoot x) :
    v (P.derivative.eval x) =
      ∏ y ∈ P.roots.toFinset.erase x, v (x-y) := by
  have hmem : x ∈ P.roots := (Polynomial.mem_roots hm.ne_zero).mpr hx
  rw [hs.eval_root_derivative hm hmem, map_multiset_prod]
  rw [Finset.prod_eq_multiset_prod, Finset.erase_val,
    Multiset.toFinset_val, (Polynomial.nodup_roots hsep).dedup]
  simp only [Multiset.map_map, Function.comp_def]

/-- A split separable monic polynomial whose roots are integral and
whose nonunit roots all have the same valuation has completely separated
root residues as soon as the derivative has its extremal valuation.
The exponent counts the nonunit roots, with the chosen root removed. -/
theorem valuation_root_difference_of_derivative
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (P : K[X]) (hm : P.Monic)
    (hs : P.Splits) (hsep : P.Separable) (N : ℕ)
    (hintegral : ∀ x ∈ P.roots, v x ≤ 1)
    (hequal : ∀ x ∈ P.roots, ∀ y ∈ P.roots,
      v x < 1 → v y < 1 → v x = v y)
    (hcard : (P.roots.toFinset.filter (fun x => v x < 1)).card = N)
    (hderivative : ∀ x ∈ P.roots,
      v (P.derivative.eval x) = (v x)^(N-1))
    {x y : K} (hx : P.IsRoot x) (hy : P.IsRoot y) (hxy : x ≠ y) :
    v (x-y) = max (v x) (v y) := by
  have hxmem : x ∈ P.roots := (Polynomial.mem_roots hm.ne_zero).mpr hx
  have hymem : y ∈ P.roots := (Polynomial.mem_roots hm.ne_zero).mpr hy
  apply valuation_sub_eq_of_prod_eq v P.roots.toFinset
    (x := x) (y := y) ?_ (Multiset.mem_toFinset.mpr hymem) hxy
  rw [← valuation_derivative_eq_prod_root_differences v P hm hs hsep hx,
    hderivative x hxmem]
  by_cases hvx : v x < 1
  · have hmax (z : K) (hz : z ∈ P.roots.toFinset.erase x) :
        max (v x) (v z) = if v z < 1 then v x else 1 := by
      have hzmem := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz)
      by_cases hvz : v z < 1
      · rw [if_pos hvz, hequal x hxmem z hzmem hvx hvz, max_self]
      · have hz1 : v z = 1 := le_antisymm (hintegral z hzmem) (le_of_not_gt hvz)
        rw [if_neg hvz, hz1, max_eq_right hvx.le]
    rw [Finset.prod_congr rfl hmax, ← Finset.prod_filter, Finset.prod_const,
      Finset.filter_erase, Finset.card_erase_of_mem]
    · rw [hcard]
    · exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hxmem, hvx⟩
  · have hx1 : v x = 1 := le_antisymm (hintegral x hxmem) (le_of_not_gt hvx)
    rw [hx1, one_pow]
    symm
    apply Finset.prod_eq_one
    intro z hz
    exact max_eq_left (hintegral z
      (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz)))

end Laguerre.Newton
