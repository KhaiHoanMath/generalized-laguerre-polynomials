import Laguerre.PrimitivePrimeOrder
import Laguerre.PrimitiveSubsetExclusion
import Laguerre.PrimitiveCartesianExclusion
import Laguerre.PrimitiveWreathModels

/-!
# Primitive containment from one universal classification statement

The family-specific primitive argument is complete: actual prime-order
root permutations have sufficiently large fixed-point ratio, and the
proper subset and Cartesian models are excluded arithmetically.

`BurnessGuralnickClassification` records the one remaining general
finite-group theorem. It is an explicit proposition supplied to the
results below, not an axiom and not a proved declaration.

## Mathematical source and scope

T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive
groups and applications*, Advances in Mathematics 411 (2022), 108778,
Corollary 2 and Remark 2, article page 5:
https://doi.org/10.1016/j.aim.2022.108778

The primary published PDF is available at
https://research-information.bris.ac.uk/ws/portalfiles/portal/352858685/1_s2.0_S0001870822005953_main.pdf

Corollary 2 has threshold `1 / sqrt (p+1)`. Its exceptional action is a
product of actions on `ℓ`-subsets, with product exponent at least one;
Remark 2 permits `1 ≤ ℓ < m/2`. Exponent at least two gives a Cartesian
model. Exponent one and `ℓ ≥ 2` give a proper subset model. Exponent one
and `ℓ = 1` give alternating containment on the original set. The
interface below retains exactly these alternatives and discards the
unneeded socle-containment data in the exceptional models. It is thus a
weaker consequence of the cited universal theorem, stated independently
of Laguerre polynomials. The harmless restriction to degree at least
five suffices for all applications here.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The universal finite primitive-group consequence of Burness--Guralnick
Corollary 2 needed in this development. It remains an explicit hypothesis.
All actions are finite and faithful, and all exceptional alternatives
are actual equivariant action models. -/
def BurnessGuralnickClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X] [MulAction G X],
    Function.Injective (toPermHom G X) → 5≤Fintype.card X → IsPreprimitive G X →
    ∀ (g : G) (p : ℕ), p.Prime → orderOf (toPerm g : Perm X)=p →
      1/Real.sqrt ((p:ℝ)+1)<Primitive.fixedPointRatio (toPerm g : Perm X) →
      alternatingGroup X≤(toPermHom G X).range ∨
        Nonempty (Primitive.SubsetActionModel G X) ∨
        Nonempty (Primitive.CartesianActionModel G X)

/-- The explicit exceptional-model formulation of the cited Corollary 2.
This retains the subset-wreath coordinate laws and alternating-base
containment. Like `BurnessGuralnickClassification`, it is a proposition
awaiting a formal proof; the conversion to the arithmetic interface below
is proved in Lean. -/
def BurnessGuralnickWreathClassification : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Fintype X] [DecidableEq X] [MulAction G X],
    Function.Injective (toPermHom G X) → 5≤Fintype.card X → IsPreprimitive G X →
    ∀ (g : G) (p : ℕ), p.Prime → orderOf (toPerm g : Perm X)=p →
      1/Real.sqrt ((p:ℝ)+1)<Primitive.fixedPointRatio (toPerm g : Perm X) →
      Nonempty (Primitive.SubsetWreathActionModel G X)

/-- The three arithmetic alternatives follow from the literal exceptional
subset-wreath model, including all single-coordinate and singleton cases. -/
theorem BurnessGuralnickWreathClassification.toClassification
    (hBG : BurnessGuralnickWreathClassification) : BurnessGuralnickClassification := by
  intro G X _ _ _ _ _ hfaith hcard hprim g p hp horder hfpr
  obtain ⟨M⟩ := hBG G X hfaith hcard hprim g p hp horder hfpr
  exact M.alternatives

/-- The abstract classification applies to the actual root action, whose
faithfulness is proved by the splitting-field Galois representation. -/
theorem containsAlternating_of_classification {f : ℚ[X]}
    (hBG : BurnessGuralnickClassification)
    (hcard : 5≤Fintype.card (f.rootSet ℂ))
    (hprim : IsPreprimitive f.Gal (f.rootSet ℂ))
    (hsubset : ¬Nonempty (Primitive.SubsetActionModel f.Gal (f.rootSet ℂ)))
    (hcartesian : ¬Nonempty (Primitive.CartesianActionModel f.Gal (f.rootSet ℂ)))
    (g : f.Gal) {p : ℕ} (hp : p.Prime)
    (horder : orderOf (toPerm g : Perm (f.rootSet ℂ))=p)
    (hfpr : 1/Real.sqrt ((p:ℝ)+1)<Primitive.fixedPointRatio
      (toPerm g : Perm (f.rootSet ℂ))) : ContainsAlternating f := by
  have hfaith : Function.Injective (toPermHom f.Gal (f.rootSet ℂ)) :=
    Gal.galActionHom_injective f ℂ
  rcases hBG f.Gal (f.rootSet ℂ) hfaith hcard hprim g p hp horder hfpr with
    hA | hS | hC
  · exact hA
  · exact (hsubset hS).elim
  · exact (hcartesian hC).elim

/-- All family-specific primitive estimates are supplied internally.
The sole remaining input is the universal finite-group classification,
uniformly over every positive integral parameter. -/
theorem exists_primitive_containsAlternating_of_classification
    (hBG : BurnessGuralnickClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Np,hp⟩ := exists_prime_order_large_fixedPointRatio
  obtain ⟨Ns,hs⟩ := exists_no_subset_root_action
  obtain ⟨Nc,hc⟩ := exists_no_cartesian_root_action
  obtain ⟨Nk,hk⟩ := exists_cubic_containsAlternating
  refine ⟨max 5 (max Np (max Ns (max Nc Nk))),?_⟩
  intro n s hn hpos hf hprim
  by_cases hsmall : (s:ℝ)≤(n:ℝ)^3/(10*Real.log n)
  · exact hk n s (by omega) hpos hsmall hf
  have hlarge := lt_of_not_ge hsmall
  obtain ⟨g,p,hprime,horder,hfpr⟩ := hp n s (by omega) hpos hf
  have hcard : Fintype.card ((H n (s:ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),natDegree_H]
  exact containsAlternating_of_classification hBG (by rw [hcard]; omega) hprim
    (hs n s (by omega) hpos hlarge hf) (hc n s (by omega) hpos hlarge hf)
    g hprime horder hfpr

/-- Source-level variant using the explicit subset-wreath conclusion of
Burness--Guralnick rather than its three-alternative consequence. -/
theorem exists_primitive_containsAlternating_of_wreath_classification
    (hBG : BurnessGuralnickWreathClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s:ℚ)) :=
  exists_primitive_containsAlternating_of_classification hBG.toClassification

end Laguerre
