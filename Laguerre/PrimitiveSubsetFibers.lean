import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting subsets that are unions of fibers

For a surjection of finite sets, the generating polynomial for saturated
subsets is the product of `X^d+1` over the fibers of size `d`. Fibers larger
than the requested subset size can be omitted. This elementary count is
used for the orbit partition of a finite permutation group.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Polynomial
open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The full finite fiber of a map. -/
def finiteFiber (f : α → β) (b : β) : Finset α := univ.filter (fun x => f x=b)

/-- A subset is saturated if it is a union of whole fibers. -/
def FiberSaturated (f : α → β) (S : Finset α) : Prop :=
  ∀ x∈S, ∀ y, f y=f x → y∈S

/-- All saturated subsets of the specified size. -/
def saturatedSubsets (f : α → β) (ℓ : ℕ) : Finset (Finset α) :=
  (univ.powersetCard ℓ).filter (FiberSaturated f)

/-- The fiber generating polynomial, omitting fibers too large to occur. -/
def fiberSubsetPolynomial (f : α → β) (ℓ : ℕ) : ℕ[X] :=
  ∏ b ∈ (univ : Finset β).filter (fun b => (finiteFiber f b).card≤ℓ),
    (X^(finiteFiber f b).card+1)

omit [Fintype β] [DecidableEq β] in
theorem coeff_prod_X_pow_add_one (U : Finset β) (w : β → ℕ) (ℓ : ℕ) :
    (∏ b∈U, ((X : ℕ[X])^(w b)+1)).coeff ℓ =
      (U.powerset.filter (fun S => ∑ b∈S, w b=ℓ)).card := by
  rw [prod_add_one]
  simp only [Finset.prod_pow_eq_pow_sum,finsetSum_coeff,coeff_X_pow]
  rw [card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro S hS
  simp only [eq_comm]

omit [Fintype β] [DecidableEq α] in
private theorem saturated_preimage_image (f : α → β) (S : Finset α)
    (hS : FiberSaturated f S) : univ.filter (fun x => f x∈S.image f)=S := by
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨y,hy,hf⟩
    exact hS y hy x hf.symm
  · intro hx
    exact ⟨x,hx,rfl⟩

omit [Fintype β] [DecidableEq α] in
private theorem image_preimage (f : α → β) (hf : Function.Surjective f) (U : Finset β) :
    (univ.filter (fun x => f x∈U)).image f=U := by
  ext b
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hb
    obtain ⟨x,rfl⟩ := hf b
    exact ⟨x,hb,rfl⟩

omit [DecidableEq α] in
/-- The exact generating-polynomial count for saturated subsets. -/
theorem saturatedSubsets_card_eq_coeff (f : α → β) (hf : Function.Surjective f) (ℓ : ℕ) :
    (saturatedSubsets f ℓ).card=(fiberSubsetPolynomial f ℓ).coeff ℓ := by
  rw [fiberSubsetPolynomial,coeff_prod_X_pow_add_one]
  let U := (univ : Finset β).filter (fun b => (finiteFiber f b).card≤ℓ)
  apply card_bij (fun S _ => S.image f)
  · intro S hS
    obtain ⟨hScard,hSat⟩ := mem_filter.mp hS
    have hcard := (mem_powersetCard.mp hScard).2
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_,?_⟩
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have hsub : finiteFiber f (f x) ⊆ S := by
        intro y hy
        exact hSat x hx y (mem_filter.mp hy).2
      exact (card_le_card hsub).trans_eq hcard
    · have hsum := sum_card_fiberwise_eq_card_filter (univ : Finset α) (S.image f) f
      change (∑ b∈S.image f, (finiteFiber f b).card)=ℓ
      change (∑ b∈S.image f, ((univ : Finset α).filter (fun x => f x=b)).card)=ℓ
      rw [hsum,saturated_preimage_image f S hSat,hcard]
  · intro S hS T hT hST
    have hs := saturated_preimage_image f S (mem_filter.mp hS).2
    have ht := saturated_preimage_image f T (mem_filter.mp hT).2
    rw [←hs,←ht,hST]
  · intro V hV
    obtain ⟨hVsub,hVsum⟩ := mem_filter.mp hV
    refine ⟨univ.filter (fun x => f x∈V),?_,image_preimage f hf V⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · have hsum := sum_card_fiberwise_eq_card_filter (univ : Finset α) V f
      exact hsum.symm.trans hVsum
    · intro x hx y hxy
      apply mem_filter.mpr
      exact ⟨mem_univ _,hxy ▸ (mem_filter.mp hx).2⟩

omit [DecidableEq α] in
/-- Positive fiber weights allow the product to be grouped by size. -/
theorem fiberSubsetPolynomial_eq_prod_sizes (f : α → β)
    (hf : Function.Surjective f) (ℓ : ℕ) :
    fiberSubsetPolynomial f ℓ = ∏ d∈Icc 1 ℓ,
      ((X : ℕ[X])^d+1)^((univ : Finset β).filter (fun b => (finiteFiber f b).card=d)).card := by
  let U := (univ : Finset β).filter (fun b => (finiteFiber f b).card≤ℓ)
  have hpos (b : β) : 0<(finiteFiber f b).card := by
    obtain ⟨x,rfl⟩ := hf b
    exact card_pos.mpr ⟨x,by simp [finiteFiber]⟩
  have hmaps : ∀ b∈U, (finiteFiber f b).card∈Icc 1 ℓ := by
    intro b hb
    exact mem_Icc.mpr ⟨hpos b,(mem_filter.mp hb).2⟩
  rw [fiberSubsetPolynomial]
  rw [←prod_fiberwise_of_maps_to hmaps]
  apply prod_congr rfl
  intro d hd
  have he : U.filter (fun b => (finiteFiber f b).card=d)=
      (univ : Finset β).filter (fun b => (finiteFiber f b).card=d) := by
    ext b
    simp only [U,mem_filter,mem_univ,true_and]
    constructor
    · exact And.right
    · intro hb
      exact ⟨hb ▸ (mem_Icc.mp hd).2,hb⟩
  rw [he]
  calc
    _ = ∏ _b∈(univ : Finset β).filter (fun b => (finiteFiber f b).card=d), ((X : ℕ[X])^d+1) := by
      apply prod_congr rfl
      intro b hb
      rw [(mem_filter.mp hb).2]
    _ = _ := prod_const _

end Laguerre.Primitive
