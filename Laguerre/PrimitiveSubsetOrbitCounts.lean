import Laguerre.PrimitiveSubsetCommonSupport
import Laguerre.PrimitiveSubsetFibers
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Common fixed-subset counts from orbit multiplicities

The invariant subsets of a finite group are exactly unions of its orbits.
Their count is encoded by the singleton-orbit count and the multiplicities
of orbit sizes from two through the requested subset size. A slack
coordinate makes the sum of the encoding equal to the number of letters
in nontrivial orbits.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset Equiv MulAction Polynomial
open scoped Classical

variable (G : Type*) (α : Type*) [Group G] [Fintype G] [Fintype α]
  [DecidableEq α] [MulAction G α]

local instance : Fintype (orbitRel.Quotient G α) := Fintype.ofFinite _

/-- The canonical map to the finite orbit set. -/
def orbitMap : α → orbitRel.Quotient G α := Quotient.mk''

/-- The number of orbits of a specified cardinality. -/
def orbitMultiplicity (d : ℕ) : ℕ :=
  ((univ : Finset (orbitRel.Quotient G α)).filter
    (fun b => (finiteFiber (orbitMap G α) b).card=d)).card

variable {G α}

omit [Fintype G] [Fintype α] [DecidableEq α] in
private theorem orbitMap_surjective : Function.Surjective (orbitMap G α) :=
  Quotient.mk''_surjective

omit [Fintype G] [Fintype α] [DecidableEq α] in
private theorem orbitMap_smul (g : G) (x : α) : orbitMap G α (g • x)=orbitMap G α x :=
  orbitRel.Quotient.quotient_smul_eq

private theorem commonFixedSubsets_eq_saturated (ℓ : ℕ) :
    commonFixedSubsets G α ℓ=saturatedSubsets (orbitMap G α) ℓ := by
  ext S
  simp only [commonFixedSubsets,saturatedSubsets,mem_filter]
  apply and_congr_right
  intro hS
  constructor
  · intro h x hx y hy
    obtain ⟨g,hg⟩ := (Quotient.exact hy : orbitRel G α y x)
    rw [←hg,←h g]
    exact mem_image_of_mem (toPerm g) hx
  · intro h g
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact h x hx (g • x) (orbitMap_smul g x)
    · rw [card_image_of_injective S (toPerm g).injective]

omit [Fintype G] [DecidableEq α] in
private theorem orbit_fiber_card_one_iff (x : α) :
    (finiteFiber (orbitMap G α) (orbitMap G α x)).card=1 ↔ ∀g:G,g • x=x := by
  have hx : x∈finiteFiber (orbitMap G α) (orbitMap G α x) := by simp [finiteFiber]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := card_eq_one.mp h
    have hxy : x=y := by simpa only [hy,mem_singleton] using hx
    intro g
    have hg : g • x∈finiteFiber (orbitMap G α) (orbitMap G α x) := by
      simp only [finiteFiber,mem_filter,mem_univ,true_and,orbitMap_smul]
    have hg' : g • x=y := by simpa only [hy,mem_singleton] using hg
    exact hg'.trans hxy.symm
  · intro h
    have he : finiteFiber (orbitMap G α) (orbitMap G α x)={x} := by
      ext y
      simp only [finiteFiber,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hy
        obtain ⟨g,hg⟩ := (Quotient.exact hy : orbitRel G α y x)
        exact hg.symm.trans (h g)
      · rintro rfl
        rfl
    simp [he]

/-- Singleton orbits account for precisely the common fixed letters. -/
theorem orbitMultiplicity_one :
    orbitMultiplicity G α 1=Fintype.card α-(commonMovedLetters G α).card := by
  let f := orbitMap G α
  let U := (univ : Finset (orbitRel.Quotient G α)).filter
    (fun b => (finiteFiber f b).card=1)
  have hsum : (∑ b∈U, (finiteFiber f b).card)=U.card := by
    calc
      _=∑ _b∈U,1 := sum_congr rfl (fun b hb => (mem_filter.mp hb).2)
      _=_ := by simp
  have hfiber := sum_card_fiberwise_eq_card_filter (univ : Finset α) U f
  change (∑ b∈U, (finiteFiber f b).card)=_ at hfiber
  have he : (univ : Finset α).filter (fun x => f x∈U)=univ\commonMovedLetters G α := by
    ext x
    simp only [U,mem_filter,mem_univ,true_and,mem_sdiff,commonMovedLetters]
    change (finiteFiber (orbitMap G α) (orbitMap G α x)).card=1 ↔ ¬∃g:G,g • x≠x
    rw [orbit_fiber_card_one_iff]
    simp only [not_exists,not_not]
  change U.card=_
  rw [←hsum,hfiber,he,card_sdiff_of_subset (subset_univ _),card_univ]

/-- The number of small nontrivial orbits is at most the number of letters
in all nontrivial orbits. -/
theorem sum_orbitMultiplicity_le_commonMoved (ℓ : ℕ) :
    (∑ d∈Icc 2 ℓ, orbitMultiplicity G α d)≤(commonMovedLetters G α).card := by
  let f := orbitMap G α
  let w := fun b : orbitRel.Quotient G α => (finiteFiber f b).card
  let U := (univ : Finset (orbitRel.Quotient G α)).filter (fun b => w b∈Icc 2 ℓ)
  have hsum : (∑ d∈Icc 2 ℓ, orbitMultiplicity G α d)=U.card := by
    exact sum_card_fiberwise_eq_card_filter univ (Icc 2 ℓ) w
  rw [hsum]
  have hl : U.card≤∑ b∈U,w b := by
    rw [card_eq_sum_ones]
    exact sum_le_sum (fun b hb => by have := (mem_Icc.mp (mem_filter.mp hb).2).1; omega)
  have hsumw : (∑ b∈U,w b)=((univ : Finset α).filter (fun x=>f x∈U)).card :=
    sum_card_fiberwise_eq_card_filter univ U f
  apply hl.trans
  rw [hsumw]
  apply card_le_card
  intro x hx
  have hw : 2≤w (f x) := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).2).2).1
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! h
  have hh := (orbit_fiber_card_one_iff x).mpr h
  change w (f x)=1 at hh
  omega

/-- The actual common fixed-subset count is the coefficient of the orbit
size generating polynomial. -/
theorem commonFixedSubsets_card_eq_orbit_coefficient (ℓ : ℕ) :
    (commonFixedSubsets G α ℓ).card =
      (∏ d∈Icc 1 ℓ, ((X : ℕ[X])^d+1)^(orbitMultiplicity G α d)).coeff ℓ := by
  rw [commonFixedSubsets_eq_saturated,
    saturatedSubsets_card_eq_coeff _ orbitMap_surjective,
    fiberSubsetPolynomial_eq_prod_sizes _ orbitMap_surjective]
  rfl

/-- A universal integer-valued candidate indexed by a bounded-sum vector.
The zeroth coordinate is slack; subsequent coordinates count orbits of
sizes two through `ℓ`. -/
def subsetCandidateCount (m ℓ : ℕ) (v : Fin ℓ → ℕ) : ℕ :=
  (((X : ℕ[X])+1)^(m-∑i,v i) *
    ∏ i : Fin ℓ, if i.val=0 then 1 else (X^(i.val+1)+1)^(v i)).coeff ℓ

/-- Every common fixed-subset count has a bounded-sum orbit encoding.
The sum is exactly the number of letters in nontrivial group orbits. -/
theorem exists_commonFixedSubsets_encoding {ℓ : ℕ} (hℓ : 1≤ℓ) :
    ∃ v : Fin ℓ → ℕ, (∑ i,v i)=(commonMovedLetters G α).card ∧
      (commonFixedSubsets G α ℓ).card=subsetCandidateCount (Fintype.card α) ℓ v := by
  let T := (commonMovedLetters G α).card
  let S := (univ : Finset (Fin ℓ)).filter (fun i => i.val≠0)
  let A := ∑ i∈S, orbitMultiplicity G α (i.val+1)
  have hs : A=∑ d∈Icc 2 ℓ, orbitMultiplicity G α d := by
    apply sum_bij (fun i _ => i.val+1)
    · intro i hi
      exact mem_Icc.mpr ⟨by have := (mem_filter.mp hi).2; omega,by omega⟩
    · intro i hi j hj hij
      exact Fin.ext (by omega)
    · intro d hd
      obtain ⟨hd2,hdℓ⟩ := mem_Icc.mp hd
      refine ⟨⟨d-1,by omega⟩,?_,by dsimp; omega⟩
      exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
    · intro i hi
      rfl
  have hA : A≤T := hs ▸ sum_orbitMultiplicity_le_commonMoved (G:=G) (α:=α) ℓ
  let v : Fin ℓ → ℕ := fun i => if i.val=0 then T-A else orbitMultiplicity G α (i.val+1)
  let i0 : Fin ℓ := ⟨0,by omega⟩
  have hzero : (univ : Finset (Fin ℓ)).filter (fun i => i.val=0)={i0} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have hsum : (∑ i,v i)=T := by
    dsimp [v]
    rw [sum_ite,hzero,sum_singleton]
    change T-A+A=T
    exact Nat.sub_add_cancel hA
  refine ⟨v,hsum,?_⟩
  have hp : (∏ i : Fin ℓ, if i.val=0 then (1 : ℕ[X]) else (X^(i.val+1)+1)^(v i)) =
      ∏ d∈Icc 2 ℓ, ((X : ℕ[X])^d+1)^(orbitMultiplicity G α d) := by
    calc
      _=∏ i∈S, ((X : ℕ[X])^(i.val+1)+1)^(orbitMultiplicity G α (i.val+1)) := by
        simp only [S,prod_filter]
        apply prod_congr rfl
        intro i hi
        by_cases hz : i.val=0 <;> simp [v,hz]
      _=_ := by
        apply prod_bij (fun i _ => i.val+1)
        · intro i hi
          exact mem_Icc.mpr ⟨by have := (mem_filter.mp hi).2; omega,by omega⟩
        · intro i hi j hj hij
          exact Fin.ext (by omega)
        · intro d hd
          obtain ⟨hd2,hdℓ⟩ := mem_Icc.mp hd
          refine ⟨⟨d-1,by omega⟩,?_,by dsimp; omega⟩
          exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
        · intro i hi
          rfl
  have hI : Icc 1 ℓ=insert 1 (Icc 2 ℓ) := by
    ext d
    simp only [mem_Icc,mem_insert]
    omega
  have hone : 1∉Icc 2 ℓ := by simp
  rw [commonFixedSubsets_card_eq_orbit_coefficient,subsetCandidateCount,hsum,hp,
    hI,prod_insert hone,pow_one,orbitMultiplicity_one]

end Laguerre.Primitive
