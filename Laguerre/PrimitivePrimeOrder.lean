import Laguerre.PrimitiveSmallSupport
import Laguerre.PrimitiveCartesianSupport
import Laguerre.CubicAlternating
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform small support and the prime-order fixed-point ratio

Combining the cubic alternating-containment theorem with the actual inertia
construction proves small support for every positive integral parameter.
Taking a suitable power produces an element of prime order without increasing
its support. The final theorem verifies, with a strict numerical margin, the
fixed-point-ratio hypothesis used in the Burness--Guralnick classification.
No classification theorem is asserted or assumed here.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Filter Equiv
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Alternating containment in degree at least three supplies an actual
Galois automorphism whose root permutation is a three-cycle. -/
theorem exists_galois_three_cycle {f : ℚ[X]} (hf : f.Separable)
    (hn : 3≤f.natDegree) (hA : ContainsAlternating f) :
    ∃g:f.Gal,g≠1 ∧ (MulAction.toPerm g : Perm (f.rootSet ℂ)).support.card=3 := by
  have hcard : Fintype.card (f.rootSet ℂ)=f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hf (IsAlgClosed.splits _)
  obtain ⟨a,b,c,_,_,_,hab,hac,hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2<(univ:Finset (f.rootSet ℂ)).card by
      rw [card_univ,hcard]; omega)
  let τ : Perm (f.rootSet ℂ) := Equiv.swap a b*Equiv.swap a c
  have hτ : τ.IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  obtain ⟨g,hg⟩ := hA hτ.mem_alternatingGroup
  have he : (MulAction.toPerm g : Perm (f.rootSet ℂ))=τ := hg
  refine ⟨g,?_,?_⟩
  · intro hg1
    apply hτ.ne_one
    rw [←he,hg1]
    exact map_one (MulAction.toPermHom f.Gal (f.rootSet ℂ))
  · rw [he]
    exact hτ.card_support

/-- Arbitrarily small fixed reciprocal support, uniformly over all positive
integral parameters. This completes the manuscript's small-support proposition. -/
theorem eventually_exists_smallSupport_all_parameters (c : ℕ) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀s:ℕ,0<s → Irreducible (H n (s:ℚ)) →
      ∃g:(H n (s:ℚ)).Gal,g≠1 ∧
        c*(MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n := by
  filter_upwards [eventually_exists_smallSupport c hc,eventually_cubic_containsAlternating,
    eventually_ge_atTop (3*c)] with n hlarge hsmall hn
  intro s hs hf
  by_cases hsc : (s:ℝ)≤(n:ℝ)^3/(10*Real.log n)
  · obtain ⟨g,hg,hgs⟩ := exists_galois_three_cycle hf.separable
      (by rw [natDegree_H]; omega) (hsmall s hs hsc hf)
    exact ⟨g,hg,by rw [hgs]; omega⟩
  · exact hlarge s hs (lt_of_not_ge hsc) hf

/-- A single degree threshold for the all-parameter small-support result. -/
theorem exists_smallSupport_all_parameters (c : ℕ) (hc : 0<c) :
    ∃N:ℕ,∀n s:ℕ,N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      ∃g:(H n (s:ℚ)).Gal,g≠1 ∧
        c*(MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_smallSupport_all_parameters c hc)
  exact ⟨N,fun n s hn hs hf => hN n hn s hs hf⟩

namespace Primitive

/-- A prime-order power of a nonidentity element has no larger support.
This elementary statement applies to any finite group action. -/
theorem exists_prime_order_support_le {G α : Type*} [Group G] [Finite G]
    [Fintype α] [DecidableEq α] [MulAction G α] {g : G} (hg : g≠1) :
    ∃h:G,∃p:ℕ,p.Prime ∧ orderOf h=p ∧ h≠1 ∧
      (MulAction.toPerm h : Perm α).support.card≤(MulAction.toPerm g : Perm α).support.card := by
  have horder : orderOf g≠1 := fun he => hg (orderOf_eq_one_iff.mp he)
  let p := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime horder
  have hpd : p∣orderOf g := Nat.minFac_dvd _
  let k := orderOf g/p
  have hord : orderOf (g^k)=p := orderOf_pow_orderOf_div (orderOf_pos g).ne' hpd
  have hne : g^k≠1 := by
    intro he
    have ho := orderOf_eq_one_iff.mpr he
    rw [hord] at ho
    exact hp.ne_one ho
  refine ⟨g^k,p,hp,hord,hne,?_⟩
  have hmap : (MulAction.toPerm (g^k) : Perm α)=(MulAction.toPerm g)^k :=
    map_pow (MulAction.toPermHom G α) g k
  rw [hmap]
  exact card_le_card (Perm.support_pow_le _ _)

/-- The proportion of letters fixed by a permutation. -/
def fixedPointRatio {α : Type*} [Fintype α] [DecidableEq α] (τ : Perm α) : ℝ :=
  (letterFixedCount τ:ℝ)/Fintype.card α

/-- Support at most one third gives fixed-point ratio at least two thirds. -/
theorem two_thirds_le_fixedPointRatio {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Perm α) (hn : 0<Fintype.card α)
    (hsupport : 3*τ.support.card≤Fintype.card α) : (2/3:ℝ)≤fixedPointRatio τ := by
  have he := letterFixedCount_add_support τ
  have heR : (letterFixedCount τ:ℝ)+(τ.support.card:ℝ)=Fintype.card α := by exact_mod_cast he
  have hsR : 3*(τ.support.card:ℝ)≤Fintype.card α := by exact_mod_cast hsupport
  unfold fixedPointRatio
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<Fintype.card α)).mpr
  linarith

/-- The strict numerical margin in the Burness--Guralnick application,
including the smallest possible prime order, two. -/
theorem inverse_sqrt_prime_add_one_lt_two_thirds {p : ℕ} (hp : p.Prime) :
    1/Real.sqrt ((p:ℝ)+1)<(2/3:ℝ) := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hs : (3/2:ℝ)<Real.sqrt ((p:ℝ)+1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  apply (div_lt_iff₀ (by linarith : 0<Real.sqrt ((p:ℝ)+1))).mpr
  linarith

end Primitive

/-- Uniform prime-order elements of arbitrarily small relative support. -/
theorem exists_prime_order_smallSupport_all_parameters (c : ℕ) (hc : 0<c) :
    ∃N:ℕ,∀n s:ℕ,N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      ∃g:(H n (s:ℚ)).Gal,∃p:ℕ,p.Prime ∧ orderOf g=p ∧ g≠1 ∧
        c*(MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n := by
  obtain ⟨N,hN⟩ := exists_smallSupport_all_parameters c hc
  refine ⟨N,?_⟩
  intro n s hn hs hf
  obtain ⟨g,hg,hgs⟩ := hN n s hn hs hf
  obtain ⟨h,p,hp,hord,hne,hsupp⟩ := Primitive.exists_prime_order_support_le
    (α:=((H n (s:ℚ)).rootSet ℂ)) hg
  exact ⟨h,p,hp,hord,hne,(Nat.mul_le_mul_left c hsupp).trans hgs⟩

/-- The complete family-specific fixed-point-ratio input to the primitive
classification: an actual root permutation of prime order `p` with ratio
strictly greater than `1/√(p+1)`, uniformly in the parameter. -/
theorem exists_prime_order_large_fixedPointRatio :
    ∃N:ℕ,∀n s:ℕ,N≤n → 0<s → Irreducible (H n (s:ℚ)) →
      ∃g:(H n (s:ℚ)).Gal,∃p:ℕ,p.Prime ∧
        orderOf (MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ))=p ∧
        1/Real.sqrt ((p:ℝ)+1)<
          Primitive.fixedPointRatio (MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)) := by
  obtain ⟨N,hN⟩ := exists_prime_order_smallSupport_all_parameters 3 (by decide)
  refine ⟨max N 1,?_⟩
  intro n s hn hs hf
  obtain ⟨g,p,hp,hord,_,hsupp⟩ := hN n s ((le_max_left ..).trans hn) hs hf
  have hnpos : 0<n := (show 1≤n from (le_max_right ..).trans hn)
  have hcard : Fintype.card ((H n (s:ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),natDegree_H]
  refine ⟨g,p,hp,?_,?_⟩
  · exact (orderOf_injective (Gal.galActionHom (H n (s:ℚ)) ℂ)
      (Gal.galActionHom_injective _ _) g).trans hord
  · apply (Primitive.inverse_sqrt_prime_add_one_lt_two_thirds hp).trans_le
    apply Primitive.two_thirds_le_fixedPointRatio
    · rw [hcard]
      exact hnpos
    · rw [hcard]
      exact hsupp

end Laguerre
