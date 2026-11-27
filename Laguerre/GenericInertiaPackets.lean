import Laguerre.GenericInertiaDenominator
import Laguerre.GenericNodeValuation
import Laguerre.GenericInertiaSimpleRoots
import Laguerre.HeightOnePackets
import Laguerre.Effective

/-!
# Actual root packets for the generic Laguerre polynomial

The roots lie in the integral closure of the parameter ring. Their
nonunit packet at `S=-j` has cardinality exactly `n-j`; ideal inertia
preserves that packet and fixes its complement. The exact slope numerator
is one, so its inertia orbits fill the whole packet.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset IsDedekindDomain MulAction WithZero
open scoped Classical Pointwise

variable (F:Type*) [Field F] [CharZero F]

def genericLaguerrePolynomial (n:ℕ) : (RatFunc F)[X] :=
  H n (algebraMap F[X] (RatFunc F) X)

variable (L:Type*) [Field L] [Algebra (RatFunc F) L]
  [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L]

local instance : IsDedekindDomain (integralClosure F[X] L) :=
  integralClosure.isDedekindDomain F[X] (RatFunc F) L
local instance : IsFractionRing (integralClosure F[X] L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension F[X] (RatFunc F) L _
local instance : Module.Finite F[X] (integralClosure F[X] L) :=
  IsIntegralClosure.finite F[X] (RatFunc F) L _
local instance : Module.IsTorsionFree F[X] (integralClosure F[X] L) := by
  let : Module.IsTorsionFree F[X] L := .trans_faithfulSMul F[X] (RatFunc F) L
  exact IsIntegralClosure.isTorsionFree F[X] L

omit [CharZero F] [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
theorem generic_root_isRoot (n:ℕ) (x:(genericLaguerrePolynomial F n).rootSet L) :
    (H n (algebraMap F[X] L X)).IsRoot (x:L) := by
  have h:=Polynomial.aeval_eq_zero_of_mem_rootSet x.property
  simpa only [Polynomial.IsRoot.def,genericLaguerrePolynomial,←Polynomial.eval_map_algebraMap,map_H,
    ←IsScalarTower.algebraMap_apply F[X] (RatFunc F) L] using h

omit [CharZero F] [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
/-- An actual generic root as an integral element over the parameter
ring, obtained from the defining monic polynomial. -/
def integralGenericLaguerreRoot (n:ℕ) (x:(genericLaguerrePolynomial F n).rootSet L) :
    integralClosure F[X] L :=
  ⟨x,⟨H n (X:F[X]),monic_H _ _,by
    rw [←Polynomial.eval_map,map_H]
    exact (generic_root_isRoot F L n x).eq_zero⟩⟩

omit [CharZero F] [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
theorem integralGenericLaguerreRoot_isRoot (n:ℕ)
    (x:(genericLaguerrePolynomial F n).rootSet L) :
    (H n (algebraMap F[X] (integralClosure F[X] L) X)).IsRoot
      (integralGenericLaguerreRoot F L n x) := by
  apply IsIntegralClosure.algebraMap_injective (integralClosure F[X] L) F[X] L
  rw [←Polynomial.eval_map_apply,map_H,map_zero]
  change (H n (algebraMap F[X] L X)).eval (x:L)=0
  exact (generic_root_isRoot F L n x).eq_zero

def genericRootPacket (n:ℕ) (w:HeightOneSpectrum (integralClosure F[X] L)) :
    Finset ((genericLaguerrePolynomial F n).rootSet L) :=
  univ.filter fun x=>w.valuation L (x:L)<1

theorem mem_genericRootPacket (n:ℕ) (w:HeightOneSpectrum (integralClosure F[X] L))
    (x:(genericLaguerrePolynomial F n).rootSet L) :
    x∈genericRootPacket F L n w↔integralGenericLaguerreRoot F L n x∈w.asIdeal := by
  simp only [genericRootPacket,mem_filter,mem_univ,true_and]
  exact w.valuation_lt_one_iff_mem (integralGenericLaguerreRoot F L n x)

/-- The actual generic packet has the full Newton width. -/
theorem genericRootPacket_card {n j:ℕ} (hj:j<n)
    (hsplit:((genericLaguerrePolynomial F n).map (algebraMap (RatFunc F) L)).Splits)
    (w:HeightOneSpectrum (integralClosure F[X] L))
    [w.asIdeal.LiesOver (Newton.parameterNodePrime F j).asIdeal] :
    (genericRootPacket F L n w).card=n-j := by
  let a:ℤᵐ⁰:=WithZero.exp (-(w.asIdeal.ramificationIdx F[X]:ℤ))
  have hr:0<w.asIdeal.ramificationIdx F[X]:=Ideal.ramificationIdx_pos _ _
  have ha:a<1:=by
    change WithZero.exp (-(w.asIdeal.ramificationIdx F[X]:ℤ))<1
    simpa only [WithZero.exp_zero] using WithZero.exp_lt_exp.mpr
      (neg_neg_of_pos (by exact_mod_cast hr):( -(w.asIdeal.ramificationIdx F[X]:ℤ))<0)
  apply Newton.valuation_packet_card (fun x:(genericLaguerrePolynomial F n).rootSet L=>
    w.valuation L (x:L)) WithZero.exp_pos ha.ne
  · intro x
    exact w.valuation_le_one (integralGenericLaguerreRoot F L n x)
  · change (∏x:((genericLaguerrePolynomial F n).aroots L).toFinset,w.valuation L (x:L))=a
    rw [Finset.prod_coe_sort]
    have hsep:(H n (algebraMap F[X] L X)).Separable:=by
      have h:=(Effective.generic_irreducible (K:=F) (by omega:0<n)).separable.map
        (f:=algebraMap (RatFunc F) L)
      simpa only [map_H,←IsScalarTower.algebraMap_apply F[X] (RatFunc F) L] using h
    have hsplit':(H n (algebraMap F[X] L X)).Splits:=by
      simpa only [genericLaguerrePolynomial,map_H,
        ←IsScalarTower.algebraMap_apply F[X] (RatFunc F) L] using hsplit
    simp only [Polynomial.aroots_def,genericLaguerrePolynomial,map_H,
      ←IsScalarTower.algebraMap_apply F[X] (RatFunc F) L]
    rw [Newton.prod_roots_valuation (w.valuation L) hsep hsplit' (monic_H _ _)]
    simpa only [if_pos (Nat.sub_pos_of_lt hj)] using
      Newton.generic_node_coefficient_valuation F hj w 0 (Nat.zero_le n)
  · intro x hx
    exact Newton.generic_node_root_slope F hj w (generic_root_isRoot F L n x) hx

omit [CharZero F] [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L] in
theorem integralGenericLaguerreRoot_smul (n:ℕ) (g:Gal(L/RatFunc F))
    (x:(genericLaguerrePolynomial F n).rootSet L) :
    integralGenericLaguerreRoot F L n (g • x)=g • integralGenericLaguerreRoot F L n x := by
  apply Subtype.val_injective
  rfl

/-- Actual inertia preserves the packet, directly from its defining
congruence on integral elements. -/
theorem generic_inertia_preserves_packet (n:ℕ)
    (w:HeightOneSpectrum (integralClosure F[X] L))
    (g:w.asIdeal.inertia Gal(L/RatFunc F))
    (x:(genericLaguerrePolynomial F n).rootSet L) (hx:x∈genericRootPacket F L n w) :
    g • x∈genericRootPacket F L n w := by
  rw [mem_genericRootPacket] at hx ⊢
  change integralGenericLaguerreRoot F L n ((g:Gal(L/RatFunc F)) • x)∈w.asIdeal
  rw [integralGenericLaguerreRoot_smul]
  have h:=w.asIdeal.add_mem (g.property (integralGenericLaguerreRoot F L n x)) hx
  simpa only [sub_add_cancel] using h

/-- Actual generic inertia fixes every root outside its zero packet. -/
theorem generic_inertia_fixes_outside_packet (n:ℕ)
    (w:HeightOneSpectrum (integralClosure F[X] L))
    (x:(genericLaguerrePolynomial F n).rootSet L) (hx:x∉genericRootPacket F L n w)
    (g:w.asIdeal.inertia Gal(L/RatFunc F)) : g • x=x := by
  let B:=integralClosure F[X] L
  let : Algebra F (B⧸w.asIdeal):=
    ((Ideal.Quotient.mk w.asIdeal).comp
      ((algebraMap F[X] B).comp (Polynomial.C:F→+*F[X]))).toAlgebra
  have : CharZero (B⧸w.asIdeal):=Algebra.charZero_of_charZero F _
  have hunit:integralGenericLaguerreRoot F L n x∉w.asIdeal:=
    (mem_genericRootPacket F L n w x).not.mp hx
  have hfix:=generic_inertia_fixes_laguerre_unit_root w.asIdeal
    (integralGenericLaguerreRoot_isRoot F L n x) hunit
    (g:Gal(L/RatFunc F)) g.property (smul_algebraMap (g:Gal(L/RatFunc F)) X)
  apply Subtype.val_injective
  exact congrArg (fun z:integralClosure F[X] L=>(z:L)) hfix

/-- Because the generic slope numerator is one, every packet is a
single orbit of the actual inertia subgroup. -/
theorem generic_inertia_transitive_packet {n j:ℕ} (hj:j<n)
    (hsplit:((genericLaguerrePolynomial F n).map (algebraMap (RatFunc F) L)).Splits)
    (w:HeightOneSpectrum (integralClosure F[X] L))
    [w.asIdeal.LiesOver (Newton.parameterNodePrime F j).asIdeal]
    (x y:(genericLaguerrePolynomial F n).rootSet L)
    (hx:x∈genericRootPacket F L n w) (hy:y∈genericRootPacket F L n w) :
    ∃g:w.asIdeal.inertia Gal(L/RatFunc F),g • x=y := by
  let I:=w.asIdeal.inertia Gal(L/RatFunc F)
  have hval:∀z∈MulAction.orbit I (x:L),(w.valuation L z)^(n-j)=
      WithZero.exp (-((1*w.asIdeal.ramificationIdx F[X]:ℕ):ℤ)):=by
    rintro z ⟨g,rfl⟩
    have hmem:=generic_inertia_preserves_packet F L n w g x hx
    have hsmall:w.valuation L ((g • x:(genericLaguerrePolynomial F n).rootSet L):L)<1:=
      (mem_filter.mp hmem).2
    simpa only [one_mul,Polynomial.rootSet.coe_smul] using Newton.generic_node_root_slope F hj w
      (generic_root_isRoot F L n (g • x)) hsmall
  have hdiv:=generic_inertia_orbit_denominator F L w (x:L) (n-j) 1 hval
  have hcardeq:(MulAction.orbit I x).ncard=(MulAction.orbit I (x:L)).ncard:=by
    apply orbit_ncard_eq_of_injective_equivariant Subtype.val Subtype.val_injective
    intro g z
    rfl
  rw [one_mul,←hcardeq] at hdiv
  have hle:n-j≤(MulAction.orbit I x).ncard:=Nat.le_of_dvd
    ((Set.ncard_pos (Finite.finite_mulAction_orbit x)).mpr (MulAction.nonempty_orbit x)) hdiv
  have hsub:MulAction.orbit I x⊆(genericRootPacket F L n w:Set _) := by
    rintro z ⟨g,rfl⟩
    exact generic_inertia_preserves_packet F L n w g x hx
  have heq:MulAction.orbit I x=(genericRootPacket F L n w:Set _) :=
    Set.eq_of_subset_of_ncard_le hsub (by
      simpa only [Set.ncard_coe_finset,genericRootPacket_card F L hj hsplit w] using hle)
  have hymem:y∈MulAction.orbit I x:=by rw [heq]; exact hy
  exact hymem

/-- Choose an actual prime above any generic integer node. Its inertia
acts transitively on a packet of exactly the required width and fixes
every other root. All prime and integral-closure choices are internal. -/
theorem exists_generic_inertia_packet {n j:ℕ} (hj:j<n)
    (hsplit:((genericLaguerrePolynomial F n).map (algebraMap (RatFunc F) L)).Splits) :
    ∃I:Subgroup Gal(L/RatFunc F),∃C:Finset ((genericLaguerrePolynomial F n).rootSet L),
      C.card=n-j ∧
      (∀x∉C,∀g∈I,g • x=x) ∧
      (∀x∈C,∀y∈C,∃g∈I,g • x=y) := by
  let p:=Newton.parameterNodePrime F j
  have : p.asIdeal.IsMaximal:=p.isMaximal
  obtain ⟨Q,hQ,hQp⟩:=Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S:=integralClosure F[X] L) p.asIdeal
  let _:=hQ
  let _:=hQp
  let w:HeightOneSpectrum (integralClosure F[X] L):=
    ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩
  have : w.asIdeal.LiesOver (Newton.parameterNodePrime F j).asIdeal:=hQp
  refine ⟨w.asIdeal.inertia Gal(L/RatFunc F),genericRootPacket F L n w,
    genericRootPacket_card F L hj hsplit w,?_,?_⟩
  · intro x hx g hg
    exact generic_inertia_fixes_outside_packet F L n w x hx ⟨g,hg⟩
  · intro x hx y hy
    obtain ⟨g,hg⟩:=generic_inertia_transitive_packet F L hj hsplit w x y hx hy
    exact ⟨g,g.property,hg⟩

omit [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] in
/-- Generic irreducibility gives transitivity for the automorphism group
of any finite Galois splitting extension, with its actual root action. -/
theorem generic_galois_pretransitive {n:ℕ} (hn:0<n)
    (hsplit:((genericLaguerrePolynomial F n).map (algebraMap (RatFunc F) L)).Splits) :
    IsPretransitive Gal(L/RatFunc F) ((genericLaguerrePolynomial F n).rootSet L) := by
  let f:=genericLaguerrePolynomial F n
  let : Fact ((f.map (algebraMap (RatFunc F) L)).Splits):=⟨hsplit⟩
  have hf:Irreducible f:=Effective.generic_irreducible hn
  have ht:=Polynomial.Gal.galAction_isPretransitive f L hf
  refine ⟨fun x y=>?_⟩
  obtain ⟨g,hg⟩:=ht.exists_smul_eq x y
  obtain ⟨σ,hσ⟩:=Polynomial.Gal.restrict_surjective f L g
  refine ⟨σ,?_⟩
  apply Subtype.val_injective
  change σ (x:L)=(y:L)
  rw [←Polynomial.Gal.restrict_smul (p:=f) σ x,hσ]
  exact congrArg Subtype.val hg

end Laguerre
