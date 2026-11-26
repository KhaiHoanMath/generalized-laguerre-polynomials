import Laguerre.Uniformity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Transport of the actual Galois root action

Changing the splitting field, multiplying a polynomial by a nonzero
rational constant, and replacing `X` by `-X` preserve alternating-group
containment.  The proofs transport permutations of the actual root sets;
they do not replace the Galois action by an unrelated abstract group.
-/

noncomputable section
namespace Laguerre
open Polynomial Equiv
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Equivariant lifts transport alternating containment across a bijection
of finite permutation domains. -/
theorem alternating_le_transport {α β G J : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Group G] [Group J]
    (e : α ≃ β) (ρ : G →* Perm α) (τ : J →* Perm β)
    (hρ : alternatingGroup α ≤ ρ.range)
    (hlift : ∀ g : G, ∃ j : J, ∀ x : α, e (ρ g x)=τ j (e x)) :
    alternatingGroup β ≤ τ.range := by
  intro σ hσ
  have he : e.symm.permCongr σ ∈ alternatingGroup α := by
    simpa only [Perm.mem_alternatingGroup,Perm.sign_permCongr] using hσ
  obtain ⟨g,hg⟩ := hρ he
  obtain ⟨j,hj⟩ := hlift g
  refine ⟨j,Equiv.ext (fun y => ?_)⟩
  have h := hj (e.symm y)
  rw [hg] at h
  simpa only [Equiv.permCongr_apply,Equiv.apply_symm_apply,Equiv.symm_symm] using h.symm

/-- Alternating containment is independent of the field in which the
splitting roots are realized. -/
theorem containsAlternating_iff_over (p : ℚ[X]) (K : Type*) [Field K] [Algebra ℚ K]
    [Fact ((p.map (algebraMap ℚ K)).Splits)] :
    ContainsAlternating p ↔
      alternatingGroup (p.rootSet K) ≤ (Gal.galActionHom p K).range := by
  let e : p.rootSet ℂ ≃ p.rootSet K :=
    (Gal.rootsEquivRoots p ℂ).symm.trans (Gal.rootsEquivRoots p K)
  have he (g : p.Gal) (x : p.rootSet ℂ) :
      e (Gal.galActionHom p ℂ g x)=Gal.galActionHom p K g (e x) := by
    change e (g • x)=g • e x
    simp [e,Gal.smul_def]
  constructor
  · intro hp
    exact alternating_le_transport e _ _ hp (fun g => ⟨g,he g⟩)
  · intro hp
    apply alternating_le_transport e.symm _ _ hp
    intro g
    refine ⟨g,fun x => ?_⟩
    have h := congrArg e.symm (he g (e.symm x))
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using h.symm

/-- In a common normal splitting extension, an equivariant root bijection
transports containment for the actual polynomial Galois groups. -/
theorem containsAlternating_of_rootEquiv {p q : ℚ[X]} {K : Type*}
    [Field K] [Algebra ℚ K] [Normal ℚ K]
    [Fact ((p.map (algebraMap ℚ K)).Splits)]
    [Fact ((q.map (algebraMap ℚ K)).Splits)]
    (e : p.rootSet K ≃ q.rootSet K)
    (he : ∀ γ : K ≃ₐ[ℚ] K, ∀ x : p.rootSet K,
      e (Gal.galActionHom p K (Gal.restrict p K γ) x)=
        Gal.galActionHom q K (Gal.restrict q K γ) (e x))
    (hp : ContainsAlternating p) : ContainsAlternating q := by
  apply (containsAlternating_iff_over q K).mpr
  apply alternating_le_transport e _ _ ((containsAlternating_iff_over p K).mp hp)
  intro g
  obtain ⟨γ,hγ⟩ := Gal.restrict_surjective p K g
  refine ⟨Gal.restrict q K γ,fun x => ?_⟩
  simpa only [hγ] using he γ x

/-- A nonzero scalar does not change the Galois permutation group. -/
theorem containsAlternating_C_mul {p : ℚ[X]} {c : ℚ} (hc : c≠0)
    (hp : ContainsAlternating p) : ContainsAlternating (C c*p) := by
  let K := AlgebraicClosure ℚ
  let : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
  let : Normal ℚ K := IsAlgClosure.normal ℚ K
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact (((C c*p).map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hset : p.rootSet K=(C c*p).rootSet K := by
    ext x
    simp [Polynomial.mem_rootSet,hc]
  let e : p.rootSet K ≃ (C c*p).rootSet K := Equiv.setCongr hset
  apply containsAlternating_of_rootEquiv e ?_ hp
  intro γ x
  apply Subtype.ext
  change (Gal.galActionHom p K (Gal.restrict p K γ) x).val =
    (Gal.galActionHom (C c*p) K (Gal.restrict (C c*p) K γ) (e x)).val
  rw [Gal.galActionHom_restrict,Gal.galActionHom_restrict]
  rfl

/-- Negation identifies the roots of `p` with the roots of `p(-X)`. -/
def negRootEquiv (p : ℚ[X]) (K : Type*) [Field K] [Algebra ℚ K] :
    p.rootSet K ≃ (p.comp (-X)).rootSet K where
  toFun x := ⟨-x,by
    have hx := Polynomial.mem_rootSet.mp x.property
    apply Polynomial.mem_rootSet.mpr
    constructor
    · exact fun h => hx.1 (Polynomial.comp_neg_X_eq_zero_iff.mp h)
    · simpa only [aeval_comp,map_neg,aeval_X,neg_neg] using hx.2⟩
  invFun x := ⟨-x,by
    have hx := Polynomial.mem_rootSet.mp x.property
    apply Polynomial.mem_rootSet.mpr
    constructor
    · intro h; exact hx.1 (by simp [h])
    · simpa only [aeval_comp,map_neg,aeval_X] using hx.2⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- Replacing `X` by `-X` preserves alternating containment in the actual
Galois action. -/
theorem containsAlternating_comp_neg_X {p : ℚ[X]}
    (hp : ContainsAlternating p) : ContainsAlternating (p.comp (-X)) := by
  let K := AlgebraicClosure ℚ
  let : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
  let : Normal ℚ K := IsAlgClosure.normal ℚ K
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact (((p.comp (-X)).map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  apply containsAlternating_of_rootEquiv (negRootEquiv p K) ?_ hp
  intro γ x
  apply Subtype.ext
  change -(Gal.galActionHom p K (Gal.restrict p K γ) x).val =
    (Gal.galActionHom (p.comp (-X)) K (Gal.restrict (p.comp (-X)) K γ)
      (negRootEquiv p K x)).val
  rw [Gal.galActionHom_restrict,Gal.galActionHom_restrict]
  exact (map_neg γ x.val).symm

end Laguerre
