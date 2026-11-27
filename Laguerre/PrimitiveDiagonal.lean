import Laguerre.PrimitiveCommutatorSupport
import Laguerre.PrimitiveSimpleFactors
import Laguerre.PrimitivePrimeOrder
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Diagonal actions and their elementary support obstruction

The diagonal configuration is stated literally: a normal subgroup is a
direct product of simple groups, and the stabilizer of a point projects
onto every factor. Faithfulness and transitivity imply that each factor
acts semiregularly. Two commutators then show that every nonidentity
element moves at least a quarter of all points. The actual Laguerre
small-support theorem excludes this configuration uniformly.

No classification of primitive or finite simple groups is assumed here.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical commutatorElement

section Product
variable {I : Type*} {T : I → Type*} [∀ i, Group (T i)]

/-- Conjugation in a direct product acts on one supported coordinate. -/
theorem conjugate_mulSingle (g : ∀ i, T i) (i : I) (t : T i) :
    g * Pi.mulSingle i t * g⁻¹ = Pi.mulSingle i (g i * t * (g i)⁻¹) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.mulSingle_eq_of_ne h]

/-- A commutator with one supported coordinate stays in that coordinate. -/
theorem commutator_mulSingle (g : ∀ i, T i) (i : I) (t : T i) :
    ⁅g, Pi.mulSingle i t⁆ = Pi.mulSingle i ⁅g i, t⁆ := by
  ext j
  by_cases h : j = i
  · subst j; simp [commutatorElement_def]
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne h]

/-- A normal subgroup of a faithful transitive permutation group that
fixes one point is trivial. -/
theorem normal_eq_bot_of_le_stabilizer {A X : Type*} [Group A] [MulAction A X]
    [FaithfulSMul A X] [IsPretransitive A X]
    (K : Subgroup A) [K.Normal] (x : X) (hK : K ≤ stabilizer A x) : K = ⊥ := by
  apply le_bot_iff.mp
  intro k hk
  rw [Subgroup.mem_bot]
  apply MulAction.toPerm_injective (β := X)
  apply Equiv.ext
  intro y
  obtain ⟨g, rfl⟩ := exists_smul_eq A x y
  have hmem : g⁻¹ * k * g ∈ K := by
    simpa using (show K.Normal from inferInstance).conj_mem k hk g⁻¹
  have hfix : (g⁻¹ * k * g) • x = x := hK hmem
  change k • (g • x) = (1 : A) • (g • x)
  rw [one_smul]
  calc
    k • (g • x) = g • ((g⁻¹ * k * g) • x) := by simp [mul_smul]
    _ = g • x := congrArg (fun z : X => g • z) hfix

variable {X : Type*} [MulAction (∀ i, T i) X]
    [FaithfulSMul (∀ i, T i) X] [IsPretransitive (∀ i, T i) X]

/-- If the point stabilizer projects onto a simple factor, its
intersection with that factor is trivial. -/
theorem single_stabilizer_eq_bot_of_full_projection (x : X) (i : I)
    [IsSimpleGroup (T i)]
    (hfull : ∀ t : T i, ∃ g : ∀ i, T i, g • x = x ∧ g i = t) :
    (stabilizer (∀ i, T i) x).comap (MonoidHom.mulSingle T i) = ⊥ := by
  let K := (stabilizer (∀ i, T i) x).comap (MonoidHom.mulSingle T i)
  have hKn : K.Normal := by
    constructor
    intro t ht a
    obtain ⟨g, hg, hgi⟩ := hfull a
    change Pi.mulSingle i (a * t * a⁻¹) • x = x
    rw [← hgi, ← conjugate_mulSingle]
    have ht' : Pi.mulSingle i t • x = x := ht
    have hgi' : g⁻¹ • x = x := by
      calc
        g⁻¹ • x = g⁻¹ • (g • x) := congrArg (fun z : X => g⁻¹ • z) hg.symm
        _ = x := inv_smul_smul g x
    simp only [mul_smul, hgi', ht', hg]
  rcases hKn.eq_bot_or_eq_top with hbot | htop
  · exact hbot
  let S := (MonoidHom.mulSingle T i).range
  have hSn : S.Normal := by
    constructor
    rintro _ ⟨t, rfl⟩ g
    exact ⟨g i * t * (g i)⁻¹, (conjugate_mulSingle g i t).symm⟩
  let : S.Normal := hSn
  have hle : S ≤ stabilizer (∀ i, T i) x := by
    rintro _ ⟨t, rfl⟩
    exact (show t ∈ K from htop ▸ Subgroup.mem_top t)
  have hSbot := normal_eq_bot_of_le_stabilizer S x hle
  obtain ⟨t, ht⟩ := exists_ne (1 : T i)
  have hs : Pi.mulSingle i t ∈ S := ⟨t, rfl⟩
  rw [hSbot, Subgroup.mem_bot] at hs
  have := congrFun hs i
  simp only [Pi.mulSingle_eq_same, Pi.one_apply] at this
  exact (ht this).elim

/-- Trivial intersection at one point extends to semiregularity because
the factor is normal in the transitive direct product. -/
theorem mulSingle_smul_ne_of_full_projection (x : X) (i : I)
    [IsSimpleGroup (T i)]
    (hfull : ∀ t : T i, ∃ g : ∀ i, T i, g • x = x ∧ g i = t)
    {t : T i} (ht : t ≠ 1) (y : X) : Pi.mulSingle i t • y ≠ y := by
  intro hfix
  obtain ⟨g, rfl⟩ := exists_smul_eq (∀ i, T i) x y
  have hconj : (g⁻¹ * Pi.mulSingle i t * g) • x = x := by
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z : X => g⁻¹ • z) hfix
  have he : g⁻¹ * Pi.mulSingle i t * g =
      Pi.mulSingle i ((g i)⁻¹ * t * g i) := by
    simpa using conjugate_mulSingle g⁻¹ i t
  rw [he] at hconj
  have hm : (g i)⁻¹ * t * g i ∈
      (stabilizer (∀ i, T i) x).comap (MonoidHom.mulSingle T i) := hconj
  rw [single_stabilizer_eq_bot_of_full_projection x i hfull, Subgroup.mem_bot] at hm
  have h := congrArg (fun z : T i => g i * z * (g i)⁻¹) hm
  simp only [mul_assoc, mul_inv_cancel_left, mul_one,
    mul_inv_cancel] at h
  exact ht h

/-- In a faithful transitive direct-product action with full stabilizer
projections, trivial center forces nonidentity elements to move at least
half of all points. -/
theorem half_support_of_full_stabilizer_projections
    [Fintype X] [DecidableEq X] [∀ i, IsSimpleGroup (T i)] (x : X)
    (hfull : ∀ i (t : T i), ∃ g : ∀ i, T i, g • x = x ∧ g i = t)
    (hcenter : ∀ g : ∀ i, T i, g ≠ 1 → ∃ h : ∀ i, T i, ⁅g, h⁆ ≠ 1)
    {g : ∀ i, T i} (hg : g ≠ 1) :
    Fintype.card X ≤ 2 * (toPerm g : Perm X).support.card := by
  obtain ⟨h, hcomm⟩ := hcenter g hg
  have hex : ∃ i, ⁅g i, h i⁆ ≠ 1 := by
    by_contra! h
    apply hcomm
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  have hsupp : (toPerm ⁅g, Pi.mulSingle i (h i)⁆ : Perm X).support = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true, Perm.mem_support]
    change ⁅g, Pi.mulSingle i (h i)⁆ • y ≠ y
    rw [commutator_mulSingle]
    exact mulSingle_smul_ne_of_full_projection x i (hfull i) hi y
  have hb := card_support_action_commutator_le_twice (X := X) g (Pi.mulSingle i (h i))
  rwa [hsupp, Finset.card_univ] at hb

end Product

/-- A literal diagonal configuration: a nontrivial normal subgroup is a
product of simple groups, and one point stabilizer projects onto every
factor. The factors are represented by subgroup types only to keep all
data in the same universe; the supplied isomorphism determines the
actual coordinate embeddings. -/
structure DiagonalActionModel (G X : Type*) [Group G] [MulAction G X] where
  normalSubgroup : Subgroup G
  normal : normalSubgroup.Normal
  nontrivial : normalSubgroup ≠ ⊥
  rank : ℕ
  factor : Fin rank → Subgroup G
  simple : ∀ i, IsSimpleGroup (factor i)
  coordinates : ((i : Fin rank) → factor i) ≃* normalSubgroup
  point : X
  fullProjection : ∀ i (t : factor i), ∃ g : normalSubgroup,
    (g : G) • point = point ∧ coordinates.symm g i = t

section Model
variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    [Fintype X] [DecidableEq X] [IsPreprimitive G X]

/-- Elements of the normal subgroup in a diagonal model have support at
least half the degree when its centralizer is trivial. -/
theorem DiagonalActionModel.half_support (M : DiagonalActionModel G X)
    (hC : Subgroup.centralizer (M.normalSubgroup : Set G) = ⊥)
    {g : G} (hgN : g ∈ M.normalSubgroup) (hg : g ≠ 1) :
    Fintype.card X ≤ 2 * (toPerm g : Perm X).support.card := by
  let N := M.normalSubgroup
  let A := (i : Fin M.rank) → M.factor i
  let e : A ≃* N := M.coordinates
  let φ : A →* G := N.subtype.comp e.toMonoidHom
  let : N.Normal := M.normal
  let : MulAction A X := MulAction.compHom X φ
  let : FaithfulSMul A X := ⟨fun {a b} h => e.injective (Subtype.ext
    (eq_of_smul_eq_smul (show ∀ x : X, (φ a) • x = (φ b) • x from h)))⟩
  let : IsPretransitive N X := isPretransitive_of_normal_ne_bot
    MulAction.toPerm_injective M.nontrivial
  let : IsPretransitive A X := ⟨fun x y => by
    obtain ⟨n, hn⟩ := exists_smul_eq N x y
    change (n : G) • x = y at hn
    exact ⟨e.symm n, by change (e (e.symm n) : G) • x = y; simpa using hn⟩⟩
  let : ∀ i, IsSimpleGroup (M.factor i) := M.simple
  have hfull : ∀ i (t : M.factor i), ∃ a : A, a • M.point = M.point ∧ a i = t := by
    intro i t
    obtain ⟨n, hn, hni⟩ := M.fullProjection i t
    exact ⟨e.symm n, by change (e (e.symm n) : G) • M.point = M.point; simpa using hn, hni⟩
  have hcenter : ∀ a : A, a ≠ 1 → ∃ b : A, ⁅a, b⁆ ≠ 1 := by
    intro a ha
    have haG : φ a ≠ 1 := by
      intro he
      apply ha
      apply e.injective
      apply Subtype.ext
      change (e a : G) = 1 at he
      simpa only [map_one, Subgroup.coe_one] using he
    obtain ⟨b, hb, hcomm⟩ := exists_nontrivial_commutator_of_centralizer_eq_bot hC haG
    refine ⟨e.symm ⟨b, hb⟩, ?_⟩
    intro he
    apply hcomm
    have hh := congrArg φ he
    simpa [φ] using hh
  have hgne : e.symm ⟨g, hgN⟩ ≠ 1 := by
    intro he
    have hh := congrArg (fun a : A => (e a : G)) he
    simp only [MulEquiv.apply_symm_apply, map_one, Subgroup.coe_one] at hh
    exact hg hh
  have hb := half_support_of_full_stabilizer_projections M.point hfull hcenter hgne
  have he : (toPerm (e.symm ⟨g, hgN⟩) : Perm X) = toPerm g := by
    ext x
    change (e (e.symm ⟨g, hgN⟩) : G) • x = g • x
    simp
  rwa [he] at hb

/-- In a primitive action without regular normal subgroups, a diagonal
model forces every nonidentity element to move at least a quarter of the
points. -/
theorem DiagonalActionModel.quarter_support (M : DiagonalActionModel G X)
    (hregular : ∀ R : Subgroup G, R.Normal → ¬ IsRegularSubgroup (X := X) R)
    {g : G} (hg : g ≠ 1) :
    Fintype.card X ≤ 4 * (toPerm g : Perm X).support.card := by
  let : M.normalSubgroup.Normal := M.normal
  have hC := centralizer_eq_bot_of_no_regular_normal hregular M.nontrivial
  exact support_bound_of_normal_centralizer_eq_bot hC 2 (Fintype.card X)
    (fun _ hgN hg => M.half_support hC hgN hg) hg

end Model

end Laguerre.Primitive
