/-
Elementary source proofs from AxiomMath/CFSG and
mahdi-jfri/MarotiOrdersOfPrimitiveGroups.
Released under Apache 2.0 license as described in third_party notices.

Adapted from AxiomMath/CFSG, commit
965a0775e82217494217503621b843e1b0e1e337,
CFSG/Holt/General/AltRecPrimitiveONanScott.lean, and
mahdi-jfri/MarotiOrdersOfPrimitiveGroups, commit
631aba5d4bdd9bbbbdc6659fd404f0263ab64c76,
Maroti/Reduction/Socle.lean.
Only the elementary factor-coordinate arguments are included; no CFSG
classification theorem or unproved external declaration is imported.
-/
import Laguerre.PrimitiveSocleStructure

/-!
# Conjugation coordinates for the nonabelian socle

Conjugation permutes the simple factors of a finite minimal normal
subgroup. Since that subgroup is transitive in a primitive action, a
point stabilizer is transitive on the factors. Consequently, its factor
projections are either all full or all proper.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv MulAction
open scoped Classical
variable {G : Type*} [Group G]

structure SocleFactors (N : Subgroup G) where
  r : ℕ
  S : Fin r → Subgroup G
  one_le : 1 ≤ r
  le : ∀ i, S i ≤ N
  isSimpleGroup : ∀ i, IsSimpleGroup (S i)
  not_commute : ∀ i, ∃ a ∈ S i, ∃ b ∈ S i, a * b ≠ b * a
  normal : ∀ i, ((S i).subgroupOf N).Normal
  conj : ∀ i j, ∃ g : G, S j = (S i).map (MulAut.conj g).toMonoidHom
  e : ((i : Fin r) → S i) ≃* N
  e_single : ∀ (i : Fin r) (x : (j : Fin r) → S j), (∀ j, j ≠ i → x j = 1) → (e x : G) = x i

namespace SocleFactors

variable {N : Subgroup G} (F : SocleFactors N)

noncomputable def proj (i : Fin F.r) : N →* F.S i :=
  (Pi.evalMonoidHom (fun j => F.S j) i).comp F.e.symm.toMonoidHom

theorem proj_apply (i : Fin F.r) (m : N) : F.proj i m = F.e.symm m i := rfl

theorem e_mulSingle (i : Fin F.r) (t : F.S i) : (F.e (Pi.mulSingle i t) : G) = t := by
  rw [F.e_single i _ fun _ hj => by rw [Pi.mulSingle_eq_of_ne hj], Pi.mulSingle_eq_same]

theorem e_symm_of_mem {i : Fin F.r} {t : G} (ht : t ∈ F.S i) :
    F.e.symm ⟨t, F.le i ht⟩ = Pi.mulSingle i ⟨t, ht⟩ := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (F.e_mulSingle i ⟨t, ht⟩).symm

theorem proj_of_mem {i : Fin F.r} {t : G} (ht : t ∈ F.S i) :
    (F.proj i ⟨t, F.le i ht⟩ : G) = t := by
  rw [proj_apply, F.e_symm_of_mem ht, Pi.mulSingle_eq_same]

theorem proj_of_mem_of_ne {i j : Fin F.r} (hij : j ≠ i) {t : G} (ht : t ∈ F.S i) :
    F.proj j ⟨t, F.le i ht⟩ = 1 := by
  rw [proj_apply, F.e_symm_of_mem ht, Pi.mulSingle_eq_of_ne hij]

theorem conj_eq (m : N) {i : Fin F.r} {t : G} (ht : t ∈ F.S i) :
    (m : G) * t * (m : G)⁻¹ = (F.proj i m : G) * t * (F.proj i m : G)⁻¹ := by
  obtain ⟨y, rfl⟩ := F.e.surjective m
  have key : y * Pi.mulSingle i ⟨t, ht⟩ * y⁻¹ = Pi.mulSingle i (y i * ⟨t, ht⟩ * (y i)⁻¹) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  have h1 : ((F.e y : N) : G) * t * ((F.e y : N) : G)⁻¹ =
      (F.e (Pi.mulSingle i (y i * ⟨t, ht⟩ * (y i)⁻¹)) : G) := by
    rw [← key, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      F.e_mulSingle]
  rw [h1, F.e_mulSingle, proj_apply, MulEquiv.symm_apply_apply]
  simp

theorem commute_of_ne {i j : Fin F.r} (hij : i ≠ j) {a b : G} (ha : a ∈ F.S i)
    (hb : b ∈ F.S j) : Commute a b := by
  have h := F.conj_eq ⟨b, F.le j hb⟩ ha
  rw [F.proj_of_mem_of_ne hij hb] at h
  simp only [OneMemClass.coe_one, one_mul, inv_one, mul_one] at h
  show a * b = b * a
  calc a * b = (b * a * b⁻¹) * b := by rw [h]
    _ = b * a := by group

theorem eq_one_of_forall_proj_eq_one {m : N} (h : ∀ i, F.proj i m = 1) : m = 1 := by
  have h1 : F.e.symm m = 1 := funext h
  rw [MulEquiv.symm_apply_eq, map_one] at h1
  exact h1

theorem conj_mem (m : N) {i : Fin F.r} {t : G} (ht : t ∈ F.S i) :
    (m : G) * t * (m : G)⁻¹ ∈ F.S i := by
  rw [F.conj_eq m ht]
  exact mul_mem (mul_mem (F.proj i m).2 ht) (inv_mem (F.proj i m).2)

theorem eq_one_of_forall_commute {i : Fin F.r} {u : G} (hu : u ∈ F.S i)
    (h : ∀ t ∈ F.S i, Commute u t) : u = 1 := by
  have := F.isSimpleGroup i
  rcases (inferInstance : (Subgroup.center (F.S i)).Normal).eq_bot_or_eq_top with hc | hc
  · have hmem : (⟨u, hu⟩ : F.S i) ∈ Subgroup.center (F.S i) :=
      Subgroup.mem_center_iff.mpr fun g => Subtype.ext (h g g.2).eq.symm
    rw [hc] at hmem
    exact congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := F.not_commute i
    have hmem : (⟨b, hb⟩ : F.S i) ∈ Subgroup.center (F.S i) := hc ▸ Subgroup.mem_top _
    exact hab (congrArg Subtype.val (Subgroup.mem_center_iff.mp hmem ⟨a, ha⟩))

theorem proj_eq_one_of_commute {i : Fin F.r} (m : N) (h : ∀ t ∈ F.S i, Commute (m : G) t) :
    F.proj i m = 1 := by
  apply Subtype.ext
  apply F.eq_one_of_forall_commute (F.proj i m).2
  intro t ht
  have h1 := F.conj_eq m ht
  have h2 : (m : G) * t * (m : G)⁻¹ = t := by rw [(h t ht).eq]; group
  rw [h2] at h1
  show _ = _
  calc (F.proj i m : G) * t
      = ((F.proj i m : G) * t * (F.proj i m : G)⁻¹) * (F.proj i m : G) := by group
    _ = t * (F.proj i m) := by rw [← h1]

theorem commute_of_proj_eq_one {i : Fin F.r} {m : N} (h : F.proj i m = 1) {t : G}
    (ht : t ∈ F.S i) : Commute (m : G) t := by
  have h1 := F.conj_eq m ht
  rw [h] at h1
  simp only [OneMemClass.coe_one, one_mul, inv_one, mul_one] at h1
  show _ = _
  calc (m : G) * t = ((m : G) * t * (m : G)⁻¹) * m := by group
    _ = t * m := by rw [h1]

theorem eq_one_of_forall_commute_factors {m : N} (h : ∀ i, ∀ t ∈ F.S i, Commute (m : G) t) :
    m = 1 :=
  F.eq_one_of_forall_proj_eq_one fun i => F.proj_eq_one_of_commute m (h i)

theorem le_of_inf_ne_bot {A : Subgroup G} (hA : ∀ n ∈ N, ∀ a ∈ A, n * a * n⁻¹ ∈ A)
    {i : Fin F.r} (h : A ⊓ F.S i ≠ ⊥) : F.S i ≤ A := by
  have := F.isSimpleGroup i
  have hn : ((A ⊓ F.S i).subgroupOf (F.S i)).Normal := ⟨fun x hx t => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact Subgroup.mem_inf.mpr
      ⟨hA t (F.le i t.2) x hx.1, mul_mem (mul_mem t.2 hx.2) (inv_mem t.2)⟩⟩
  rcases hn.eq_bot_or_eq_top with hb | ht
  · have h' := disjoint_iff.mp ((Subgroup.subgroupOf_eq_bot).mp hb)
    rw [inf_assoc, inf_idem] at h'
    exact absurd h' h
  · intro t htS
    have : (⟨t, htS⟩ : F.S i) ∈ (A ⊓ F.S i).subgroupOf (F.S i) := ht ▸ Subgroup.mem_top _
    exact (Subgroup.mem_subgroupOf.mp this).1

theorem exists_map_conj_eq (hN : N.Normal) (g : G) (i : Fin F.r) :
    ∃ j, (F.S i).map (MulAut.conj g).toMonoidHom = F.S j := by
  set T := (F.S i).map (MulAut.conj g).toMonoidHom with hT
  have hTN : ∀ n ∈ N, ∀ a ∈ T, n * a * n⁻¹ ∈ T := by
    rintro n hn _ ⟨s, hs, rfl⟩
    have hn' : g⁻¹ * n * g ∈ N := by simpa using hN.conj_mem n hn g⁻¹
    refine ⟨(g⁻¹ * n * g) * s * (g⁻¹ * n * g)⁻¹, F.conj_mem ⟨_, hn'⟩ hs, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hTle : T ≤ N := by
    rintro _ ⟨s, hs, rfl⟩
    simpa [MulAut.conj_apply] using hN.conj_mem s (F.le i hs) g
  have hTs : IsSimpleGroup T := by
    have := F.isSimpleGroup i
    exact (Subgroup.equivMapOfInjective (F.S i) _ (MulAut.conj g).injective).symm.isSimpleGroup
  by_contra hne'
  have hne : ∀ j, T ≠ F.S j := fun j h => hne' ⟨j, h⟩
  have hdisj : ∀ j, T ⊓ F.S j = ⊥ := by
    intro j
    by_contra hj
    apply hne j
    have h1 : F.S j ≤ T := F.le_of_inf_ne_bot hTN hj
    have hn : ((F.S j).subgroupOf T).Normal := ⟨fun x hx t => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      exact F.conj_mem ⟨t, hTle t.2⟩ hx⟩
    rcases hn.eq_bot_or_eq_top with hb | ht
    · exfalso
      have hSj : F.S j = ⊥ := disjoint_self.mp (((Subgroup.subgroupOf_eq_bot).mp hb).mono_right h1)
      have := F.isSimpleGroup j
      exact (Subgroup.nontrivial_iff_ne_bot (F.S j)).mp inferInstance hSj
    · refine le_antisymm (fun t htT => ?_) h1
      have : (⟨t, htT⟩ : T) ∈ (F.S j).subgroupOf T := ht ▸ Subgroup.mem_top _
      exact Subgroup.mem_subgroupOf.mp this
  have hTbot : T = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := F.eq_one_of_forall_commute_factors (m := ⟨x, hTle hx⟩) fun j t ht => by
      have hc : x * t * x⁻¹ * t⁻¹ ∈ T ⊓ F.S j := by
        refine Subgroup.mem_inf.mpr ⟨?_, mul_mem (F.conj_mem ⟨x, hTle hx⟩ ht) (inv_mem ht)⟩
        have e : x * t * x⁻¹ * t⁻¹ = x * (t * x⁻¹ * t⁻¹) := by group
        rw [e]
        exact mul_mem hx (hTN t (F.le j ht) _ (inv_mem hx))
      rw [hdisj j, Subgroup.mem_bot] at hc
      show x * t = t * x
      calc x * t = (x * t * x⁻¹ * t⁻¹) * (t * x) := by group
        _ = t * x := by rw [hc, one_mul]
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
  exact (Subgroup.nontrivial_iff_ne_bot T).mp inferInstance hTbot

theorem proj_conj {g : G} {i j : Fin F.r}
    (hij : (F.S i).map (MulAut.conj g).toMonoidHom = F.S j) (m : N) (hm : g * m * g⁻¹ ∈ N) :
    (F.proj j ⟨g * m * g⁻¹, hm⟩ : G) = g * F.proj i m * g⁻¹ := by
  have hy : g * (F.proj i m : G) * g⁻¹ ∈ F.S j := hij ▸ ⟨_, (F.proj i m).2, rfl⟩
  have hpi : F.proj i ⟨F.proj i m, F.le i (F.proj i m).2⟩ = F.proj i m :=
    Subtype.ext (F.proj_of_mem (F.proj i m).2)
  have hc : F.proj i (m * ⟨F.proj i m, F.le i (F.proj i m).2⟩⁻¹) = 1 := by
    rw [map_mul, map_inv, hpi, mul_inv_cancel]
  have hc' : F.proj j (⟨g * m * g⁻¹, hm⟩ * ⟨g * F.proj i m * g⁻¹, F.le j hy⟩⁻¹) = 1 := by
    apply F.proj_eq_one_of_commute
    intro t ht
    rw [← hij] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have h1 := (Commute.conj_iff g).mpr (F.commute_of_proj_eq_one hc hs)
    convert h1 using 1
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [map_mul, map_inv, mul_inv_eq_one] at hc'
  rw [hc']
  exact F.proj_of_mem hy

end SocleFactors

namespace SocleFactors
variable {N : Subgroup G} (F : SocleFactors N)

theorem S_ne {i j : Fin F.r} (hij : i ≠ j) : F.S i ≠ F.S j := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := F.not_commute i
  exact hab (F.commute_of_ne hij ha (h ▸ hb)).eq

theorem S_injective : Function.Injective F.S :=
  fun _ _ h => by_contra fun hij => S_ne F hij h

theorem map_conj_unique {g : G} {i j j' : Fin F.r}
    (hj : (F.S i).map (MulAut.conj g).toMonoidHom = F.S j)
    (hj' : (F.S i).map (MulAut.conj g).toMonoidHom = F.S j') : j = j' :=
  S_injective F (hj.symm.trans hj')

/-- The index in `Fin F.r` to which `g : G` conjugates `F.S i`. -/
noncomputable def coordFun (hN : N.Normal) (g : G) (i : Fin F.r) : Fin F.r :=
  (F.exists_map_conj_eq hN g i).choose

theorem map_conj_eq_coordFun (hN : N.Normal) (g : G) (i : Fin F.r) :
    (F.S i).map (MulAut.conj g).toMonoidHom = F.S (coordFun F hN g i) :=
  (F.exists_map_conj_eq hN g i).choose_spec

theorem coordFun_eq_iff (hN : N.Normal) (g : G) (i j : Fin F.r) :
    coordFun F hN g i = j ↔ (F.S i).map (MulAut.conj g).toMonoidHom = F.S j :=
  ⟨fun h => h ▸ map_conj_eq_coordFun F hN g i,
    fun h => map_conj_unique F (map_conj_eq_coordFun F hN g i) h⟩

theorem coordFun_one (hN : N.Normal) (i : Fin F.r) : coordFun F hN 1 i = i := by
  rw [coordFun_eq_iff, map_one]
  exact Subgroup.map_id (F.S i)

theorem coordFun_mul (hN : N.Normal) (g h : G) (i : Fin F.r) :
    coordFun F hN (g * h) i = coordFun F hN g (coordFun F hN h i) := by
  rw [coordFun_eq_iff, ← map_conj_eq_coordFun, ← map_conj_eq_coordFun, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

/-- The permutation of `Fin F.r` induced by conjugating the simple factors of `N` by `g`. -/
noncomputable def coordPerm (hN : N.Normal) (g : G) : Perm (Fin F.r) where
  toFun := coordFun F hN g
  invFun := coordFun F hN g⁻¹
  left_inv i := by rw [← coordFun_mul, inv_mul_cancel, coordFun_one]
  right_inv i := by rw [← coordFun_mul, mul_inv_cancel, coordFun_one]

/-- The homomorphism `G →* Perm (Fin F.r)` permuting the simple factors of `N`. -/
noncomputable def coordPermHom (hN : N.Normal) : G →* Perm (Fin F.r) where
  toFun := coordPerm F hN
  map_one' := Equiv.ext (coordFun_one F hN)
  map_mul' g h := Equiv.ext (coordFun_mul F hN g h)

@[simp]
theorem coordPermHom_apply (hN : N.Normal) (g : G) (i : Fin F.r) :
    coordPermHom F hN g i = coordFun F hN g i := rfl

theorem map_conj_eq_coordPermHom (hN : N.Normal) (g : G) (i : Fin F.r) :
    (F.S i).map (MulAut.conj g).toMonoidHom = F.S (coordPermHom F hN g i) :=
  map_conj_eq_coordFun F hN g i

theorem coordPermHom_eq_of_mem_N (hN : N.Normal) {n : G} (hn : n ∈ N) :
    coordPermHom F hN n = 1 := by
  apply Equiv.ext
  intro i
  change coordFun F hN n i = i
  rw [coordFun_eq_iff]
  apply le_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact F.conj_mem ⟨n, hn⟩ hs
  · intro s hs
    exact ⟨n⁻¹ * s * n, by simpa using F.conj_mem ⟨n⁻¹, inv_mem hn⟩ hs, by simp [mul_assoc]⟩

theorem le_ker_coordPermHom (hN : N.Normal) : N ≤ (coordPermHom F hN).ker :=
  fun _ hn => coordPermHom_eq_of_mem_N F hN hn

theorem exists_coordPermHom_eq (hN : N.Normal) (i j : Fin F.r) :
    ∃ g : G, coordPermHom F hN g i = j := by
  obtain ⟨g, hg⟩ := F.conj i j
  exact ⟨g, (coordFun_eq_iff F hN g i j).mpr hg.symm⟩


variable {α : Type*}

section Action

variable [MulAction G α] [IsPretransitive N α]

/-- Since `N` acts transitively on `α` and lies in `ker (coordPermHom F hN)`, the point stabilizer
`stabilizer G ω` maps onto the same permutations of `Fin F.r` as `G`, and in particular acts
transitively on `Fin F.r`. -/
theorem exists_mem_stabilizer_coordPermHom_eq (hN : N.Normal) (ω : α) (i j : Fin F.r) :
    ∃ g ∈ stabilizer G ω, coordPermHom F hN g i = j := by
  obtain ⟨g, hgi⟩ := exists_coordPermHom_eq F hN i j
  obtain ⟨m, hm⟩ := exists_smul_eq N ω (g • ω)
  refine ⟨(m : G)⁻¹ * g, ?_, ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact hm.symm
  · rw [map_mul, map_inv, coordPermHom_eq_of_mem_N F hN m.2, inv_one, one_mul, hgi]

omit [IsPretransitive N α] in
theorem conj_mem_stabilizer_N (hN : N.Normal) (ω : α) {g : G} (hg : g ∈ stabilizer G ω)
    {k : N} (hk : k ∈ stabilizer N ω) :
    (⟨g * k * g⁻¹, hN.conj_mem k k.2 g⟩ : N) ∈ stabilizer N ω := by
  rw [mem_stabilizer_iff]
  change (g * (k : G) * g⁻¹) • ω = ω
  have hgω : g • ω = ω := mem_stabilizer_iff.mp hg
  have hg' : g⁻¹ • ω = ω := by rw [inv_smul_eq_iff, hgω]
  have hkω : (k : G) • ω = ω := mem_stabilizer_iff.mp hk
  rw [mul_smul, mul_smul, hg', hkω, hgω]

omit [IsPretransitive N α] in
theorem map_proj_stabilizer_eq_top_of_coordPermHom (hN : N.Normal) (ω : α)
    {g : G} (hg : g ∈ stabilizer G ω) {i j : Fin F.r} (hij : coordPermHom F hN g i = j)
    (hi : (stabilizer N ω).map (F.proj i) = ⊤) :
    (stabilizer N ω).map (F.proj j) = ⊤ := by
  have hmap : (F.S i).map (MulAut.conj g).toMonoidHom = F.S j := by
    rw [map_conj_eq_coordPermHom F hN, hij]
  rw [eq_top_iff]
  rintro ⟨t, ht⟩ _
  have hts : g⁻¹ * t * g ∈ F.S i := by
    rw [← hmap] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    simpa [mul_assoc] using hs
  have htop : (⟨g⁻¹ * t * g, hts⟩ : F.S i) ∈ (stabilizer N ω).map (F.proj i) :=
    hi ▸ Subgroup.mem_top _
  obtain ⟨k, hk, hki⟩ := htop
  refine ⟨⟨g * k * g⁻¹, hN.conj_mem k k.2 g⟩, conj_mem_stabilizer_N hN ω hg hk, ?_⟩
  apply Subtype.ext
  rw [F.proj_conj hmap k (hN.conj_mem k k.2 g), congrArg Subtype.val hki]
  group

/-- Either every projection of `K = stabilizer N ω` to `F.S i` is `⊤`, or every projection is a
proper subgroup of `F.S i`. -/
theorem forall_map_proj_eq_top_or_ne_top (hN : N.Normal) (ω : α) :
    (∀ i : Fin F.r, (stabilizer N ω).map (F.proj i) = ⊤) ∨
      (∀ i : Fin F.r, (stabilizer N ω).map (F.proj i) ≠ ⊤) := by
  by_cases h : ∃ i : Fin F.r, (stabilizer N ω).map (F.proj i) = ⊤
  · left
    obtain ⟨i, hi⟩ := h
    intro j
    obtain ⟨g, hg, hij⟩ := exists_mem_stabilizer_coordPermHom_eq F hN ω i j
    exact map_proj_stabilizer_eq_top_of_coordPermHom F hN ω hg hij hi
  · right
    push Not at h
    exact h

end Action

end SocleFactors

/-- The existing checked socle decomposition supplies the coordinate
interface used in the product-action argument. -/
def SimpleSocleData.toSocleFactors (D : SimpleSocleData G) :
    SocleFactors D.normalSubgroup where
  r := D.rank
  S := D.factor
  one_le := D.rank_pos
  le := D.factor_le
  isSimpleGroup := D.factor_simple
  not_commute i := by
    by_contra h
    push Not at h
    apply D.factor_nonabelian i
    exact ⟨⟨fun a b => Subtype.ext (h a a.property b b.property)⟩⟩
  normal := D.factor_normal
  conj i j := by
    obtain ⟨g, hg⟩ := D.factor_conjugate i j
    exact ⟨g⁻¹, hg⟩
  e := D.coordinates
  e_single := D.coordinate_single

end Laguerre.Primitive
