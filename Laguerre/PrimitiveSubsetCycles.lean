import Laguerre.PrimitiveSubsetCounting

/-!
# Even homogeneous cycles in a subset action

If sufficiently many letters are fixed, a moved letter can be completed
to an `ℓ`-subset by fixed letters. Hence its period equals the common
nontrivial period of the subset action. Two opposite letters in an even
cycle then produce a moved subset of half that period, unless the common
period is two. The preceding double count supplies the fixed letters
from the fixed-point-ratio hypothesis.
-/

namespace Laguerre.Primitive
open Finset Equiv
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every moved `ℓ`-subset has the same least positive period `q`.
The divisibility form avoids choosing cycle representatives. -/
def HomogeneousOnSubsets (σ : Perm α) (ℓ q : ℕ) : Prop :=
  ∀ S : Finset α, S.card=ℓ → S.image σ≠S →
    ∀ k : ℕ, S.image (σ^k)=S ↔ q∣k

omit [Fintype α] in
private theorem image_pow_fixedFinset (σ : Perm α) (F : Finset α)
    (hF : ∀x∈F, σ x=x) (k : ℕ) : F.image (σ^k)=F := by
  calc
    _ = F.image id := image_congr (fun x hx => Perm.pow_apply_eq_self_of_apply_eq_self (hF x hx) k)
    _ = _ := image_id

omit [Fintype α] in
/-- Appending fixed letters preserves a moved letter's period. -/
theorem point_period_of_homogeneous_subsets (σ : Perm α) {ℓ q : ℕ}
    (hℓ : 1≤ℓ) (hhom : HomogeneousOnSubsets σ ℓ q)
    (F : Finset α) (hF : ∀x∈F, σ x=x) (hcard : F.card=ℓ-1)
    {x : α} (hx : σ x≠x) : ∀ k : ℕ, (σ^k) x=x ↔ q∣k := by
  have hxF : x∉F := fun h => hx (hF x h)
  have hsize : (insert x F).card=ℓ := by rw [card_insert_of_notMem hxF,hcard]; omega
  have himage (k : ℕ) : (insert x F).image (σ^k)=insert ((σ^k) x) F := by
    rw [image_insert,image_pow_fixedFinset σ F hF k]
  have hmove : (insert x F).image σ≠insert x F := by
    intro he
    have he' : insert (σ x) F=insert x F := by simpa only [pow_one] using (himage 1).symm.trans he
    exact hx ((insert_inj hxF).mp he'.symm).symm
  intro k
  have h := hhom (insert x F) hsize hmove k
  rw [himage] at h
  constructor
  · intro hk
    exact h.mp (by rw [hk])
  · intro hk
    exact ((insert_inj hxF).mp (h.mpr hk).symm).symm

omit [Fintype α] [DecidableEq α] in
private theorem pow_point_not_fixed (σ : Perm α) {x : α} (hx : σ x≠x) (k : ℕ) :
    σ ((σ^k) x)≠(σ^k) x := by
  intro he
  apply hx
  apply (σ^k).injective
  calc
    (σ^k) (σ x) = σ ((σ^k) x) := by
      rw [←Perm.mul_apply,←Perm.mul_apply,←pow_succ,←pow_succ']
    _ = _ := he

omit [Fintype α] in
/-- The elementary subset-cycle obstruction, under the exact finite
fixed-letter condition used in its construction. -/
theorem even_homogeneous_subset_period_le_two_of_fixed_letters
    (σ : Perm α) {ℓ q : ℕ} (hℓ : 2≤ℓ)
    (hhom : HomogeneousOnSubsets σ ℓ q) (hσ : σ≠1) (hq : Even q)
    (F : Finset α) (hF : ∀x∈F, σ x=x) (hFc : ℓ-1≤F.card) : q≤2 := by
  by_contra! hq2
  obtain ⟨x,hx⟩ : ∃x, σ x≠x := by
    by_contra! h
    exact hσ (Equiv.ext h)
  obtain ⟨F₁,hF₁,hcard₁⟩ := exists_subset_card_eq hFc
  have hper := point_period_of_homogeneous_subsets σ (by omega) hhom F₁
    (fun y hy => hF y (hF₁ hy)) hcard₁ hx
  obtain ⟨r,hr⟩ := hq
  have hqeq : q=2*r := by omega
  have hr2 : 2≤r := by omega
  have hrq : r<q := by omega
  have hrne : ¬q∣r := Nat.not_dvd_of_pos_of_lt (by omega) hrq
  let y := (σ^r) x
  have hyx : y≠x := fun he => hrne ((hper r).mp he)
  have hy : σ y≠y := pow_point_not_fixed σ hx r
  have hrx : (σ^r) x=y := rfl
  have hry : (σ^r) y=x := by
    dsimp [y]
    rw [←Perm.mul_apply,←pow_add,←hr]
    exact (hper q).mpr (dvd_refl q)
  obtain ⟨F₂,hF₂,hcard₂⟩ := exists_subset_card_eq
    (show ℓ-2≤F.card by omega)
  have hfixed₂ (z : α) (hz : z∈F₂) := hF z (hF₂ hz)
  have hxF : x∉F₂ := fun hz => hx (hfixed₂ x hz)
  have hyF : y∉F₂ := fun hz => hy (hfixed₂ y hz)
  let S := insert x (insert y F₂)
  have hScard : S.card=ℓ := by
    rw [show S=insert x (insert y F₂) from rfl,
      card_insert_of_notMem (by simp [Ne.symm hyx,hxF]),card_insert_of_notMem hyF,hcard₂]
    omega
  have hσxF : σ x∉F₂ := fun hz => (pow_point_not_fixed σ hx 1)
    (by simpa only [pow_one] using hfixed₂ (σ x) hz)
  have hσxy : σ x≠y := by
    intro he
    have hreturn : (σ^(r-1)) x=x := by
      apply σ.injective
      calc
        σ ((σ^(r-1)) x) = (σ^r) x := by
          rw [←Perm.mul_apply,←pow_succ',show r-1+1=r by omega]
        _ = σ x := he.symm
    have hd := (hper (r-1)).mp hreturn
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : r-1<q)) hd
  have hmove : S.image σ≠S := by
    intro he
    have hmem : σ x∈S := he ▸ mem_image_of_mem σ (by simp [S])
    simp only [S,mem_insert] at hmem
    exact hmem.elim hx (fun h => h.elim hσxy hσxF)
  have hreturn : S.image (σ^r)=S := by
    simp only [S,image_insert,hrx,hry,image_pow_fixedFinset σ F₂ hfixed₂ r]
    exact insert_comm _ _ _
  exact hrne ((hhom S hScard hmove r).mp hreturn)

/-- The manuscript's `subset-cycles` lemma: an even homogeneous nonidentity subset action with at
least `15/16` of its subsets fixed has nontrivial cycle length at most two.
The identity is explicitly separated, so no false strict support inequality
is invoked in that case. -/
theorem even_homogeneous_subset_period_le_two (σ : Perm α) {ℓ q : ℕ}
    (hℓ : 2≤ℓ) (hhalf : 2*ℓ<Fintype.card α)
    (hhom : HomogeneousOnSubsets σ ℓ q) (hσ : σ≠1) (hq : Even q)
    (hfew : 16*(movedSubsets σ ℓ).card ≤ (Fintype.card α).choose ℓ) : q≤2 := by
  let F := (univ : Finset α).filter (fun x => σ x=x)
  have hF (x : α) (hx : x∈F) : σ x=x := (mem_filter.mp hx).2
  have hcount : F.card+σ.support.card=Fintype.card α := by
    have h := card_filter_add_card_filter_not (s:=(univ:Finset α)) (p:=fun x => σ x=x)
    have he : (univ:Finset α).filter (fun x => ¬σ x=x)=σ.support := by
      ext x
      simp only [mem_filter,mem_univ,true_and,Perm.mem_support]
    rw [he,card_univ] at h
    exact h
  have hs := eight_mul_support_lt_card_of_few_movedSubsets σ (by omega) hhalf hfew
  exact even_homogeneous_subset_period_le_two_of_fixed_letters σ hℓ hhom hσ hq F hF (by omega)

end Laguerre.Primitive
