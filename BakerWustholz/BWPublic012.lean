/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic011
public import Mathlib.RingTheory.Derivation.Lie
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.ellW_B_mem_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Linear-algebra core of the `multiplicity_prop` case analysis

This file proves `Work.BW.ellW_B_mem_span`, together with the (private) auxiliary
linear-algebra lemmas it uses: the dimension of the span of the operator family `w`, the
dimension of `lieSub`, the resulting inclusion `lieSub ≤ span (range w)`, and the projection
step extracting `ker M ⊆ span c` from it.
-/

namespace Work.BW

open Complex

section Aux

variable {r ρ : ℕ}

/-- The matrix attached to `M`, with entries cast to `ℂ`. -/
private noncomputable def bwLocal543_auxMat (M : Fin ρ → Fin r → ℤ) : Matrix (Fin ρ) (Fin r) ℂ :=
  Matrix.of fun j i => (((M j i : ℤ) : ℚ) : ℂ)

/-- The matrix `M` (rows indexed by `Fin ρ`, columns by `Fin r`) as the `ℂ`-linear map
`v ↦ (∑ᵢ M_{ji} vᵢ)_j`. -/
private noncomputable def bwLocal543_auxMv (M : Fin ρ → Fin r → ℤ) : (Fin r → ℂ) →ₗ[ℂ] (Fin ρ → ℂ) :=
  (bwLocal543_auxMat M).mulVecLin

private lemma bwLocal543_auxMv_apply (M : Fin ρ → Fin r → ℤ) (v : Fin r → ℂ) (j : Fin ρ) :
    bwLocal543_auxMv M v j = ∑ i, (((M j i : ℤ) : ℚ) : ℂ) * v i := by
  simp only [bwLocal543_auxMv, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, bwLocal543_auxMat, Matrix.of_apply]

/-- The two ways of casting `n : ℤ` to `ℂ` agree. -/
private lemma bwLocal543_aux_cast (n : ℤ) : (((n : ℤ) : ℚ) : ℂ) = ((n : ℂ)) := by simp

/-- `∑` commutes with the cast `ℚ → ℂ`. -/
private lemma bwLocal543_aux_cast_sum {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    (((∑ i, f i : ℚ)) : ℂ) = ∑ i, ((f i : ℚ) : ℂ) := by
  push_cast
  rfl

/-- The projection `v ↦ (v_{i+1})_i`. -/
private def bwLocal543_auxTail (r : ℕ) : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v := fun i => v i.succ
  map_add' x y := by funext i; rfl
  map_smul' a x := by funext i; rfl

@[simp] private lemma bwLocal543_auxTail_apply (r : ℕ) (v : Fin (r + 1) → ℂ) (i : Fin r) :
    bwLocal543_auxTail r v i = v i.succ := rfl

@[simp] private lemma bwLocal543_auxTail_cons (r : ℕ) (c : ℂ) (u : Fin r → ℂ) :
    bwLocal543_auxTail r (Fin.cons c u) = u := by
  funext i; simp

@[simp] private lemma bwLocal543_auxTail_single (r : ℕ) (z : ℂ) :
    bwLocal543_auxTail r (Pi.single (0 : Fin (r + 1)) z) = 0 := by
  funext i
  simp only [bwLocal543_auxTail_apply, Pi.zero_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]

private lemma bwLocal543_auxTail_surj (r : ℕ) : Function.Surjective (bwLocal543_auxTail r) :=
  fun v => ⟨Fin.cons 0 v, bwLocal543_auxTail_cons r 0 v⟩

private lemma bwLocal543_aux_projsum_cast (M : Fin ρ → Fin r → ℤ) (j : Fin ρ) :
    (∑ i : Fin r, (((M j i : ℤ) : ℚ) : ℂ) •
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ)
      = (∑ i : Fin r, ((M j i : ℂ)) •
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [bwLocal543_aux_cast]

/-- The `ρ` linear conditions cutting out `lieSub` coincide with the kernel of the composite
`bwLocal543_auxMv M ∘ bwLocal543_auxTail r`. -/
private lemma bwLocal543_aux_iInf_ker_eq (M : Fin ρ → Fin r → ℤ) :
    (⨅ j : Fin ρ, LinearMap.ker
        (∑ i : Fin r, ((M j i : ℂ)) •
          LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ))
      = LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) := by
  simp only [← bwLocal543_aux_projsum_cast M]
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have h : ∀ j : Fin ρ,
      ((∑ i : Fin r, (((M j i : ℤ) : ℚ) : ℂ) •
          LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ) v)
        = (bwLocal543_auxMv M) ((bwLocal543_auxTail r) v) j := by
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, bwLocal543_auxMv_apply, bwLocal543_auxTail_apply]
  constructor
  · intro hv
    funext j
    rw [← h j]
    exact hv j
  · intro hv j
    rw [h j]
    exact congrFun hv j

/-- `bwLocal543_auxMv M` is surjective when the rows of `M` are `ℂ`-linearly independent. -/
private lemma bwLocal543_auxMv_range_eq_top (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℂ (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ))) :
    LinearMap.range (bwLocal543_auxMv M) = ⊤ := by
  have h : (bwLocal543_auxMv M) = (bwLocal543_auxMat M).mulVecLin := by simp only [bwLocal543_auxMv]
  rw [h]
  refine Submodule.eq_top_of_finrank_eq ?_
  change (bwLocal543_auxMat M).rank = Module.finrank ℂ (Fin ρ → ℂ)
  have hli : LinearIndependent ℂ (bwLocal543_auxMat M).row := hM
  rw [LinearIndependent.rank_matrix hli, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The kernel of `bwLocal543_auxMv M ∘ bwLocal543_auxTail r` has dimension `r + 1 - ρ`. -/
private lemma bwLocal543_aux_finrank_ker_comp (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℂ (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ))) :
    Module.finrank ℂ (LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r))) = r + 1 - ρ := by
  have h := LinearMap.finrank_range_add_finrank_ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r))
  have htop : LinearMap.range ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) = ⊤ := by
    rw [LinearMap.range_comp, (LinearMap.range_eq_top).mpr (bwLocal543_auxTail_surj r), Submodule.map_top,
      bwLocal543_auxMv_range_eq_top M hM]
  rw [htop] at h
  simp only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- The kernel of `proj 0 : ℂ^{r+1} → ℂ` has dimension `r`. -/
private lemma bwLocal543_aux_finrank_ker_proj (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0)) = r := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0 : (Fin (r + 1) → ℂ) →ₗ[ℂ] ℂ)
  have htop : LinearMap.range
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0 :
        (Fin (r + 1) → ℂ) →ₗ[ℂ] ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single (0 : Fin (r + 1)) c, by simp [LinearMap.proj_apply]⟩
  rw [htop] at h
  simp only [finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  omega

/-- Unfolded description of `lieSub`. -/
private lemma bwLocal543_aux_lieSub_unfold (M : Fin ρ → Fin r → ℤ) (ε : Bool) :
    lieSub r ρ ε M = (if ε then ⊤ else LinearMap.ker
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0))
      ⊓ LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) := by
  simp only [lieSub, bwLocal543_aux_iInf_ker_eq M]

private lemma bwLocal543_aux_lieSub_true (M : Fin ρ → Fin r → ℤ) :
    lieSub r ρ true M = LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) := by
  rw [bwLocal543_aux_lieSub_unfold M true]
  simp

private lemma bwLocal543_aux_lieSub_false (M : Fin ρ → Fin r → ℤ) :
    lieSub r ρ false M = LinearMap.ker
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0)
      ⊓ LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) := by
  rw [bwLocal543_aux_lieSub_unfold M false]
  simp

private lemma bwLocal543_aux_finrank_lieSub_true (hρ : 1 ≤ ρ) (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℂ (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ))) :
    Module.finrank ℂ (lieSub r ρ true M) = r - (ρ - 1) := by
  rw [bwLocal543_aux_lieSub_true M, bwLocal543_aux_finrank_ker_comp M hM]
  omega

private lemma bwLocal543_aux_finrank_lieSub_false (hρr : ρ ≤ r) (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℂ (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ))) :
    Module.finrank ℂ (lieSub r ρ false M) = r - ρ := by
  have hP := bwLocal543_aux_finrank_ker_comp M hM
  have hQ := bwLocal543_aux_finrank_ker_proj r
  rw [bwLocal543_aux_lieSub_false M]
  have hsup : LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0)
      ⊔ LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_sup.mpr ⟨v - (v 0) • Pi.single (0 : Fin (r + 1)) (1 : ℂ), ?_,
      (v 0) • Pi.single (0 : Fin (r + 1)) (1 : ℂ), ?_, by abel⟩
    · rw [LinearMap.mem_ker, LinearMap.proj_apply]
      simp
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, bwLocal543_auxTail_single, smul_zero, map_zero]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0))
    (LinearMap.ker ((bwLocal543_auxMv M).comp (bwLocal543_auxTail r)))
  rw [hsup, hQ, hP] at hdim
  simp only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

private lemma bwLocal543_aux_lieSub_le_span (M : Fin ρ → Fin r → ℤ) (ε : Bool)
    (w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ)
    (hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = r)
    (hL : Module.finrank ℂ (lieSub r ρ ε M) = r - ((if ε then ρ else ρ + 1) - 1))
    (hℓ : ellW (N := r) (q := r - 1 + 1) w ε M = (if ε then ρ else ρ + 1) - 1) :
    lieSub r ρ ε M ≤ Submodule.span ℂ (Set.range w) := by
  have hℓu : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) -
      Module.finrank ℂ ((Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ ε M :
        Submodule ℂ (Fin (r + 1) → ℂ)))
      = (if ε then ρ else ρ + 1) - 1 := hℓ
  rw [hW] at hℓu
  have hle : Module.finrank ℂ ((Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ ε M :
      Submodule ℂ (Fin (r + 1) → ℂ))) ≤ r :=
    (Submodule.finrank_mono inf_le_left).trans_eq hW
  have hk : Module.finrank ℂ ((Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ ε M :
      Submodule ℂ (Fin (r + 1) → ℂ))) = r - ((if ε then ρ else ρ + 1) - 1) := by omega
  have heq : (Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ ε M :
      Submodule ℂ (Fin (r + 1) → ℂ)) = lieSub r ρ ε M :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hk, hL])
  rw [← heq]
  exact inf_le_left

/-- Linear independence of the operator family `w` (`e₀` together with the `(0, c_m)`). -/
private lemma bwLocal543_aux_w_linearIndependent {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ)
    (hc : LinearIndependent ℂ (fun m : Fin (r - 1) => fun i : Fin r => ((c m i : ℚ) : ℂ)))
    (w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) :
    LinearIndependent ℂ w := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : a 0 = 0 := by
    have h := congrFun ha 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Fin.sum_univ_succ] at h
    have hz : (∑ m : Fin (r - 1), a m.succ * w m.succ 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      rw [hw1 m, Fin.cons_zero, mul_zero]
    rw [hz, add_zero, hw0, Pi.single_eq_same, mul_one] at h
    exact h
  have hkey : ∀ j : Fin r, ∑ m : Fin (r - 1), a m.succ * ((c m j : ℚ) : ℂ) = 0 := by
    intro j
    have h := congrFun ha j.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Fin.sum_univ_succ, h0] at h
    simp only [zero_mul, zero_add] at h
    have hc' : (∑ m : Fin (r - 1), a m.succ * w m.succ j.succ)
        = ∑ m : Fin (r - 1), a m.succ * ((c m j : ℚ) : ℂ) :=
      Finset.sum_congr rfl fun m _ => by rw [hw1 m, Fin.cons_succ]
    rwa [hc'] at h
  have hs : (∑ m : Fin (r - 1),
      a m.succ • (fun i : Fin r => ((c m i : ℚ) : ℂ))) = 0 := by
    funext j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hkey j
  have hzer : (fun m : Fin (r - 1) => a m.succ) = 0 := by
    funext m
    exact (Fintype.linearIndependent_iff.mp hc) (fun m : Fin (r - 1) => a m.succ) hs m
  intro i
  by_cases hi : i = 0
  · rw [hi]; exact h0
  · obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [← hk]
    exact congrFun hzer k

/-- The family `w` spans an `r`-dimensional space. -/
private lemma bwLocal543_aux_finrank_span_w {r : ℕ} (hr : 1 ≤ r) (c : Fin (r - 1) → Fin r → ℚ)
    (hc : LinearIndependent ℂ (fun m : Fin (r - 1) => fun i : Fin r => ((c m i : ℚ) : ℂ)))
    (w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = r := by
  rw [finrank_span_eq_card (bwLocal543_aux_w_linearIndependent c hc w hw0 hw1), Fintype.card_fin,
    Nat.sub_add_cancel hr]

private lemma bwLocal543_aux_cons_mem_lieSub_true (M : Fin ρ → Fin r → ℤ) (u : Fin r → ℂ)
    (hu : (bwLocal543_auxMv M) u = 0) :
    (Fin.cons (0 : ℂ) u : Fin (r + 1) → ℂ) ∈ lieSub r ρ true M := by
  rw [bwLocal543_aux_lieSub_true M]
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, bwLocal543_auxTail_cons]
  exact hu

private lemma bwLocal543_aux_cons_mem_lieSub_false (M : Fin ρ → Fin r → ℤ) (u : Fin r → ℂ)
    (hu : (bwLocal543_auxMv M) u = 0) :
    (Fin.cons (0 : ℂ) u : Fin (r + 1) → ℂ) ∈ lieSub r ρ false M := by
  rw [bwLocal543_aux_lieSub_false M, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · simp only [LinearMap.mem_ker, LinearMap.proj_apply]
    simp only [Fin.cons_zero]
  · simp only [LinearMap.mem_ker, LinearMap.comp_apply, bwLocal543_auxTail_cons]
    exact hu

private lemma bwLocal543_aux_cons_mem_lieSub (M : Fin ρ → Fin r → ℤ) (ε : Bool) (u : Fin r → ℂ)
    (hu : (bwLocal543_auxMv M) u = 0) :
    (Fin.cons (0 : ℂ) u : Fin (r + 1) → ℂ) ∈ lieSub r ρ ε M := by
  cases ε with
  | false => exact bwLocal543_aux_cons_mem_lieSub_false M u hu
  | true => exact bwLocal543_aux_cons_mem_lieSub_true M u hu

end Aux

/-- Linear-algebra core of the `multiplicity_prop` case analysis (BW §10, P86* route). Let the
`c m : Fin r → ℚ` be `ℚ`-independent, let `M : Fin ρ → Fin r → ℤ` have `ℚ`-independent rows, let
`B : Fin r → ℤ` be non-zero and orthogonal to every `c m`, and let `w : Fin (r-1+1) → Fin (r+1) → ℂ`
be the operator family `w 0 = e₀`, `w m.succ = Fin.cons 0 (fun i => c m i)`. If the zero estimate
returns the subgroup `G' = G_a^ε × ker 𝒵` at the transferable codimension, i.e.
`ellW w ε M = (if ε then ρ else ρ+1) - 1`, then `B` lies in the `ℚ`-span of the rows of `M`. -/
theorem ellW_B_mem_span {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 1 ≤ ρ) (hρr : ρ ≤ r)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ (fun m i => (c m i : ℚ)))
    (M : Fin ρ → Fin r → ℤ) (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, (c m i) * (B i : ℚ) = 0)
    (ε : Bool) (w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)))
    (hℓ : ellW (N := r) (q := r - 1 + 1) w ε M = (if ε then ρ else ρ + 1) - 1) :
    (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  -- `ℂ`-forms of the independence hypotheses.
  have hcℂ : LinearIndependent ℂ (fun m : Fin (r - 1) => fun i : Fin r => ((c m i : ℚ) : ℂ)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℂ)
      (v := fun m : Fin (r - 1) => fun i : Fin r => c m i)).mpr hc
  have hMℂ : LinearIndependent ℂ
      (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℂ)
      (v := fun j : Fin ρ => fun i : Fin r => ((M j i : ℤ) : ℚ))).mpr hM
  -- Dimension of `span (range w)`.
  have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = r :=
    bwLocal543_aux_finrank_span_w hr1 c hcℂ w hw0 hw1
  -- `lieSub ≤ span (range w)`.
  have hLW : lieSub r ρ ε M ≤ Submodule.span ℂ (Set.range w) := by
    cases ε with
    | false =>
      exact bwLocal543_aux_lieSub_le_span M false w hW
        (by simpa using bwLocal543_aux_finrank_lieSub_false hρr M hMℂ) hℓ
    | true =>
      exact bwLocal543_aux_lieSub_le_span M true w hW
        (by simpa using bwLocal543_aux_finrank_lieSub_true hρ M hMℂ) hℓ
  -- Projection step: `ker M ⊆ span c`.
  have hker : ∀ u : Fin r → ℂ, (bwLocal543_auxMv M) u = 0 →
      u ∈ Submodule.span ℂ
        (Set.range (fun m : Fin (r - 1) => fun i : Fin r => ((c m i : ℚ) : ℂ))) := by
    intro u hu
    have hmem : (Fin.cons (0 : ℂ) u : Fin (r + 1) → ℂ) ∈ lieSub r ρ ε M :=
      bwLocal543_aux_cons_mem_lieSub M ε u hu
    have hWmem : (Fin.cons (0 : ℂ) u : Fin (r + 1) → ℂ) ∈ Submodule.span ℂ (Set.range w) :=
      hLW hmem
    have hmap : u ∈ Submodule.map (bwLocal543_auxTail r) (Submodule.span ℂ (Set.range w)) :=
      ⟨Fin.cons 0 u, hWmem, bwLocal543_auxTail_cons r 0 u⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i = 0
    · subst hi
      rw [hw0, bwLocal543_auxTail_single]
      exact Submodule.zero_mem _
    · obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hi
      rw [← hk, hw1 k, bwLocal543_auxTail_cons]
      exact Submodule.subset_span (Set.mem_range_self k)
  -- Final step: `ker_orth` and the orthogonality of `B` with the rows of `c`.
  by_contra hcon
  obtain ⟨wq, hwqker, hwqB⟩ :=
    ker_orth (A := fun j : Fin ρ => fun i : Fin r => ((M j i : ℤ) : ℚ))
      (u := fun i : Fin r => ((B i : ℤ) : ℚ)) hcon
  have hwqC : (fun i : Fin r => ((wq i : ℚ) : ℂ)) ∈
      Submodule.span ℂ
        (Set.range (fun m : Fin (r - 1) => fun i : Fin r => ((c m i : ℚ) : ℂ))) := by
    apply hker
    funext j
    rw [bwLocal543_auxMv_apply]
    have hcast : (∑ i : Fin r, (((M j i : ℤ) : ℚ) : ℂ) * ((wq i : ℚ) : ℂ))
        = ((∑ i : Fin r, ((M j i : ℚ)) * wq i : ℚ) : ℂ) := by
      rw [bwLocal543_aux_cast_sum (fun i : Fin r => ((M j i : ℚ)) * wq i)]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul]
    rw [hcast, hwqker j]
    norm_num
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwqC
  have hfun : ∀ i : Fin r, ((wq i : ℚ) : ℂ)
      = ∑ m : Fin (r - 1), lam m * ((c m i : ℚ) : ℂ) := by
    intro i
    have h := congrFun hlam i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hzero : (∑ i : Fin r, ((B i : ℚ) : ℂ) * ((wq i : ℚ) : ℂ)) = 0 := by
    calc ∑ i : Fin r, ((B i : ℚ) : ℂ) * ((wq i : ℚ) : ℂ)
        = ∑ i : Fin r, ((B i : ℚ) : ℂ) *
            (∑ m : Fin (r - 1), lam m * ((c m i : ℚ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hfun i]
      _ = ∑ m : Fin (r - 1), lam m *
            (∑ i : Fin r, ((B i : ℚ) : ℂ) * ((c m i : ℚ) : ℂ)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          have hcBm : (∑ i : Fin r, ((B i : ℚ) : ℂ) * ((c m i : ℚ) : ℂ)) = 0 := by
            have hq : (∑ i : Fin r, (B i : ℚ) * (c m i)) = 0 := by
              rw [← hcB m]
              exact Finset.sum_congr rfl fun i _ => by ring
            calc (∑ i : Fin r, ((B i : ℚ) : ℂ) * ((c m i : ℚ) : ℂ))
                = ((∑ i : Fin r, (B i : ℚ) * (c m i) : ℚ) : ℂ) := by
                  rw [bwLocal543_aux_cast_sum (fun i : Fin r => (B i : ℚ) * (c m i))]
                  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul]
              _ = 0 := by rw [hq]; norm_num
          rw [hcBm, mul_zero]
  have hfinQ : (∑ i : Fin r, (B i : ℚ) * wq i) = 0 :=
    Rat.cast_injective (by
      rw [bwLocal543_aux_cast_sum (fun i : Fin r => (B i : ℚ) * wq i), Rat.cast_zero, ← hzero]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul])
  exact hwqB hfinQ

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiplicity_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- If a nonzero complex polynomial `Q` has, at each of the points `0, 1, …, N - 1`, all its
iterated derivatives of order `< M` vanishing, then `N * M ≤ Q.natDegree`.

Route: for each `s < N`, the vanishing of the derivatives of orders `0, …, M-1` at `s` says that
`(X - C s) ^ M ∣ Q` (use
`Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors'` to get
`M - 1 < Q.rootMultiplicity s` and then `Polynomial.le_rootMultiplicity_iff`); the `N` factors
`(X - C s) ^ M` for `s = 0, …, N-1` are pairwise coprime because the `X - C s` are, so their
product — of `natDegree` `N * M` — divides `Q`, and `natDegree` is monotone under divisibility
for nonzero divisors. -/
theorem multiplicity_bound (Q : Polynomial ℂ) (hQ : Q ≠ 0) (N M : ℕ)
    (h : ∀ s : ℕ, s < N → ∀ k : ℕ, k < M → (Polynomial.derivative^[k] Q).eval (s : ℂ) = 0) :
    N * M ≤ Q.natDegree := by
  -- Step 1: each `(X - C s) ^ M` divides `Q`.
  have hdvd : ∀ s : ℕ, s < N → (X - C (s : ℂ)) ^ M ∣ Q := by
    intro s hs
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp
    · rw [← Polynomial.le_rootMultiplicity_iff hQ]
      have hlt : M - 1 < Q.rootMultiplicity (s : ℂ) := by
        rw [Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hQ]
        intro m hm
        exact h s hs m (by omega)
      omega
  -- Step 2: the `N` factors are pairwise coprime, so their product divides `Q`.
  have hinj : Function.Injective (fun i : Fin N => ((i : ℕ) : ℂ)) := by
    intro a b hab
    have hab' : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := hab
    exact Fin.ext (by exact_mod_cast hab')
  have hpair :
      Pairwise (Function.onFun IsRelPrime fun i : Fin N => (X - C ((i : ℕ) : ℂ)) ^ M) := by
    intro i j hij
    have hc : IsCoprime (X - C ((i : ℕ) : ℂ)) (X - C ((j : ℕ) : ℂ)) :=
      (Polynomial.pairwise_coprime_X_sub_C
        (s := fun i : Fin N => ((i : ℕ) : ℂ)) hinj) hij
    exact hc.isRelPrime.pow
  have hprod : (∏ i : Fin N, (X - C ((i : ℕ) : ℂ)) ^ M) ∣ Q :=
    Fintype.prod_dvd_of_isRelPrime hpair (fun i => hdvd i i.isLt)
  -- Step 3: the product has `natDegree` `N * M`.
  have hdeg : (∏ i : Fin N, (X - C ((i : ℕ) : ℂ)) ^ M).natDegree = N * M := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ
      (fun i : Fin N => (X - C ((i : ℕ) : ℂ)) ^ M)
      (fun i _ => (Polynomial.monic_X_sub_C ((i : ℕ) : ℂ)).pow M)]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])]
    simp
  calc N * M = (∏ i : Fin N, (X - C ((i : ℕ) : ℂ)) ^ M).natDegree := hdeg.symm
    _ ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hprod hQ

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_pderiv_iterate_aeval_X -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluating, at an arbitrary point `x`, the `k`-th iterated `X₀`-partial derivative of a
polynomial that is a univariate polynomial in the variable `X₀` gives the `k`-th iterated
derivative of that univariate polynomial, evaluated at the `0`-th coordinate of `x`.

Route: first prove the chain rule
`MvPolynomial.pderiv 0 (Polynomial.aeval (MvPolynomial.X 0) R) =
  Polynomial.aeval (MvPolynomial.X 0) (Polynomial.derivative R)`
(for instance by `Polynomial.induction_on'` using `MvPolynomial.pderiv_pow`, `pderiv_X_self`,
`pderiv_C_mul`), iterate it `k` times to get
`(MvPolynomial.pderiv 0)^[k] (Polynomial.aeval (MvPolynomial.X 0) R) =
  Polynomial.aeval (MvPolynomial.X 0) ((Polynomial.derivative)^[k] R)`,
and finally evaluate with `Polynomial.aeval_algHom_apply` applied to the algebra hom
`MvPolynomial.eval x` together with `MvPolynomial.eval_X` (`aeval (x 0) S = S.eval (x 0)`). -/
theorem eval_pderiv_iterate_aeval_X {r : ℕ} (x : Fin (r + 1) → ℂ) (k : ℕ) (R : Polynomial ℂ) :
    MvPolynomial.eval x ((MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.X (0 : Fin (r + 1))) R))
      = (Polynomial.derivative^[k] R).eval (x 0) := by
  -- Chain rule: `∂/∂X₀` on `p(X₀)` is `p'(X₀)`, since `∂/∂X₀ (X₀) = 1`.
  have key : ∀ f : Polynomial ℂ,
      MvPolynomial.pderiv (0 : Fin (r + 1))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) : MvPolynomial (Fin (r+1)) ℂ) f)
        = Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) : MvPolynomial (Fin (r+1)) ℂ)
            (Polynomial.derivative f) := by
    intro f
    have h := Derivation.comp_aeval_eq (R := ℂ) (A := MvPolynomial (Fin (r+1)) ℂ)
        (M := MvPolynomial (Fin (r+1)) ℂ)
        (MvPolynomial.X (0 : Fin (r+1))) (MvPolynomial.pderiv (0 : Fin (r+1))) f
    rw [h]; simp
  -- Iterating the chain rule.
  have hiter : ∀ k : ℕ,
      (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
          (Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) : MvPolynomial (Fin (r+1)) ℂ) R)
        = Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) : MvPolynomial (Fin (r+1)) ℂ)
            ((Polynomial.derivative)^[k] R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, key, Function.iterate_succ_apply']
  rw [hiter k]
  -- Evaluating `X₀` at `x` gives `x 0`, and `aeval` over `ℂ` is `eval`.
  induction (Polynomial.derivative^[k] R) using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

end Work.BW

end

/- SOURCE: Submission.Work.BW.not_fully_degenerate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Fully degenerate case of `multiplicity_prop` (BW §10, P86* route), closed by contradiction as
instructed by the project lead: if every torus degree bound is `< 1`, then `degreeOf i P = 0` for
every `i ≥ 1`, so `P` lives on `ℂ[Y₀]`; the vanishing hypothesis at `s = 0,…,⌊𝒮⌋` and orders
`t₀ ≤ ⌊𝒯⌋` then forces `deg_{Y₀}P ≥ (⌊𝒯⌋+1)(⌊𝒮⌋+1)`, which contradicts (E1) at `m = 0`
(`(r+1)𝒟₀ < (Sq 0+1)(Tq 0+1)`) together with `∑Sq ≤ 𝒮` and `∑Tq ≤ 𝒯`. Hence the hypotheses of
`multiplicity_prop` cannot hold in this case (in particular the quotient has no torus coordinates
left, so the zero estimate would return `ρ = 0`, which the conclusion forbids).
`obstruction_aux` (in `Submission.Work.BW.analytic_core`) provides the univariate reduction
`P = Q(X₀)` with `Q.natDegree ≤ P.degreeOf 0` and `eval (ptS ℓ s) P = Q.eval s`. -/
theorem not_fully_degenerate {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (r + 1)) ℂ) (hP : P ≠ 0)
    (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j) (h𝒟0 : 1 ≤ 𝒟 0)
    (hlt : ∀ j : Fin r, 𝒟 j.succ < 1) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hE1e0 : ((r : ℝ) + 1) * 𝒟 0 < ((Sq 0 : ℝ) + 1) * ((Tq 0 + 1).choose 1 : ℝ))
    (ℓ : Fin r → ℂ) (c : Fin (r - 1) → Fin r → ℚ)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0) :
    False := by
  classical
  -- (i) `P` is constant in the torus variables `Y₁, …, Y_r`: each of their degree bounds is `< 1`.
  have hdeg0 : ∀ j : Fin (r + 1), j ≠ 0 → P.degreeOf j = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    exact Nat.cast_lt_one.mp (lt_of_le_of_lt (hdeg i.succ) (hlt i))
  -- (ii) Hence `P = Q(X₀)` for a univariate `Q`, with `Q.natDegree ≤ deg_{Y₀}P`.
  obtain ⟨hQdeg, hQeval, hQP⟩ := obstruction_aux ℓ P hdeg0
  set Q : Polynomial ℂ := ∑ κ ∈ P.support, Polynomial.C (P.coeff κ) * Polynomial.X ^ (κ 0) with hQdef
  have hQne : Q ≠ 0 := fun h0 => hP (by rw [hQP, h0]; simp)
  -- (iii) Floors and the sums `∑Sq ≤ 𝒮`, `∑Tq ≤ 𝒯`.
  have hSnonneg : (0 : ℝ) ≤ 𝒮 := le_trans (by positivity) hSsum
  have hTnonneg : (0 : ℝ) ≤ 𝒯 := le_trans (by positivity) hTsum
  have hSq_le : Sq 0 ≤ ⌊𝒮⌋₊ := by
    apply Nat.le_floor
    refine le_trans ?_ hSsum
    exact_mod_cast Finset.single_le_sum (f := Sq) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hTq_le : Tq 0 ≤ ⌊𝒯⌋₊ := by
    apply Nat.le_floor
    refine le_trans ?_ hTsum
    exact_mod_cast Finset.single_le_sum (f := Tq) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  -- (iv) `hvan` with all `t m = 0`: the `k`-th pure `Y₀`-derivative vanishes at `s`.
  have hvan' : ∀ s k : ℕ, (s : ℝ) ≤ 𝒮 → (k : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) ((MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] P) = 0 := by
    intro s k hs hk
    have h := hvan s hs k (fun _ => 0) (by simpa using hk)
    simpa [applyDer] using h
  -- (v) Transport along the univariate reduction.
  have hderiv : ∀ s k : ℕ, s ≤ ⌊𝒮⌋₊ → k ≤ ⌊𝒯⌋₊ →
      (Polynomial.derivative^[k] Q).eval (s : ℂ) = 0 := by
    intro s k hs hk
    have hs' : (s : ℝ) ≤ 𝒮 := (Nat.le_floor_iff hSnonneg).mp hs
    have hk' : (k : ℝ) ≤ 𝒯 := (Nat.le_floor_iff hTnonneg).mp hk
    have h := hvan' s k hs' hk'
    rw [hQP] at h
    have h2 : MvPolynomial.eval (ptS ℓ s)
        ((MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
          (Polynomial.aeval (MvPolynomial.X (0 : Fin (r + 1))) Q))
        = (Polynomial.derivative^[k] Q).eval (s : ℂ) := by
      simpa [ptS] using eval_pderiv_iterate_aeval_X (ptS ℓ s) k Q
    rw [h2] at h
    exact h
  -- (vi) Multiplicity bound: `Q` has `N` roots each of multiplicity `M`, so `N * M ≤ deg Q`.
  have hmult := multiplicity_bound Q hQne (⌊𝒮⌋₊ + 1) (⌊𝒯⌋₊ + 1)
    (fun s hs k hk => hderiv s k (by omega) (by omega))
  have hle : ((Sq 0 + 1) * (Tq 0 + 1) : ℝ) ≤ 𝒟 0 := by
    have h1 : ((⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) : ℝ) ≤ 𝒟 0 := by
      calc ((⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) : ℝ) = ((⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) : ℕ) := by
            push_cast; ring
        _ ≤ (Q.natDegree : ℝ) := by exact_mod_cast hmult
        _ ≤ (P.degreeOf 0 : ℝ) := by exact_mod_cast hQdeg
        _ ≤ 𝒟 0 := hdeg 0
    have h2 : (Sq 0 + 1) * (Tq 0 + 1) ≤ (⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) :=
      Nat.mul_le_mul (Nat.succ_le_succ hSq_le) (Nat.succ_le_succ hTq_le)
    calc ((Sq 0 + 1) * (Tq 0 + 1) : ℝ) = ((Sq 0 + 1) * (Tq 0 + 1) : ℕ) := by push_cast; ring
      _ ≤ ((⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) : ℕ) := by exact_mod_cast h2
      _ = ((⌊𝒮⌋₊ + 1) * (⌊𝒯⌋₊ + 1) : ℝ) := by push_cast; ring
      _ ≤ 𝒟 0 := h1
  -- (vii) (E1) at `m = 0` contradicts `(Sq 0 + 1) * (Tq 0 + 1) ≤ 𝒟 0` since `r ≥ 2`, `𝒟 0 ≥ 1`.
  have hE1' : ((r : ℝ) + 1) * 𝒟 0 < ((Sq 0 + 1) * (Tq 0 + 1) : ℝ) := by
    rw [Nat.choose_one_right] at hE1e0
    calc ((r : ℝ) + 1) * 𝒟 0 < ((Sq 0 : ℝ) + 1) * ((Tq 0 + 1 : ℕ) : ℝ) := hE1e0
      _ = ((Sq 0 + 1) * (Tq 0 + 1) : ℝ) := by push_cast; ring
  nlinarith [hE1', hle, h𝒟0, hr]

end Work.BW

end

/- SOURCE: Submission.Work.BW.zeroest_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary definitions for `Work.BW.zero_estimate_stepwise` (Philippon's stepwise zero
estimate, P86*).

We collect the small combinatorial objects that the zero estimate needs:

* `boxIdx N D` — the box of exponent vectors `∏_{i : Fin N} [0, D_{i+1}]` in the torus
  directions;
* `numTheta N D θ` — the number of distinct monomial characters `θ^b`, `b ∈ boxIdx N D`;
* `cycPoint θ s` — the point `s·γ = ptTheta θ s` of `G = G_a × G_m^N`, and `cycSet θ` — the
  semigroup `{s·γ : s ∈ ℕ}`.

These are the only "new" objects: everything else is from `Defs`/`DefsMult`. -/

namespace Work.BW

/-- The box of exponent vectors `∏_{i : Fin N} [0, D_{i+1}]` in the torus directions. -/
noncomputable def boxIdx (N : ℕ) (D : Fin (N + 1) → ℕ) : Finset (Fin N → ℕ) :=
  ((Finset.univ : Finset (Fin N)).pi (fun i => Finset.range (D i.succ + 1))).image
    (fun g => fun i => g i (Finset.mem_univ i))

/-- The number of distinct monomial characters `θ^b` with `b ∈ boxIdx N D`. -/
noncomputable def numTheta (N : ℕ) (D : Fin (N + 1) → ℕ) (θ : Fin N → ℂ) : ℕ :=
  (boxIdx N D).image (fun b => ∏ i, θ i ^ (b i)) |>.card

/-- The semigroup `{s · γ : s ∈ ℕ}` inside `G = G_a × G_m^N`, where `s·γ = ptTheta θ s`. -/
def cycSet (N : ℕ) (θ : Fin N → ℂ) : Set (Fin (N + 1) → ℂ) :=
  Set.range (ptTheta θ)

/-- The exponent vector of `P` is contained in the box `∏_{i} [0, D_i]`: the monomials of `P`
with non-zero coefficient, projected. -/
noncomputable def suppIdx {N : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ) : Finset (Fin (N + 1) → ℕ) :=
  P.support.image fun s => fun i => s i

lemma boxIdx_card_le (N : ℕ) (D : Fin (N + 1) → ℕ) :
    (boxIdx N D).card ≤ ∏ i : Fin N, (D i.succ + 1) := by
  classical
  unfold boxIdx
  refine le_trans (Finset.card_image_le) (le_of_eq ?_)
  rw [Finset.card_pi]
  simp [Finset.card_range]

lemma numTheta_le (N : ℕ) (D : Fin (N + 1) → ℕ) (θ : Fin N → ℂ) :
    numTheta N D θ ≤ ∏ i : Fin N, (D i.succ + 1) :=
  le_trans (Finset.card_image_le) (boxIdx_card_le N D)

/-- For `ε = false` the class-count `cardMod` is just `S + 1`: the first coordinate identifies the
class. -/
lemma cardMod_false {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ) (S : ℕ) :
    cardMod false M θ S = S + 1 := by
  classical
  unfold cardMod
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have h1 : ((a : ℂ)) = ((b : ℂ)) := congrArg Prod.fst h
    exact Nat.cast_injective h1

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_det_submatrix_ne_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If the columns of `A` indexed by the finset `J` are linearly independent, then the `ρ × ρ`
minor of `A` on the columns `J` (read in increasing order) does not vanish. -/
theorem det_submatrix_ne_zero_of_linearIndepOn {K : Type*} [Field K] {ρ r : ℕ}
    (A : Matrix (Fin ρ) (Fin r) K) (J : Finset (Fin r)) (hJ : J.card = ρ)
    (h : LinearIndepOn K A.col (↑J)) :
    (A.submatrix id (J.orderEmbOfFin hJ)).det ≠ 0 := by
  have hli : LinearIndependent K
      (A.col ∘ (J.orderEmbOfFin hJ : Fin ρ → Fin r)) := by
    have hmain : LinearIndependent K
        ((fun x : ↥J => A.col (x : Fin r)) ∘ (J.orderIsoOfFin hJ : Fin ρ → ↥J)) :=
      h.comp (J.orderIsoOfFin hJ) (J.orderIsoOfFin hJ).injective
    have key : (A.col ∘ (J.orderEmbOfFin hJ : Fin ρ → Fin r))
        = ((fun x : ↥J => A.col (x : Fin r)) ∘ (J.orderIsoOfFin hJ : Fin ρ → ↥J)) := by
      funext i
      exact congrArg A.col (Finset.coe_orderIsoOfFin_apply J hJ i).symm
    rw [key]
    exact hmain
  have hcol : (A.submatrix id (J.orderEmbOfFin hJ)).col
      = A.col ∘ (J.orderEmbOfFin hJ : Fin ρ → Fin r) := rfl
  have hns : (A.submatrix id (J.orderEmbOfFin hJ)).Nonsingular :=
    Matrix.Nonsingular.of_linearIndependent_col (by rw [hcol]; exact hli)
  exact Matrix.nonsingular_iff_det_ne_zero.mp hns

/-- If the rows of a `ρ × r` matrix over a field are linearly independent, then some `ρ` columns
give a nonvanishing `ρ × ρ` minor. -/
theorem exists_det_submatrix_ne_zero {K : Type*} [Field K] {ρ r : ℕ}
    (A : Matrix (Fin ρ) (Fin r) K) (h : LinearIndependent K A.row) :
    ∃ (J : Finset (Fin r)) (hJ : J.card = ρ),
      (A.submatrix id (J.orderEmbOfFin hJ)).det ≠ 0 := by
  have hrank : A.rank = ρ := by
    have := LinearIndependent.rank_matrix h
    simpa using this
  have hfin : Module.finrank K (Submodule.span K (Set.range A.col)) = ρ := by
    rw [← Matrix.rank_eq_finrank_span_cols A, hrank]
  obtain ⟨J, hJ, hli⟩ :=
    exists_finset_card_finrank_linearIndepOn (v := A.col) hfin
  exact ⟨J, hJ, det_submatrix_ne_zero_of_linearIndepOn A J hJ hli⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.cardMod_true_of_linearIndependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- Collision-free case `ε = true` with at least two independent rows: if `θ i = exp (ℓ i)` with
`ℓ₁,…,ℓ_N` `ℚ`-linearly independent and the rows of `M` are `ℚ`-linearly independent, then the
classes of `{0,…,S}·γ` modulo `G' = G_a × ker 𝒵` are pairwise distinct, so `cardMod` is `S + 1`.
(An integral relation `d·(row_j · ℓ) ∈ 2πiℤ` for two independent rows would eliminate `2πi` and
produce a nontrivial `ℚ`-relation among the `ℓᵢ`.) -/
theorem cardMod_true_of_linearIndependent {N ρ S : ℕ} (hρ : 2 ≤ ρ) (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) (ℓ : Fin N → ℂ)
    (hℓ : LinearIndependent ℚ ℓ) :
    cardMod true M (fun i => Complex.exp (ℓ i)) S = S + 1 := by
  classical
  unfold cardMod
  simp only [ite_true]
  rw [Finset.card_image_of_injOn]
  · simp
  · -- Injectivity: two indices `a ≠ b` in `{0,…,S}` never give the same class.
    intro a _ b _ hab
    by_contra hne
    -- the second components of the two classes agree
    have hfun : (fun j : Fin ρ => ∏ i, (Complex.exp (ℓ i)) ^ ((a : ℤ) * M j i))
        = (fun j : Fin ρ => ∏ i, (Complex.exp (ℓ i)) ^ ((b : ℤ) * M j i)) := by
      have := congrArg Prod.snd hab
      simpa using this
    set L : Fin ρ → ℂ := fun j => ∑ i, (M j i : ℂ) * ℓ i with hL
    -- the product over `i` evaluates to `exp (s * L j)`
    have hprod : ∀ (s : ℕ) (j : Fin ρ),
        ∏ i, (Complex.exp (ℓ i)) ^ ((s : ℤ) * M j i) = Complex.exp ((s : ℂ) * L j) := by
      intro s j
      simp only [hL]
      rw [Finset.prod_congr rfl (fun i _ => (Complex.exp_int_mul (ℓ i) ((s : ℤ) * M j i)).symm)]
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    have hfun' : ∀ j : Fin ρ, Complex.exp ((a : ℂ) * L j) = Complex.exp ((b : ℂ) * L j) := by
      intro j
      rw [← hprod a j, ← hprod b j]
      exact congrFun hfun j
    have hD : ((b : ℂ) - (a : ℂ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hne))
    -- consequently `exp ((b - a) * L j) = 1` for every `j`
    have hexp1 : ∀ j : Fin ρ, Complex.exp (((b : ℂ) - (a : ℂ)) * L j) = 1 := by
      intro j
      have h := hfun' j
      have hB : (b : ℂ) * L j = (a : ℂ) * L j + ((b : ℂ) - (a : ℂ)) * L j := by ring
      rw [hB, Complex.exp_add] at h
      refine mul_left_cancel₀ (Complex.exp_ne_zero ((a : ℂ) * L j)) ?_
      rw [mul_one]
      exact h.symm
    have hj0 : 0 < ρ := by omega
    have hj1 : 1 < ρ := by omega
    set j0 : Fin ρ := ⟨0, hj0⟩ with hj0def
    set j1 : Fin ρ := ⟨1, hj1⟩ with hj1def
    -- two independent rows give `(b - a) L j0 ∈ 2πiℤ` and `(b - a) L j1 ∈ 2πiℤ`
    obtain ⟨n0, hEn0⟩ := Complex.exp_eq_one_iff.mp (hexp1 j0)
    obtain ⟨n1, hEn1⟩ := Complex.exp_eq_one_iff.mp (hexp1 j1)
    -- eliminate `2πi` between the two relations
    have hrel : (n1 : ℂ) * L j0 - (n0 : ℂ) * L j1 = 0 := by
      have h : ((b : ℂ) - (a : ℂ)) * ((n1 : ℂ) * L j0 - (n0 : ℂ) * L j1) = 0 := by
        have e1 : ((b : ℂ) - (a : ℂ)) * ((n1 : ℂ) * L j0)
            = (n1 : ℂ) * (((b : ℂ) - (a : ℂ)) * L j0) := by ring
        have e2 : ((b : ℂ) - (a : ℂ)) * ((n0 : ℂ) * L j1)
            = (n0 : ℂ) * (((b : ℂ) - (a : ℂ)) * L j1) := by ring
        rw [mul_sub, e1, e2, hEn0, hEn1]
        ring
      exact (mul_eq_zero.mp h).resolve_left hD
    -- this is a rational relation among the `ℓᵢ`
    have hrel2 : ∑ i, ((n1 * M j0 i - n0 * M j1 i : ℤ) : ℂ) * ℓ i = 0 := by
      rw [← hrel]
      simp only [hL]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    have hcoeff : ∀ i, ((n1 * M j0 i - n0 * M j1 i : ℤ) : ℚ) = 0 := by
      intro i
      refine (Fintype.linearIndependent_iff.mp hℓ)
        (fun i => ((n1 * M j0 i - n0 * M j1 i : ℤ) : ℚ)) ?_ i
      rw [← hrel2]
      apply Finset.sum_congr rfl
      intro i _
      rw [Rat.smul_def]
      push_cast
      ring
    -- so the two rows are proportional over `ℚ`
    have hrows : (n1 : ℚ) • (fun i => (M j0 i : ℚ)) - (n0 : ℚ) • (fun i => (M j1 i : ℚ)) = 0 := by
      funext i
      have h := hcoeff i
      push_cast at h
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
    -- independence of the rows forces `n0 = n1 = 0`
    let f2 : Fin 2 → Fin ρ := ![j0, j1]
    have hf2 : Function.Injective f2 := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f2]
    have hpair : LinearIndependent ℚ (fun t : Fin 2 => (fun i => (M (f2 t) i : ℚ))) :=
      hM.comp f2 hf2
    have hsum2 : ∑ t : Fin 2, (if t = 0 then (n1 : ℚ) else -(n0 : ℚ)) •
        (fun i => (M (f2 t) i : ℚ)) = 0 := by
      have e0 : f2 0 = j0 := by simp [f2]
      have e1 : f2 1 = j1 := by simp [f2]
      rw [Fin.sum_univ_two, e0, e1]
      simpa [neg_smul, sub_eq_add_neg] using hrows
    have key := (Fintype.linearIndependent_iff.mp hpair)
      (fun t : Fin 2 => if t = 0 then (n1 : ℚ) else -(n0 : ℚ)) hsum2
    have hn1 : n1 = 0 := by
      have h := key 0
      simpa using h
    have hn0 : n0 = 0 := by
      have h := key 1
      have h' : -(n0 : ℚ) = 0 := by simpa using h
      have h'' : (n0 : ℚ) = 0 := neg_eq_zero.mp h'
      exact_mod_cast h''
    -- hence `L j0 = 0`, i.e. `∑ M j0 i * ℓ i = 0`, contradicting independence of the `ℓᵢ`
    have hL0 : L j0 = 0 := by
      have h : ((b : ℂ) - (a : ℂ)) * L j0 = 0 := by
        rw [hEn0, hn0]; simp
      exact (mul_eq_zero.mp h).resolve_left hD
    have hrow0 : (fun i => (M j0 i : ℚ)) = 0 := by
      funext i
      have e : ∑ i, (((M j0 i : ℤ)) : ℚ) • ℓ i = L j0 := by
        simp only [hL]
        apply Finset.sum_congr rfl
        intro i _
        rw [Rat.smul_def]
        push_cast
        ring
      have hsum3 : ∑ i, (((M j0 i : ℤ)) : ℚ) • ℓ i = 0 := by rw [e, hL0]
      exact (Fintype.linearIndependent_iff.mp hℓ) (fun i => ((M j0 i : ℤ) : ℚ)) hsum3 i
    exact hM.ne_zero j0 hrow0

end Work.BW

end

/- SOURCE: Submission.Work.BW.ratSpan_saturation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Saturation of the row lattice (Baker–Wüstholz).** If the rows of the integer matrix `M` form a
primitive system -- `ℚ`-linearly independent with `ℤ`-span saturated in `ℤ^N` -- then the vector
`u : ℤ^N` lies in the `ℤ`-span of the rows as soon as its image in `ℚ^N` lies in the `ℚ`-span of
the rows. Contrapositively, an integral vector outside the row lattice is not in the rational row
space. This is the linear-algebra fact behind the saturation hypothesis in `PrimSys`. -/
lemma ratSpan_saturation {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (u : Fin N → ℤ)
    (hu : ¬ ∃ c : Fin ρ → ℤ, ∀ i, u i = ∑ j, c j * M j i) :
    (fun i => (u i : ℚ)) ∉ Submodule.span ℚ (Set.range (fun j => fun i => (M j i : ℚ))) := by
  classical
  intro hu0
  -- Extract a rational representation `u = ∑ q_j M_j`.
  rw [Submodule.mem_span_range_iff_exists_fun ℚ] at hu0
  obtain ⟨q, hq⟩ := hu0
  have hqc : ∀ i, ∑ j, q j * (M j i : ℚ) = (u i : ℚ) := by
    intro i
    have h := congr_fun hq i
    simpa using h
  -- A common denominator for the coefficients `q j`.
  let m0 : ℕ := ∏ j, (q j).den
  have hm0ne : m0 ≠ 0 := by
    dsimp only [m0]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => Rat.den_nz _)
  -- Rescale the coefficients to integers.
  let a : Fin ρ → ℤ := fun j => ((m0 / (q j).den : ℕ) : ℤ) * (q j).num
  have haq : ∀ j, (a j : ℚ) = (((m0 : ℤ) : ℚ)) * q j := by
    intro j
    have hdvd : (q j).den ∣ m0 := by
      dsimp only [m0]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hsplit : (((m0 : ℤ) : ℚ)) = ((m0 / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) := by
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    calc (a j : ℚ) = ((m0 / (q j).den : ℕ) : ℚ) * ((q j).num : ℚ) := by
          simp only [a]; rw [Int.cast_mul, Int.cast_natCast]
      _ = ((m0 / (q j).den : ℕ) : ℚ) * (((q j).den : ℚ) * q j) := by rw [Rat.den_mul_eq_num]
      _ = (((m0 : ℤ) : ℚ)) * q j := by rw [hsplit]; ring
  -- Thus `m0 • u` is an integral combination of the rows.
  have key : (m0 : ℤ) • u = ∑ j, a j • M j := by
    funext i
    rw [Pi.smul_apply, Finset.sum_apply]
    change (m0 : ℤ) * u i = ∑ j, a j * M j i
    refine Int.cast_injective (α := ℚ) ?_
    show (((m0 : ℤ) * u i : ℤ) : ℚ) = ((∑ j, a j * M j i : ℤ) : ℚ)
    rw [Int.cast_mul, Int.cast_sum]
    rw [← hqc i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, haq j]
    ring
  have hmem : (m0 : ℤ) • u ∈ Submodule.span ℤ (Set.range M) := by
    rw [key]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ (a j)
      (Submodule.subset_span (Set.mem_range_self j)))
  -- Saturation upgrades `m0 • u ∈ 𝒵` to `u ∈ 𝒵`.
  have hspan : u ∈ Submodule.span ℤ (Set.range M) :=
    hM.2 u (m0 : ℤ) (Nat.cast_ne_zero.mpr hm0ne) hmem
  rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hspan
  obtain ⟨c, hc⟩ := hspan
  exact hu ⟨c, fun i => by
    have h := congr_fun hc i
    simp only [Pi.smul_apply, Finset.sum_apply] at h
    exact h.symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.cardMod_true_rank_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- **From `PrimSys` to an integral multiple.**  If `M : Fin 1 → Fin N → ℤ` is a primitive system
(the single row is non-zero and its `ℤ`-span is saturated in `ℤ^N`) and the integral vector `B`
lies in the rational span of that row, then `B` is an integral multiple of the row. -/
private theorem bwLocal551_cmtrue_prim_row_int_multiple {N : ℕ} (M : Fin 1 → Fin N → ℤ) (hM : PrimSys M)
    (B : Fin N → ℤ) (hB : B ≠ 0)
    (hBM : (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ))) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ i, B i = k * M 0 i := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 1 → ℤ, ∀ i, B i = ∑ j, c j * M j i := by
    by_contra hc
    exact ratSpan_saturation M hM B hc hBM
  refine ⟨c 0, ?_, ?_⟩
  · intro h0
    apply hB
    funext i
    have h := hc i
    rw [Fin.sum_univ_one, h0] at h
    simpa using h
  · intro i
    have h := hc i
    rwa [Fin.sum_univ_one] at h

/-- **Non-vanishing of an integer combination.**  A non-trivial integral combination of
`ℚ`-linearly independent complex numbers is non-zero. -/
private lemma bwLocal551_cmtrue_linIndep_sum_ne_zero {N : ℕ} (ℓ : Fin N → ℂ) (hℓ : LinearIndependent ℚ ℓ)
    (x : Fin N → ℤ) (hx : x ≠ 0) : ∑ i, (x i : ℂ) * ℓ i ≠ 0 := by
  intro h
  rw [Fintype.linearIndependent_iff] at hℓ
  have hsum : ∑ i : Fin N, ((x i : ℚ) • ℓ i) = 0 := by
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
  have hall := hℓ (fun i => (x i : ℚ)) hsum
  exact hx (funext fun i => by exact_mod_cast hall i)

/-- **Products of exponentials.**  For integer exponents, a product of powers of `exp (ℓ i)`
collapses into a single exponential whose argument is the corresponding integral combination. -/
private lemma bwLocal551_cmtrue_prod_exp_zpow {N : ℕ} (ℓ : Fin N → ℂ) (c : ℤ) (x : Fin N → ℤ) :
    ∏ i, (Complex.exp (ℓ i)) ^ (c * x i) = Complex.exp ((c : ℂ) * ∑ i, (x i : ℂ) * ℓ i) := by
  have h1 : ∀ i, (Complex.exp (ℓ i)) ^ (c * x i) = Complex.exp (((c * x i : ℤ) : ℂ) * ℓ i) :=
    fun i => (Complex.exp_int_mul (ℓ i) (c * x i)).symm
  rw [Finset.prod_congr rfl (fun i _ => h1 i), ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)

/-- Norm computation: `‖n · 2πi‖ = 2π · |n|`. -/
private lemma bwLocal551_cmtrue_norm_int_mul_two_pi (n : ℤ) :
    ‖(n : ℂ) * (2 * ↑Real.pi * Complex.I)‖ = 2 * Real.pi * |(n : ℝ)| := by
  rw [Complex.norm_mul, Complex.norm_intCast]
  have h2 : ‖(((2 : ℂ) * ↑Real.pi) * Complex.I)‖ = 2 * Real.pi := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_two,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [h2]
  ring

/-- Collision-free case `ε = true` with `ρ = 1`: if `θ i = exp (ℓ i)` with `ℓ` `ℚ`-linearly
independent, `B` is a non-zero integral vector whose `ℚ`-span contains the single row of `M`,
`PrimSys M` holds (so the row is primitive and `B` is an integral multiple of it), and
`‖∑ Bᵢℓᵢ‖ < π/𝒮` with `S ≤ 𝒮`, then no two of `0,…,S` are congruent modulo `G' = G_a × ker 𝒵`,
so `cardMod true M θ S = S + 1`. -/
theorem cardMod_true_rank_one {N S : ℕ} (M : Fin 1 → Fin N → ℤ) (hM : PrimSys M)
    (B : Fin N → ℤ) (hB : B ≠ 0)
    (hBM : (fun i => (B i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)))
    (ℓ : Fin N → ℂ) (hℓ : LinearIndependent ℚ ℓ) (𝒮 : ℝ) (hSpos : 0 < 𝒮)
    (hS : (S : ℝ) ≤ 𝒮) (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮) :
    cardMod true M (fun i => Complex.exp (ℓ i)) S = S + 1 := by
  classical
  -- `B = k · (row 0)` with `k ≠ 0`, so `‖Λ'‖ ≤ ‖Λ‖` where `Λ' = ∑ M₀ᵢℓᵢ`.
  obtain ⟨k, hk0, hkB⟩ := bwLocal551_cmtrue_prim_row_int_multiple M hM B hB hBM
  have hM0 : M 0 ≠ 0 := by
    intro h
    exact hB (by funext i; rw [hkB i, congrFun h i]; simp)
  -- `Λ' ≠ 0`: otherwise `∑ M₀ᵢℓᵢ = 0` is a non-trivial rational relation among the `ℓᵢ`.
  have hΛne : (∑ i, (M 0 i : ℂ) * ℓ i) ≠ 0 :=
    bwLocal551_cmtrue_linIndep_sum_ne_zero ℓ hℓ (M 0) hM0
  have hsum : (∑ i, (B i : ℂ) * ℓ i) = (k : ℂ) * ∑ i, (M 0 i : ℂ) * ℓ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hkB i]
    push_cast
    ring
  have hkn : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hk0
  have hΛbound : ‖∑ i, (M 0 i : ℂ) * ℓ i‖ < Real.pi / 𝒮 := by
    have h1 : ‖∑ i, (M 0 i : ℂ) * ℓ i‖ ≤ ‖∑ i, (B i : ℂ) * ℓ i‖ := by
      rw [hsum, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hkn
    linarith [hΛ]
  -- The classes of `0,…,S` are pairwise distinct.
  have hinj : Set.InjOn
      (fun s : ℕ => ((0 : ℂ), fun j : Fin 1 => ∏ i, (Complex.exp (ℓ i)) ^ ((s : ℤ) * M j i)))
      (Finset.range (S + 1)) := by
    intro s hs t ht hst
    by_contra hne
    have h2 : ∏ i, (Complex.exp (ℓ i)) ^ ((s : ℤ) * M 0 i)
        = ∏ i, (Complex.exp (ℓ i)) ^ ((t : ℤ) * M 0 i) := by
      have h := congrFun (congrArg Prod.snd hst) 0
      simpa using h
    rw [bwLocal551_cmtrue_prod_exp_zpow ℓ (s : ℤ) (M 0), bwLocal551_cmtrue_prod_exp_zpow ℓ (t : ℤ) (M 0)] at h2
    -- `exp (s Λ') = exp (t Λ')`, so `(s - t) Λ' ∈ 2πiℤ`.
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    have hct : ((((s : ℤ) - (t : ℤ) : ℤ)) : ℂ) = ((s : ℤ) : ℂ) - ((t : ℤ) : ℂ) := by
      push_cast; ring
    have hcne : ((((s : ℤ) - (t : ℤ) : ℤ)) : ℂ) ≠ 0 := by
      intro h
      rw [hct, sub_eq_zero] at h
      have h3 : (s : ℤ) = (t : ℤ) := by exact_mod_cast h
      exact hne (Nat.cast_injective h3)
    have hkey : ((((s : ℤ) - (t : ℤ) : ℤ)) : ℂ) * (∑ i, (M 0 i : ℂ) * ℓ i) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : (((s : ℤ) : ℂ) - ((t : ℤ) : ℂ)) * (∑ i, (M 0 i : ℂ) * ℓ i)
          = ((s : ℤ) : ℂ) * (∑ i, (M 0 i : ℂ) * ℓ i)
            - ((t : ℤ) : ℂ) * (∑ i, (M 0 i : ℂ) * ℓ i) := by ring
      rw [hct, h1, hn]
      ring
    by_cases hn0 : n = 0
    · -- the integral multiple vanishes, forcing `Λ' = 0`
      apply hΛne
      rw [hn0, Int.cast_zero, zero_mul] at hkey
      exact (mul_eq_zero.mp hkey).resolve_left hcne
    · -- otherwise `‖(s-t)Λ'‖ ≥ 2π > π ≥ ‖(s-t)Λ'‖`
      have hge : (2 * Real.pi) ≤
          ‖((((s : ℤ) - (t : ℤ) : ℤ)) : ℂ) * (∑ i, (M 0 i : ℂ) * ℓ i)‖ := by
        rw [hkey, bwLocal551_cmtrue_norm_int_mul_two_pi n]
        have h1 : (1 : ℝ) ≤ |((n : ℝ))| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.pi_pos]
      have hle : ‖((((s : ℤ) - (t : ℤ) : ℤ)) : ℂ) * (∑ i, (M 0 i : ℂ) * ℓ i)‖ ≤ Real.pi := by
        rw [norm_mul, Complex.norm_intCast]
        have hsle : (s : ℝ) ≤ (S : ℝ) := by
          have h := Finset.mem_range.mp hs
          exact_mod_cast Nat.lt_succ_iff.mp h
        have htle : (t : ℝ) ≤ (S : ℝ) := by
          have h := Finset.mem_range.mp ht
          exact_mod_cast Nat.lt_succ_iff.mp h
        have hcle : |((((s : ℤ) - (t : ℤ) : ℤ)) : ℝ)| ≤ (S : ℝ) := by
          have hcr : ((((s : ℤ) - (t : ℤ) : ℤ)) : ℝ) = (s : ℝ) - (t : ℝ) := by
            push_cast; ring
          rw [hcr, abs_sub_le_iff]
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          exact ⟨by linarith, by linarith⟩
        calc |((((s : ℤ) - (t : ℤ) : ℤ)) : ℝ)| * ‖∑ i, (M 0 i : ℂ) * ℓ i‖
            ≤ (S : ℝ) * ‖∑ i, (M 0 i : ℂ) * ℓ i‖ :=
              mul_le_mul_of_nonneg_right hcle (norm_nonneg _)
          _ ≤ (S : ℝ) * (Real.pi / 𝒮) :=
              mul_le_mul_of_nonneg_left hΛbound.le (Nat.cast_nonneg S)
          _ ≤ Real.pi := by
              have h1 : (S : ℝ) / 𝒮 ≤ 1 := (div_le_one hSpos).mpr hS
              have h2 : (S : ℝ) * (Real.pi / 𝒮) = Real.pi * ((S : ℝ) / 𝒮) := by ring
              rw [h2]
              calc Real.pi * ((S : ℝ) / 𝒮) ≤ Real.pi * 1 :=
                    mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
                _ = Real.pi := by ring
      linarith [hge, hle, Real.pi_pos]
  rw [cardMod]
  simp only [ite_true]
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

end Work.BW

end

/- SOURCE: Submission.Work.BW.int_mem_span_of_mem_span_rat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Saturation, in the form used by `multiplicity_prop`: an integral vector in the `ℚ`-span of
the rows of a primitive system already lies in their `ℤ`-span. (Clear denominators: `N • B` is a
`ℤ`-combination of the rows for some `N ≠ 0`, and `PrimSys M` says `ℤ span` is saturated.
`Work.BW.ratSpan_saturation` in `Submission/Work/BW/ratSpan_saturation.lean` is the contrapositive,
so the proof should be a few lines from it.) -/
theorem int_mem_span_of_mem_span_rat {ρ r : ℕ} {M : Fin ρ → Fin r → ℤ} (hM : PrimSys M)
    {B : Fin r → ℤ}
    (hBM : (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ))) :
    B ∈ Submodule.span ℤ (Set.range M) := by
  by_contra hB
  apply ratSpan_saturation M hM B _ hBM
  rintro ⟨c, hc⟩
  apply hB
  rw [Submodule.mem_span_range_iff_exists_fun ℤ]
  refine ⟨c, ?_⟩
  funext i
  simpa [Finset.sum_apply, Pi.smul_apply] using (hc i).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.cast_mem_span_rat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The integral span of the rows of `M` maps into the `ℚ`-span of the cast rows (an integral
combination is a rational combination). Proof: `Submodule.span_induction` on the membership, each
generator being `Submodule.subset_span (Set.mem_range_self j)`, the `smul` step using
`((c • a) i : ℚ) = (c : ℚ) • (a i : ℚ)`. -/
theorem cast_mem_span_rat {ρ r : ℕ} (M : Fin ρ → Fin r → ℤ) {x : Fin r → ℤ}
    (hx : x ∈ Submodule.span ℤ (Set.range M)) :
    (fun i => (x i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span (Set.mem_range_self j)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
    simp only [Pi.add_apply, Int.cast_add]
    exact Submodule.add_mem _ iha ihb
  | smul c a _ iha =>
    have h : (fun i => ((c • a) i : ℚ)) = (c : ℚ) • (fun i => (a i : ℚ)) := by
      funext i; simp
    rw [h]
    exact Submodule.smul_mem _ _ iha

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiplicity_engine -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The exclusion table and the transfer for `multiplicity_prop` (BW §10)

This file contains the *engine* of `Work.BW.multiplicity_prop`: given the output of
`zero_estimate_stepwise` (a connected subgroup `G' = G_a^ε × ker 𝒵` of codimension `k`, a step
`m` and Philippon's inequality), together with the exclusion conditions (E0)–(E3), it produces
the theorem's conclusion — or a contradiction.

The engine is stated in the dimension `N` in which the zero estimate is applied, with the
conclusion measured against the ambient dimension `r ≥ N` (the `(N+1)!` of the zero estimate is
compared with the `(r+1)!` of `constA`/`constB` through `Nat.descFactorial_le`). For the
non-degenerate application `N = r` and `δ = 𝒟`; for the partially degenerate application
`N = N' < r` and `δ = 𝒟 ∘ liftIdx σ`.
-/

namespace Work.BW

open scoped BigOperators

/-! ## Small sequence/monotonicity helpers -/

/-- A sequence that does not increase at every step is nonincreasing on `{0,…,r}`. -/
lemma anti_of_step {r : ℕ} {f : ℕ → ℕ} (hf : ∀ m, m < r → f (m + 1) ≤ f m) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ r → f j ≤ f i := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | step h ih => intro hj; exact le_trans (hf _ (by omega)) (ih (by omega))

/-- `Sq (k-1) + 1 ≤ Sq m + 1` for `m + 1 ≤ k ≤ r`. -/
lemma sq_le_succ {r : ℕ} {Sq : ℕ → ℕ} (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m)
    {m k : ℕ} (hm : m + 1 ≤ k) (hk : k ≤ r) : Sq (k - 1) + 1 ≤ Sq m + 1 := by
  exact Nat.succ_le_succ (anti_of_step hSa (by omega) (by omega))

/-- `C(Tq (k-1) + k-1, k-1) ≤ C(Tq m + k-1, k-1)` for `m + 1 ≤ k ≤ r`. -/
lemma choose_mono_top {r : ℕ} {Tq : ℕ → ℕ} (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
    {m k : ℕ} (hm : m + 1 ≤ k) (hk : k ≤ r) :
    (Tq (k - 1) + (k - 1)).choose (k - 1) ≤ (Tq m + (k - 1)).choose (k - 1) := by
  have h3 : Tq (k - 1) ≤ Tq m := anti_of_step hTa (by omega) (by omega)
  exact Nat.choose_le_choose (k - 1) (Nat.add_le_add_right h3 (k - 1))

/-- Pascal comparison: `C(N₂, k-1) ≤ C(N₁, k)` when `N₂ + 1 ≤ N₁` and `1 ≤ k`. -/
lemma choose_le_choose_of_lt (N₁ N₂ k : ℕ) (h : N₂ + 1 ≤ N₁) (hk : 1 ≤ k) :
    N₂.choose (k - 1) ≤ N₁.choose k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : N₂.choose k' ≤ (N₁ - 1).choose k' := Nat.choose_le_choose k' (by omega)
  have h2 : (N₁ - 1).choose k' ≤ N₁.choose (k' + 1) := by
    cases N₁ with
    | zero => omega
    | succ n =>
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ]
        omega
  exact le_trans h1 h2

/-- `n! = (n-k)! * n.descFactorial k` for `k ≤ n`. -/
lemma factorial_eq_factorial_mul_descFactorial {n k : ℕ} (hk : k ≤ n) :
    n.factorial = (n - k).factorial * n.descFactorial k :=
  (Nat.factorial_mul_descFactorial hk).symm

/-- `∏ i, f i = (∏ i ∈ J, f i) * (∏ i ∈ Jᶜ, f i)`. -/
lemma prod_split {N : ℕ} (f : Fin N → ℝ) (J : Finset (Fin N)) :
    ∏ i : Fin N, f i = (∏ i ∈ J, f i) * (∏ i ∈ Jᶜ, f i) := by
  classical
  have h := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin N))
    (fun i => i ∈ J) f
  have h1 : (Finset.univ.filter fun i : Fin N => i ∈ J) = J := by ext i; simp
  have h2 : (Finset.univ.filter fun i : Fin N => ¬ (i ∈ J)) = Jᶜ := by ext i; simp
  rw [h1, h2] at h
  exact h.symm

/-- `cardMod` is at least `1`. -/
lemma one_le_cardMod {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ) (S : ℕ) :
    1 ≤ cardMod ε M θ S := by
  have hmem : ((if ε then (0 : ℂ) else (S : ℂ)),
      fun j : Fin ρ => ∏ i, θ i ^ ((S : ℤ) * M j i)) ∈
      (Finset.range (S + 1)).image
        (fun s : ℕ => ((if ε then (0 : ℂ) else (s : ℂ)),
          fun j : Fin ρ => ∏ i, θ i ^ ((s : ℤ) * M j i))) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_range.mpr (Nat.lt_succ_self S), rfl⟩
  have hne : ((Finset.range (S + 1)).image
        (fun s : ℕ => ((if ε then (0 : ℂ) else (s : ℂ)),
          fun j : Fin ρ => ∏ i, θ i ^ ((s : ℤ) * M j i)))).card ≠ 0 :=
    Finset.card_ne_zero_of_mem hmem
  simpa only [cardMod] using Nat.one_le_iff_ne_zero.mpr hne

/-- `a ≤ b → 0 ≤ c → a * c ≤ b * c` for `ℝ` (which has no `MulLeftMono`). -/
lemma mul_le_mul_of_nonneg_rightℝ {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  nlinarith [h, hc]

/-- `a ≤ b → 0 ≤ c → c * a ≤ c * b` for `ℝ`. -/
lemma mul_le_mul_of_nonneg_leftℝ {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  nlinarith [h, hc]

/-- `a ≤ b → c ≤ d → 0 ≤ a → 0 ≤ c → a * c ≤ b * d` for `ℝ`. -/
lemma mul_le_mulℝ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : 0 ≤ a) (h4 : 0 ≤ c) :
    a * c ≤ b * d := by
  nlinarith [h1, h2, h3, h4]

/-- A single term of a sum is at most the sum. -/
lemma sq_le_sum {N m : ℕ} (Sq : ℕ → ℕ) (hm : m ≤ N) :
    Sq m ≤ ∑ k ∈ Finset.range (N + 1), Sq k :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- Some `ρ`-element set of columns carries a non-zero minor. -/
lemma exists_minorJ_ne_zero {ρ N : ℕ} (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    ∃ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 := by
  obtain ⟨J, hJ, hdet⟩ :=
    exists_det_submatrix_ne_zero (K := ℚ) (A := fun j i => (M j i : ℚ)) hM
  refine ⟨J, hJ, fun h0 => hdet ?_⟩
  have hcast : ((minorJ M J hJ : ℤ) : ℚ) =
      (Matrix.submatrix (fun j i => (M j i : ℚ)) id (J.orderEmbOfFin hJ)).det := by
    have h1 : ((minorJ M J hJ : ℤ) : ℚ) =
        (Matrix.map (fun a b : Fin ρ => M a (J.orderEmbOfFin hJ b)) (fun z : ℤ => (z : ℚ))).det :=
      Int.cast_det _
    rw [h1]
    rfl
  rw [← hcast]
  simp [h0]

/-- A non-zero integer has absolute value at least one. -/
lemma one_le_abs_int {n : ℤ} (h : n ≠ 0) : (1 : ℤ) ≤ |n| := by
  rcases lt_or_gt_of_ne h.symm with hgt | hlt
  · rw [abs_of_pos hgt]; omega
  · rw [abs_of_neg hlt]; omega

/-! ## The hypothesis package -/

/-- The data consumed by the exclusion table: the degree bounds `δ` in the dimension `N` in which
the zero estimate is applied, the budgets `𝒮`, the step sequences `Sq`/`Tq`, the exclusion
conditions (E0)–(E3), and the logarithmic-form data `B`, `ℓ`. -/
structure ZEData (N r : ℕ) where
  hNr : N ≤ r
  hr : 2 ≤ r
  δ : Fin (N + 1) → ℝ
  hδnn : ∀ i, 0 ≤ δ i
  hδ0 : 1 ≤ δ 0
  hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊
  𝒮 : ℝ
  hSpos : 0 < 𝒮
  Sq : ℕ → ℕ
  Tq : ℕ → ℕ
  hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m
  hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m
  hSsum : ((∑ m ∈ Finset.range (N + 1), Sq m : ℕ) : ℝ) ≤ 𝒮
  hE0 : ∀ j : Fin N, ((r : ℝ) + 1) * δ j.succ < (Tq 0 : ℝ) + 1
  hE1 : ∀ m, m < r → ∀ e : Fin (N + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ)
  hE2 : N = r → ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) <
      ((Sq N : ℝ) + 1) * ((Tq N + N).choose N : ℝ)
  hE3 : N = r → ((N + 1).factorial : ℝ) * ∏ i : Fin N, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) <
      ((Sq (N - 1) : ℝ) + 1) * ((Tq (N - 1) + (N - 1)).choose (N - 1) : ℝ)
  B : Fin N → ℤ
  hB : B ≠ 0
  ℓ : Fin N → ℂ
  hℓ : LinearIndependent ℚ ℓ
  hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮
/-! ## Cancellation of the zero estimate's inequality -/

/-- **Case `ε = true`.** If the zero estimate's inequality is read at `L = j` and step `m ≥ i`,
then it dominates

`(Sq i + 1) · C(Tq i + j, j) · |Δ_J| ≤ (N+1).descFactorial ρ · ∏_{i∈J} Dd_{i+1}`,

for every `J` with non-vanishing minor. (`i = j = ρ-1` is the transfer, `i = ρ-1, j = ρ` the
transversal exclusion.) -/
lemma ze_cancel_true {N r : ℕ} (D : ZEData N r) (ρ i j : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hL : L = j) (hmi : m ≤ i) (hiN : i ≤ N) (hρN : ρ ≤ N)
    (hcard : D.Sq m + 1 ≤ cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ))
    (J : Finset (Fin N)) (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)| ≤
      ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
  classical
  have hCr : ((D.Tq i + j).choose j : ℝ) ≤ ((D.Tq m + L).choose L : ℝ) := by
    have h1 : D.Tq i ≤ D.Tq m := anti_of_step D.hTa hmi hiN
    have h2 : (D.Tq i + j).choose j ≤ (D.Tq m + L).choose L := by
      rw [hL]
      exact Nat.choose_le_choose j (Nat.add_le_add_right h1 j)
    exact_mod_cast h2
  have hS : (D.Sq i : ℝ) + 1 ≤ (D.Sq m : ℝ) + 1 := by
    have h1 : D.Sq i ≤ D.Sq m := anti_of_step D.hSa hmi hiN
    exact_mod_cast Nat.succ_le_succ h1
  have hze := hineq J hJ hΔ
  try simp only [mul_one, one_mul] at hze
  have hPCpos : (0 : ℝ) < ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊D.δ i.succ⌋₊ := D.hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊D.δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊D.δ i⌋₊ : ℕ) : ℝ) =
      ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) J]
    ring
  have hfact : ((N + 1).factorial : ℝ) =
      ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ) (by omega)
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hstep : (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
      (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      ≤ ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
    calc (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
          (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
        ≤ (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
            (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_rightℝ (mul_le_mulℝ hS hCr (by positivity) (by positivity))
          positivity
      _ ≤ (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
            ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - ρ).factorial : ℝ) *
              |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) := by
          have h1 : (D.Sq m : ℝ) + 1 ≤
              (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) := by
            exact_mod_cast hcard
          calc (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
                (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
              = ((D.Sq m : ℝ) + 1) * (((D.Tq m + L).choose L : ℝ) *
                  ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
            _ ≤ (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
                  ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - ρ).factorial : ℝ) *
                    |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                    (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_rightℝ h1 (by positivity)
      _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
          calc _ = (((D.Tq m + L).choose L : ℕ) : ℝ) *
                (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
                ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by ring
            _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := hze
      _ = ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
            (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          rw [hfact, hprod] <;> try ring
  have hdivpos : (0 : ℝ) < ((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
      (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    refine mul_pos (mul_pos ?_ ?_) hPCpos
    · exact_mod_cast Nat.factorial_pos _
    · exact_mod_cast (by have h := D.hδ1 0; omega : (0 : ℕ) < ⌊D.δ 0⌋₊)
  refine le_of_mul_le_mul_right ?_ hdivpos
  calc ((((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)|) *
        (((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      = (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
        (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
    _ ≤ ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := hstep
    _ = (((N + 1).descFactorial ρ : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) *
        (((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring

/-- **Case `ε = false`.** Same cancellation; the factor `Dd₀` survives on the right. -/
lemma ze_cancel_false {N r : ℕ} (D : ZEData N r) (ρ i j : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hL : L = j) (hmi : m ≤ i) (hiN : i ≤ N) (hρN : ρ ≤ N)
    (hcard : D.Sq m + 1 ≤ cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        1 * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ))
    (J : Finset (Fin N)) (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)| ≤
      ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
  classical
  have hCr : ((D.Tq i + j).choose j : ℝ) ≤ ((D.Tq m + L).choose L : ℝ) := by
    have h1 : D.Tq i ≤ D.Tq m := anti_of_step D.hTa hmi hiN
    have h2 : (D.Tq i + j).choose j ≤ (D.Tq m + L).choose L := by
      rw [hL]
      exact Nat.choose_le_choose j (Nat.add_le_add_right h1 j)
    exact_mod_cast h2
  have hS : (D.Sq i : ℝ) + 1 ≤ (D.Sq m : ℝ) + 1 := by
    have h1 : D.Sq i ≤ D.Sq m := anti_of_step D.hSa hmi hiN
    exact_mod_cast Nat.succ_le_succ h1
  have hze := hineq J hJ hΔ
  try simp only [mul_one, one_mul] at hze
  have hPCpos : (0 : ℝ) < ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊D.δ i.succ⌋₊ := D.hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊D.δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊D.δ i⌋₊ : ℕ) : ℝ) =
      ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) J]
    ring
  have hfact : ((N + 1).factorial : ℝ) =
      ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ + 1) (by omega)
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hstep : (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
      (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      ≤ ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
    calc (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
          (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
            (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
        ≤ (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
            (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_rightℝ (mul_le_mulℝ hS hCr (by positivity) (by positivity))
          positivity
      _ ≤ (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
            ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - (ρ + 1)).factorial : ℝ) *
              |(minorJ M J hJ : ℝ)| *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) := by
          have h1 : (D.Sq m : ℝ) + 1 ≤
              (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) := by
            exact_mod_cast hcard
          calc (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
                (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
              = ((D.Sq m : ℝ) + 1) * (((D.Tq m + L).choose L : ℝ) *
                  ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
            _ ≤ (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
                  ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - (ρ + 1)).factorial : ℝ) *
                    |(minorJ M J hJ : ℝ)| *
                    (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_rightℝ h1 (by positivity)
      _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
          calc _ = (((D.Tq m + L).choose L : ℕ) : ℝ) *
                (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
                ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by ring
            _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := hze
      _ = ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
            (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          rw [hfact, hprod] <;> try ring
  have hdivpos : (0 : ℝ) < ((N + 1 - (ρ + 1)).factorial : ℝ) *
      (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) hPCpos
  refine le_of_mul_le_mul_right ?_ hdivpos
  calc ((((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)|) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) * (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      = (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
    _ ≤ ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := hstep
    _ = (((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring

/-! ## The maximising minor and the transfer -/

/-- A non-zero integral minor has absolute value at least one. -/
lemma one_le_abs_minorJ {ρ N : ℕ} {M : Fin ρ → Fin N → ℤ} {J : Finset (Fin N)}
    {hJ : J.card = ρ} (hΔ : minorJ M J hJ ≠ 0) : (1 : ℝ) ≤ |(minorJ M J hJ : ℝ)| := by
  have h : (1 : ℤ) ≤ |minorJ M J hJ| := one_le_abs_int hΔ
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|minorJ M J hJ| : ℤ) : ℝ) := by exact_mod_cast h
  have h3 : ((1 : ℤ) : ℝ) ≤ |((minorJ M J hJ : ℤ) : ℝ)| := by rwa [Int.cast_abs] at h2
  simpa using h3

/-- `constA r ρ ≥ 0`. -/
lemma constA_nonneg (r ρ : ℕ) : 0 ≤ constA r ρ := by
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (ρ : ℤ)) := zpow_nonneg (by norm_num) _
  have h2 : (0 : ℝ) ≤ (ρ.factorial : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ (r : ℝ) ^ ρ := by positivity
  have h4 : (0 : ℝ) ≤ ((r + 1).descFactorial ρ : ℝ) := by positivity
  rw [constA]
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- `constB r ρ ≥ 0`. -/
lemma constB_nonneg (r ρ : ℕ) : 0 ≤ constB r ρ := by
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (ρ : ℤ)) := zpow_nonneg (by norm_num) _
  have h2 : (0 : ℝ) ≤ (ρ.factorial : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ (r : ℝ) ^ ρ := by positivity
  have h4 : (0 : ℝ) ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) := by positivity
  rw [constB]
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- The maximising `ρ`-set of columns and a Minkowski-reduced basis with the sharp bound.

`hmin` is the interface to `Work.BW.prim_basis_from_minors` (which needs the lattice machinery
`Work.BW.minkowski_basis`); it is passed as a hypothesis so that the exclusion table and the
transfer can be verified independently of that development. -/
lemma exists_maximiser {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ)
    (hρ1 : 1 ≤ ρ) (hρN : ρ ≤ N) (hM : PrimSys M) (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : ∀ (J₀ : Finset (Fin N)) (hJ₀ : J₀.card = ρ),
      (∀ (I : Finset (Fin N)) (hI : I.card = ρ),
        |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
      ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
        Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
        (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
          (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ *
            |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i)
    (hred : ∀ (I : Finset (Fin N)) (hI : I.card = ρ), minorJ M I hI ≠ 0 →
      (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) *
          |(minorJ M I hI : ℝ)| ≤
        ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) :
    ∃ (M' : Fin ρ → Fin N → ℤ) (J₀ : Finset (Fin N)) (hJ₀ : J₀.card = ρ),
      PrimSys M' ∧ Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
      minorJ M J₀ hJ₀ ≠ 0 ∧
      (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
        (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ *
          |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i ∧
      (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) *
          |(minorJ M J₀ hJ₀ : ℝ)| ≤
        ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J₀, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
  classical
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard ρ).Nonempty := by
    refine ⟨Finset.map ⟨fun i : Fin ρ => (⟨i.1, by have := i.2; omega⟩ : Fin N),
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      (Finset.univ : Finset (Fin ρ)), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp⟩
  obtain ⟨J₀, hJ₀mem, hJ₀max⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin N)).powersetCard ρ)
    (fun I => if h : I.card = ρ then |(minorJ M I h : ℝ)| * ∏ i ∈ I, a i else 0) hne
  have hJ₀ : J₀.card = ρ := (Finset.mem_powersetCard.mp hJ₀mem).2
  obtain ⟨J₁, hJ₁, hΔ₁⟩ := exists_minorJ_ne_zero M hM.1
  have hmem₁ : J₁ ∈ (Finset.univ : Finset (Fin N)).powersetCard ρ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J₁, hJ₁⟩
  have hmax₁ := hJ₀max J₁ hmem₁
  have hpos₁ : 0 < |(minorJ M J₁ hJ₁ : ℝ)| * ∏ i ∈ J₁, a i :=
    mul_pos (abs_pos.mpr (fun h => hΔ₁ (by exact_mod_cast h)))
      (Finset.prod_pos fun i _ => ha i)
  have hpos₀ : 0 < |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    have h := hmax₁
    rw [dif_pos hJ₁, dif_pos hJ₀] at h
    exact lt_of_lt_of_le hpos₁ h
  have hΔ₀ : minorJ M J₀ hJ₀ ≠ 0 := by
    intro h0
    rw [h0] at hpos₀
    simp at hpos₀
  have hmax : ∀ (I : Finset (Fin N)) (hI : I.card = ρ),
      |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    intro I hI
    have hmem : I ∈ (Finset.univ : Finset (Fin N)).powersetCard ρ :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    have h := hJ₀max I hmem
    rw [dif_pos hI, dif_pos hJ₀] at h
    exact h
  obtain ⟨M', hM'prim, hM'span, hM'bound⟩ := hmin J₀ hJ₀ hmax
  exact ⟨M', J₀, hJ₀, hM'prim, hM'span, hΔ₀, hM'bound, hred J₀ hJ₀ hΔ₀⟩

/-- Transfer to the `G_a × H'` alternative (case A) of `multiplicity_prop`. -/
lemma ze_good_true {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ)
    (hρ1 : 1 ≤ ρ) (hρN : ρ ≤ N) (hM : PrimSys M) (hρr : ρ < r)
    (hBM : (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)))
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : ∀ (J₀ : Finset (Fin N)) (hJ₀ : J₀.card = ρ),
      (∀ (I : Finset (Fin N)) (hI : I.card = ρ),
        |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
      ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
        Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
        (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
          (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ *
            |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i)
    (hred : ∀ (I : Finset (Fin N)) (hI : I.card = ρ), minorJ M I hI ≠ 0 →
      (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) *
        |(minorJ M I hI : ℝ)| ≤
      ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) :
    ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
      (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M' j i : ℚ)) ∧
      ∃ J : Finset (Fin N), J.card = ρ ∧
        (∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq (ρ - 1) : ℝ) + 1) *
            ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
          constA r ρ * ∏ i ∈ J, (a i * D.δ i.succ) := by
  obtain ⟨M', J₀, hJ₀, hM'prim, hM'span, hΔ₀, hM'bound, hred₀⟩ :=
    exists_maximiser D ρ M hρ1 hρN hM a ha hmin hred
  have hBspan : (fun i => (D.B i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j i => (M' j i : ℚ)) := by
    have h1 : D.B ∈ Submodule.span ℤ (Set.range M) := int_mem_span_of_mem_span_rat hM hBM
    have h2 : D.B ∈ Submodule.span ℤ (Set.range M') := by rw [hM'span]; exact h1
    exact cast_mem_span_rat M' h2
  refine ⟨M', hM'prim, hBspan, J₀, hJ₀, ?_⟩
  set Pb : ℝ := ∏ j, ∑ i, a i * |(M' j i : ℝ)| with hPb
  set A : ℝ := ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)
    with hA
  set Dlt : ℝ := |(minorJ M J₀ hJ₀ : ℝ)| with hDltv
  set Pa : ℝ := ∏ i ∈ J₀, a i with hPa
  set Pd : ℝ := ∏ i ∈ J₀, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) with hPd
  set C2N : ℝ := (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ with hC2N
  set C2R : ℝ := (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ with hC2R
  set dN : ℝ := ((N + 1).descFactorial ρ : ℝ) with hdN
  set dR : ℝ := ((r + 1).descFactorial ρ : ℝ) with hdR
  have hPann : 0 ≤ Pa := by rw [hPa]; exact Finset.prod_nonneg fun i _ => (ha i).le
  have hPdnn : 0 ≤ Pd := by rw [hPd]; exact Finset.prod_nonneg fun i _ => by positivity
  have hC2Nnn : 0 ≤ C2N := by rw [hC2N]; positivity
  have hDltnn : 0 ≤ Dlt := by rw [hDltv]; positivity
  have hAnn : 0 ≤ A := by rw [hA]; positivity
  have h_iii : C2N * dN ≤ C2R * dR := by
    have hNrr : N ≤ r := D.hNr
    have hpp : (N : ℝ) ^ ρ ≤ (r : ℝ) ^ ρ :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNrr) ρ
    have hdesc : dN ≤ dR := by
      rw [hdN, hdR]
      exact_mod_cast Nat.descFactorial_le ρ (by omega : N + 1 ≤ r + 1)
    have hdNnn : 0 ≤ dN := by rw [hdN]; positivity
    have h1 : (N : ℝ) ^ ρ * dN ≤ (r : ℝ) ^ ρ * dR :=
      le_trans (mul_le_mul_of_nonneg_rightℝ hpp hdNnn)
        (mul_le_mul_of_nonneg_leftℝ hdesc (by positivity))
    calc C2N * dN = (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 *
          ((N : ℝ) ^ ρ * dN) := by rw [hC2N]; ring
      _ ≤ (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * ((r : ℝ) ^ ρ * dR) :=
          mul_le_mul_of_nonneg_leftℝ h1 (by positivity)
      _ = C2R * dR := by rw [hC2R]; ring
  have h_main : Pb * A ≤ (C2R * dR) * (Pa * Pd) := by
    have h_i : Pb ≤ C2N * Dlt * Pa := by rw [hPb, hC2N, hDltv, hPa]; exact hM'bound
    have h_ii : A * Dlt ≤ dN * Pd := by rw [hA, hDltv, hdN, hPd]; exact hred₀
    calc Pb * A ≤ (C2N * Dlt * Pa) * A := mul_le_mul_of_nonneg_rightℝ h_i hAnn
      _ = (C2N * Pa) * (A * Dlt) := by ring
      _ ≤ (C2N * Pa) * (dN * Pd) := mul_le_mul_of_nonneg_leftℝ h_ii (mul_nonneg hC2Nnn hPann)
      _ = (C2N * dN) * (Pa * Pd) := by ring
      _ ≤ (C2R * dR) * (Pa * Pd) := mul_le_mul_of_nonneg_rightℝ h_iii (mul_nonneg hPann hPdnn)
  have h_prod : Pa * Pd ≤ ∏ i ∈ J₀, (a i * D.δ i.succ) := by
    rw [hPa, hPd, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod ?_ ?_
    · intro i _
      exact mul_nonneg (ha i).le (by exact_mod_cast Nat.zero_le _)
    · intro i _
      exact mul_le_mul_of_nonneg_leftℝ (Nat.floor_le (D.hδnn i.succ)) (ha i).le
  calc (∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq (ρ - 1) : ℝ) + 1) *
        ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) = Pb * A := by rw [hPb, hA]; ring
    _ ≤ (C2R * dR) * (Pa * Pd) := h_main
    _ = constA r ρ * (Pa * Pd) := by rw [hC2R, hdR, constA]
    _ ≤ constA r ρ * ∏ i ∈ J₀, (a i * D.δ i.succ) :=
        mul_le_mul_of_nonneg_leftℝ h_prod (constA_nonneg r ρ)

/-- Transfer to the `0 × H'` alternative (case B) of `multiplicity_prop`. -/
lemma ze_good_false {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ)
    (hρ1 : 1 ≤ ρ) (hρN : ρ ≤ N) (hM : PrimSys M) (hρr : ρ < r)
    (hBM : (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)))
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : ∀ (J₀ : Finset (Fin N)) (hJ₀ : J₀.card = ρ),
      (∀ (I : Finset (Fin N)) (hI : I.card = ρ),
        |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
      ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
        Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
        (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
          (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ *
            |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i)
    (hred : ∀ (I : Finset (Fin N)) (hI : I.card = ρ), minorJ M I hI ≠ 0 →
      (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ).choose ρ : ℝ)) * |(minorJ M I hI : ℝ)| ≤
      ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) :
    ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
      (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M' j i : ℚ)) ∧
      ∃ J : Finset (Fin N), J.card = ρ ∧
        (∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq ρ : ℝ) + 1) *
            ((D.Tq ρ + ρ).choose ρ : ℝ) ≤
          constB r ρ * D.δ 0 * ∏ i ∈ J, (a i * D.δ i.succ) := by
  classical
  have hNr' : N ≤ r := D.hNr
  have hNr' : N ≤ r := D.hNr
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard ρ).Nonempty := by
    refine ⟨Finset.map ⟨fun i : Fin ρ => (⟨i.1, by have := i.2; omega⟩ : Fin N),
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      (Finset.univ : Finset (Fin ρ)), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp⟩
  obtain ⟨J₀, hJ₀mem, hJ₀max⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin N)).powersetCard ρ)
    (fun I => if h : I.card = ρ then |(minorJ M I h : ℝ)| * ∏ i ∈ I, a i else 0) hne
  have hJ₀ : J₀.card = ρ := (Finset.mem_powersetCard.mp hJ₀mem).2
  obtain ⟨J₁, hJ₁, hΔ₁⟩ := exists_minorJ_ne_zero M hM.1
  have hmem₁ : J₁ ∈ (Finset.univ : Finset (Fin N)).powersetCard ρ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J₁, hJ₁⟩
  have hmax₁ := hJ₀max J₁ hmem₁
  have hpos₁ : 0 < |(minorJ M J₁ hJ₁ : ℝ)| * ∏ i ∈ J₁, a i :=
    mul_pos (abs_pos.mpr (fun h => hΔ₁ (by exact_mod_cast h)))
      (Finset.prod_pos fun i _ => ha i)
  have hpos₀ : 0 < |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    have h := hmax₁
    rw [dif_pos hJ₁, dif_pos hJ₀] at h
    exact lt_of_lt_of_le hpos₁ h
  have hΔ₀ : minorJ M J₀ hJ₀ ≠ 0 := by
    intro h0
    rw [h0] at hpos₀
    simp at hpos₀
  have hmax : ∀ (I : Finset (Fin N)) (hI : I.card = ρ),
      |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    intro I hI
    have hmem : I ∈ (Finset.univ : Finset (Fin N)).powersetCard ρ :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    have h := hJ₀max I hmem
    rw [dif_pos hI, dif_pos hJ₀] at h
    exact h
  obtain ⟨M', hM'prim, hM'span, hM'bound⟩ := hmin J₀ hJ₀ hmax
  have hBspan : (fun i => (D.B i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j i => (M' j i : ℚ)) := by
    have h1 : D.B ∈ Submodule.span ℤ (Set.range M) := int_mem_span_of_mem_span_rat hM hBM
    have h2 : D.B ∈ Submodule.span ℤ (Set.range M') := by rw [hM'span]; exact h1
    exact cast_mem_span_rat M' h2
  refine ⟨M', hM'prim, hBspan, J₀, hJ₀, ?_⟩
  have hred₀ := hred J₀ hJ₀ hΔ₀
  set Pb : ℝ := ∏ j, ∑ i, a i * |(M' j i : ℝ)| with hPb
  set A : ℝ := ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ).choose ρ : ℝ) with hA
  set Dlt : ℝ := |(minorJ M J₀ hJ₀ : ℝ)| with hDltv
  set Pa : ℝ := ∏ i ∈ J₀, a i with hPa
  set Pd : ℝ := ∏ i ∈ J₀, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) with hPd
  set C2N : ℝ := (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ with hC2N
  set C2R : ℝ := (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ with hC2R
  set dN : ℝ := ((N + 1).descFactorial (ρ + 1) : ℝ) with hdN
  set dR : ℝ := ((r + 1).descFactorial (ρ + 1) : ℝ) with hdR
  have hPann : 0 ≤ Pa := by rw [hPa]; exact Finset.prod_nonneg fun i _ => (ha i).le
  have hPdnn : 0 ≤ Pd := by rw [hPd]; exact Finset.prod_nonneg fun i _ => by positivity
  have hC2Nnn : 0 ≤ C2N := by rw [hC2N]; positivity
  set D0 : ℝ := ((⌊D.δ 0⌋₊ : ℕ) : ℝ) with hD0
  have hAnn : 0 ≤ A := by rw [hA]; positivity
  have hD0le : D0 ≤ D.δ 0 := by rw [hD0]; exact Nat.floor_le (D.hδnn 0)
  have h_iii : C2N * dN ≤ C2R * dR := by
    have hNrr : N ≤ r := D.hNr
    have hpp : (N : ℝ) ^ ρ ≤ (r : ℝ) ^ ρ :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNrr) ρ
    have hdesc : dN ≤ dR := by
      rw [hdN, hdR]
      exact_mod_cast Nat.descFactorial_le (ρ + 1) (by omega : N + 1 ≤ r + 1)
    have hdNnn : 0 ≤ dN := by rw [hdN]; positivity
    have h1 : (N : ℝ) ^ ρ * dN ≤ (r : ℝ) ^ ρ * dR :=
      le_trans (mul_le_mul_of_nonneg_rightℝ hpp hdNnn)
        (mul_le_mul_of_nonneg_leftℝ hdesc (by positivity))
    calc C2N * dN = (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 *
          ((N : ℝ) ^ ρ * dN) := by rw [hC2N]; ring
      _ ≤ (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * ((r : ℝ) ^ ρ * dR) :=
          mul_le_mul_of_nonneg_leftℝ h1 (by positivity)
      _ = C2R * dR := by rw [hC2R]; ring
  have h_main : Pb * A ≤ (C2R * dR * D.δ 0) * (Pa * Pd) := by
    have h_i : Pb ≤ C2N * Dlt * Pa := by rw [hPb, hC2N, hDltv, hPa]; exact hM'bound
    have h_ii : A * Dlt ≤ dN * D0 * Pd := by rw [hA, hDltv, hdN, hD0, hPd]; exact hred₀
    calc Pb * A ≤ (C2N * Dlt * Pa) * A := mul_le_mul_of_nonneg_rightℝ h_i hAnn
      _ = (C2N * Pa) * (A * Dlt) := by ring
      _ ≤ (C2N * Pa) * (dN * D0 * Pd) := mul_le_mul_of_nonneg_leftℝ h_ii (mul_nonneg hC2Nnn hPann)
      _ = (C2N * dN) * D0 * (Pa * Pd) := by ring
      _ ≤ (C2R * dR) * D.δ 0 * (Pa * Pd) :=
          mul_le_mul_of_nonneg_rightℝ
            (le_trans (mul_le_mul_of_nonneg_rightℝ h_iii (by rw [hD0]; positivity))
              (mul_le_mul_of_nonneg_leftℝ hD0le (by positivity))) (by positivity)
      _ = (C2R * dR * D.δ 0) * (Pa * Pd) := by ring
  have h_prod : Pa * Pd ≤ ∏ i ∈ J₀, (a i * D.δ i.succ) := by
    rw [hPa, hPd, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod ?_ ?_
    · intro i _
      exact mul_nonneg (ha i).le (by exact_mod_cast Nat.zero_le _)
    · intro i _
      exact mul_le_mul_of_nonneg_leftℝ (Nat.floor_le (D.hδnn i.succ)) (ha i).le
  calc (∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ).choose ρ : ℝ)
      = Pb * A := by rw [hPb, hA]; ring
    _ ≤ (C2R * dR * D.δ 0) * (Pa * Pd) := h_main
    _ = constB r ρ * D.δ 0 * (Pa * Pd) := by rw [hC2R, hdR, constB]
    _ ≤ constB r ρ * D.δ 0 * ∏ i ∈ J₀, (a i * D.δ i.succ) :=
        mul_le_mul_of_nonneg_leftℝ h_prod (mul_nonneg (constB_nonneg r ρ) (by linarith [D.hδ0]))

/-! ## The indicator vectors used in the exclusion table -/

/-- The indicator of the columns `J` among the torus coordinates (zero at the `G_a` coordinate). -/
def indT {N : ℕ} (J : Finset (Fin N)) : Fin (N + 1) → ℕ :=
  Fin.cases 0 fun j => if j ∈ J then 1 else 0

/-- The indicator of `J` together with the `G_a` coordinate. -/
def indT0 {N : ℕ} (J : Finset (Fin N)) : Fin (N + 1) → ℕ :=
  Fin.cases 1 fun j => if j ∈ J then 1 else 0

lemma indT_le_one {N : ℕ} (J : Finset (Fin N)) (i : Fin (N + 1)) : indT J i ≤ 1 := by
  induction i using Fin.cases with
  | zero => simp [indT]
  | succ j => simp only [indT, Fin.cases_succ]; split <;> omega

lemma indT0_le_one {N : ℕ} (J : Finset (Fin N)) (i : Fin (N + 1)) : indT0 J i ≤ 1 := by
  induction i using Fin.cases with
  | zero => simp [indT0]
  | succ j => simp only [indT0, Fin.cases_succ]; split <;> omega

lemma sum_indT {N : ℕ} (J : Finset (Fin N)) : ∑ i, indT J i = J.card := by
  rw [Fin.sum_univ_succ]
  simp only [indT, Fin.cases_zero, Fin.cases_succ, zero_add]
  have h1 : (∑ j : Fin N, (if j ∈ J then (1 : ℕ) else 0)) = J.card := by
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp
  rw [h1]

lemma sum_indT0 {N : ℕ} (J : Finset (Fin N)) : ∑ i, indT0 J i = J.card + 1 := by
  rw [Fin.sum_univ_succ]
  simp only [indT0, Fin.cases_zero, Fin.cases_succ]
  have h1 : (∑ j : Fin N, (if j ∈ J then (1 : ℕ) else 0)) = J.card := by
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp
  rw [h1]
  omega

lemma prod_delta_indT {N : ℕ} (δ : Fin (N + 1) → ℝ) (J : Finset (Fin N)) :
    ∏ i, δ i ^ indT J i = ∏ i ∈ J, δ i.succ := by
  have hpow : ∀ j : Fin N, δ j.succ ^ indT J j.succ = (if j ∈ J then δ j.succ else 1) := by
    intro j
    by_cases h : j ∈ J
    · simp only [indT, Fin.cases_succ, if_pos h, pow_one]
    · simp only [indT, Fin.cases_succ, if_neg h, pow_zero]
  rw [Fin.prod_univ_succ]
  rw [show indT J 0 = 0 from rfl]
  simp only [pow_zero, one_mul]
  rw [show (∏ j : Fin N, δ j.succ ^ indT J j.succ) =
      (∏ j : Fin N, if j ∈ J then δ j.succ else 1) from
    Finset.prod_congr rfl fun j _ => hpow j]
  exact Finset.prod_ite_mem_eq J (fun j : Fin N => δ j.succ)

lemma prod_delta_indT0 {N : ℕ} (δ : Fin (N + 1) → ℝ) (J : Finset (Fin N)) :
    ∏ i, δ i ^ indT0 J i = δ 0 * ∏ i ∈ J, δ i.succ := by
  have hpow : ∀ j : Fin N, δ j.succ ^ indT0 J j.succ = (if j ∈ J then δ j.succ else 1) := by
    intro j
    by_cases h : j ∈ J
    · simp only [indT0, Fin.cases_succ, if_pos h, pow_one]
    · simp only [indT0, Fin.cases_succ, if_neg h, pow_zero]
  rw [Fin.prod_univ_succ]
  rw [show indT0 J 0 = 1 from rfl]
  simp only [pow_one]
  rw [show (∏ j : Fin N, δ j.succ ^ indT0 J j.succ) =
      (∏ j : Fin N, if j ∈ J then δ j.succ else 1) from
    Finset.prod_congr rfl fun j _ => hpow j]
  rw [Finset.prod_ite_mem_eq J (fun j : Fin N => δ j.succ)]

/-! ## The exclusion table -/

/-- **Transversal exclusion, `ε = true`**: if the zero estimate returns `ℓ = ρ = k` with `ρ ≥ 2`,
its inequality contradicts (E1) at `m = ρ-1` with `e` the indicator of `J`. -/
lemma ze_bad_true {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hm : m + 1 ≤ ρ) (hρ2 : 2 ≤ ρ) (hL : L = ρ)
    (hcard : D.Sq m + 1 ≤ cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  have hρ1 : 1 ≤ ρ := by omega
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  have hred := ze_cancel_true D ρ (ρ - 1) ρ M m L hL (by omega) (by omega) hρN hcard hineq J hJ hΔ
  have hΔ1 := one_le_abs_minorJ hΔ
  have hA : (0 : ℝ) ≤ ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) := by
    positivity
  have hle : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) ≤
      ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    calc ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)
        = (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)) * 1 := by ring
      _ ≤ (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hA
      _ ≤ ((N + 1).descFactorial ρ : ℝ) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hred
  have hdesc : ((N + 1).descFactorial ρ : ℝ) ≤ ((r + 1).descFactorial ρ : ℝ) :=
    by exact_mod_cast Nat.descFactorial_le ρ (by omega : N + 1 ≤ r + 1)
  have hprodle : ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤ ∏ i ∈ J, D.δ i.succ :=
    Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (D.hδnn i.succ))
  have hE1 : ((r + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, D.δ i.succ <
      ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) := by
    have h := D.hE1 (ρ - 1) (by omega) (indT J) (indT_le_one J) (by rw [sum_indT]; omega)
    have hT : (D.Tq (ρ - 1) + (ρ - 1) + 1) = (D.Tq (ρ - 1) + ρ) := by omega
    have hρ1' : ρ - 1 + 1 = ρ := by omega
    rw [prod_delta_indT, hT, hρ1'] at h
    exact h
  have hlt : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) <
      ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) :=
    calc _ ≤ ((N + 1).descFactorial ρ : ℝ) *
          ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hle
      _ ≤ ((r + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, D.δ i.succ :=
          le_trans (mul_le_mul_of_nonneg_rightℝ hdesc
              (Finset.prod_nonneg fun i _ => by positivity))
            (mul_le_mul_of_nonneg_leftℝ hprodle (by positivity))
      _ < _ := hE1
  exact absurd hlt (lt_irrefl _)

/-- **Transversal exclusion, `ε = true`, `ρ = 1`**: here the classes may collide, so only
`cardMod ≥ 1` is available; (E0) gives the contradiction. -/
lemma ze_bad_true_one {N r : ℕ} (D : ZEData N r) (M : Fin 1 → Fin N → ℤ) (m L : ℕ)
    (hM : PrimSys M) (hm : m + 1 ≤ 1) (hL : L = 1)
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = 1), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - 1).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
  have hm0 : m = 0 := by omega
  subst hm0
  have hze := hineq {j} rfl hΔ
  rw [hL] at hze
  rw [show N + 1 - 1 = N from by omega] at hze
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hze
  have hΔ1 := one_le_abs_minorJ hΔ
  have hcard1 : (1 : ℝ) ≤ (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) := by
    have h := one_le_cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0)
    exact_mod_cast h
  have hNpos : (0 : ℝ) < ((N).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hD0pos : (0 : ℝ) < ((⌊D.δ 0⌋₊ : ℕ) : ℝ) := by
    have h : 1 ≤ ⌊D.δ 0⌋₊ := D.hδ1 0
    exact_mod_cast (by omega : (0 : ℕ) < ⌊D.δ 0⌋₊)
  have hPCpos : (0 : ℝ) < ∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊D.δ i.succ⌋₊ := D.hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊D.δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊D.δ i⌋₊ : ℕ) : ℝ) =
      ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ ({j} : Finset (Fin N)), ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) {j}]
    ring
  have hfact : ((N + 1).factorial : ℝ) = ((N).factorial : ℝ) * ((N : ℝ) + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hprod1 : (∏ i ∈ ({j} : Finset (Fin N)), ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) =
      ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) :=
      Finset.prod_singleton (fun i : Fin N => ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) j
  rw [hprod, hprod1, hfact] at hze
  -- hze : (Tq 0 + 1) * cardMod * N! * |Δ| * Dd0 * PC ≤ (N! * (N+1)) * (Dd0 * Dd_{j+1} * PC)
  have hdiv : (0 : ℝ) < (N.factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
      (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    refine mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos N) ?_) hPCpos
    exact_mod_cast (by have h := D.hδ1 0; omega : (0 : ℕ) < ⌊D.δ 0⌋₊)
  have hmul : (D.Tq 0 : ℝ) + 1 ≤ ((D.Tq 0 : ℝ) + 1) *
      (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) *
        |(minorJ M {j} rfl : ℝ)| := by
    have hCM1 : (1 : ℝ) ≤ (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) := by
      exact_mod_cast hcard1
    have hmul1 : (D.Tq 0 : ℝ) + 1 ≤ ((D.Tq 0 : ℝ) + 1) *
        (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) := by
      have h := mul_le_mul_of_nonneg_leftℝ hCM1
        (show (0 : ℝ) ≤ (D.Tq 0 : ℝ) + 1 by positivity)
      simpa using h
    have hmul2 : ((D.Tq 0 : ℝ) + 1) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) ≤
        ((D.Tq 0 : ℝ) + 1) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) *
            |(minorJ M {j} rfl : ℝ)| := by
      have h := mul_le_mul_of_nonneg_leftℝ hΔ1
        (show (0 : ℝ) ≤ ((D.Tq 0 : ℝ) + 1) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) by positivity)
      simpa [mul_assoc] using h
    exact le_trans hmul1 hmul2
  have hbig : ((D.Tq 0 : ℝ) + 1) * ((N.factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) ≤
      (((D.Tq 0 : ℝ) + 1) * (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) *
        |(minorJ M {j} rfl : ℝ)|) * ((N.factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_rightℝ hmul (le_of_lt hdiv)
  have h1 : (D.Tq 0 : ℝ) + 1 ≤ ((N : ℝ) + 1) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hdiv
    refine le_trans hbig ?_
    calc ((D.Tq 0 : ℝ) + 1) * (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) *
          |(minorJ M {j} rfl : ℝ)| * ((N.factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
        = ((D.Tq 0 : ℝ) + 1) * (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq 0) : ℝ) *
            (N.factorial : ℝ) * |(minorJ M {j} rfl : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by ring
      _ ≤ (N.factorial : ℝ) * ((N : ℝ) + 1) *
            (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          simpa only [mul_assoc] using hze
      _ = (((N : ℝ) + 1) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ)) *
            ((N.factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
  have h2 : ((N : ℝ) + 1) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) ≤
      ((r : ℝ) + 1) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_rightℝ (by exact_mod_cast (by omega : N + 1 ≤ r + 1)) (by positivity)
  have h3 : ((r : ℝ) + 1) * ((⌊D.δ j.succ⌋₊ : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * D.δ j.succ :=
    mul_le_mul_of_nonneg_leftℝ (Nat.floor_le (D.hδnn j.succ)) (by positivity)
  linarith [h1, h2, h3, D.hE0 j]

/-- **`G_a × 1` exclusion (`ε = true`, `ρ = r`, no collisions)**: contradicts (E3). -/
lemma ze_rho_eq_r_true {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hρN : ρ ≤ N) (hρr : ρ = r) (hM : PrimSys M) (hm : m + 1 ≤ ρ) (hL : L = ρ - 1)
    (hcard : D.Sq m + 1 ≤ cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  have hρ1 : 1 ≤ ρ := by omega
  have hNr : N = r := by omega
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by rw [hJ]; simp only [Fintype.card_fin]; omega)
  have hred := ze_cancel_true D ρ (ρ - 1) (ρ - 1) M m L hL (by omega) (by omega) hρN hcard hineq J hJ hΔ
  have hΔ1 := one_le_abs_minorJ hΔ
  have hA : (0 : ℝ) ≤ ((D.Sq (ρ - 1) : ℝ) + 1) *
      ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) := by positivity
  have hds : ((N + 1).descFactorial ρ : ℝ) = ((N + 1).factorial : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ) (by omega)
    have h1 : N + 1 - ρ = 1 := by omega
    rw [h1] at h
    have h3 : ((N + 1).factorial : ℝ) = 1 * ((N + 1).descFactorial ρ : ℝ) := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
    simpa using h3.symm
  have hPJ : ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) =
      ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by simp [hJu]
  have hle : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
      ((N + 1).factorial : ℝ) * ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    calc ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)
        = (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) * 1 :=
          by ring
      _ ≤ (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hA
      _ ≤ ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hred
      _ = ((N + 1).factorial : ℝ) * ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
          rw [hds, hPJ]
  have hE3 := D.hE3 hNr
  rw [show N - 1 = ρ - 1 from by omega] at hE3
  have hlt : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) <
      ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) := by
    calc _ ≤ ((N + 1).factorial : ℝ) * ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hle
      _ < _ := hE3
  exact absurd hlt (lt_irrefl _)

/-- **Transversal exclusion, `ε = false`, `ρ < r`**: contradicts (E1) at `m = ρ` with `e` the
indicator of `J` together with the `G_a` coordinate. -/
lemma ze_bad_false {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hm : m + 1 ≤ ρ + 1) (hρr : ρ < r) (hL : L = ρ + 1)
    (hcard : D.Sq m + 1 ≤ cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        1 * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  have hred := ze_cancel_false D ρ ρ (ρ + 1) M m L hL (by omega) (by omega) hρN hcard hineq J hJ hΔ
  have hΔ1 := one_le_abs_minorJ hΔ
  have hA : (0 : ℝ) ≤ ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) := by
    positivity
  have hle : ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) ≤
      ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    calc ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)
        = (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)) * 1 := by ring
      _ ≤ (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hA
      _ ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hred
  have hdesc : ((N + 1).descFactorial (ρ + 1) : ℝ) ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) :=
    by exact_mod_cast Nat.descFactorial_le (ρ + 1) (by omega : N + 1 ≤ r + 1)
  have hD0le : ((⌊D.δ 0⌋₊ : ℕ) : ℝ) ≤ D.δ 0 := Nat.floor_le (D.hδnn 0)
  have hprodle : ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤ ∏ i ∈ J, D.δ i.succ :=
    Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (D.hδnn i.succ))
  have hE1 : ((r + 1).descFactorial (ρ + 1) : ℝ) * D.δ 0 * ∏ i ∈ J, D.δ i.succ <
      ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ + 1).choose (ρ + 1) : ℝ) := by
    have h := D.hE1 ρ hρr (indT0 J) (indT0_le_one J) (by rw [sum_indT0]; omega)
    simpa only [prod_delta_indT0, mul_assoc] using h
  have hlt : ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ + 1).choose (ρ + 1) : ℝ) <
      ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ + 1).choose (ρ + 1) : ℝ) := by
    have hCnn : (0 : ℝ) ≤ ((⌊D.δ 0⌋₊ : ℕ) : ℝ) := by positivity
    have hPN : (0 : ℝ) ≤ ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) :=
      Finset.prod_nonneg fun i _ => by positivity
    have hA'nn : (0 : ℝ) ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) := by positivity
    have hD0pos : (0 : ℝ) < D.δ 0 := by linarith [D.hδ0]
    have hstep1 : ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) ≤
        ((r + 1).descFactorial (ρ + 1) : ℝ) * D.δ 0 :=
      le_trans (mul_le_mul_of_nonneg_rightℝ hdesc hCnn)
        (mul_le_mul_of_nonneg_leftℝ hD0le hA'nn)
    calc ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ + 1).choose (ρ + 1) : ℝ)
        ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hle
      _ ≤ (((r + 1).descFactorial (ρ + 1) : ℝ) * D.δ 0) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_rightℝ hstep1 hPN
      _ ≤ (((r + 1).descFactorial (ρ + 1) : ℝ) * D.δ 0) * ∏ i ∈ J, D.δ i.succ :=
          mul_le_mul_of_nonneg_leftℝ hprodle (mul_nonneg hA'nn hD0pos.le)
      _ < _ := hE1
  exact absurd hlt (lt_irrefl _)

/-- **`0 × 1` exclusion (`ε = false`, `ρ = r`)**: contradicts (E2). -/
lemma ze_rho_eq_r_false {N r : ℕ} (D : ZEData N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hρN : ρ ≤ N) (hρr : ρ = r) (hNr : N = r) (hm : m + 1 ≤ ρ + 1) (hM : PrimSys M)
    (hL : L = ρ ∨ L = ρ + 1)
    (hcard : D.Sq m + 1 ≤ cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        1 * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by rw [hJ]; simp only [Fintype.card_fin]; omega)
  have hmN : m ≤ N := by omega
  have hred := ze_cancel_false D ρ ρ L M m L (by rfl) (by omega) (by omega) hρN hcard hineq J hJ hΔ
  -- hred : (Sq ρ + 1) * C(Tq ρ + L, L) * |Δ| ≤ descFactorial(ρ+1) * Dd0 * ∏_J Dd
  have hΔ1 := one_le_abs_minorJ hΔ
  have hA : (0 : ℝ) ≤ ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ) := by positivity
  have hPJ : ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) =
      ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by simp [hJu]
  have hprod : ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
      ∏ i : Fin N, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) =
      ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ + 1) (by omega)
    have hfac : ((N + 1).factorial : ℝ) =
        ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) :=
      by exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
    have h1 : N + 1 - (ρ + 1) = 0 := by omega
    rw [h1] at hfac
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul] at hfac
    rw [hfac, Fin.prod_univ_succ]
    ring
  have hle : ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ) ≤
      ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
    calc ((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ)
        = (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ)) * 1 := by ring
      _ ≤ (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hA
      _ ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hred
      _ = ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by rw [hPJ, hprod]
  have hE2 := D.hE2 hNr
  have hρN' : ρ = N := by omega
  have hcmp : ((D.Tq N + N).choose N : ℝ) ≤ ((D.Tq ρ + L).choose L : ℝ) := by
    rcases hL with hL | hL
    · rw [hL, hρN']
    · rw [hL, hρN']
      exact_mod_cast (choose_le_choose_of_lt (D.Tq N + N + 1) (D.Tq N + N) (N + 1)
        (by omega) (by omega))
  have hle' : ((D.Sq N : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ) ≤
      ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
    simpa only [hρN'] using hle
  have hlt : ((D.Sq N : ℝ) + 1) * ((D.Tq N + N).choose N : ℝ) <
      ((D.Sq N : ℝ) + 1) * ((D.Tq N + N).choose N : ℝ) :=
    calc ((D.Sq N : ℝ) + 1) * ((D.Tq N + N).choose N : ℝ)
        ≤ ((D.Sq N : ℝ) + 1) * ((D.Tq ρ + L).choose L : ℝ) :=
          mul_le_mul_of_nonneg_leftℝ hcmp (by positivity)
      _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := hle'
      _ < ((D.Sq N : ℝ) + 1) * ((D.Tq N + N).choose N : ℝ) := hE2
  exact absurd hlt (lt_irrefl _)

/-! ## The engine -/

/-- **The engine of `multiplicity_prop`**: given the output of the zero estimate (a subgroup of
codimension `k = (if ε then 0 else 1) + ρ`, a step `m` and Philippon's inequality), the dichotomy
`L = ellW ∈ {k-1, k}` and the identification `L = k-1 → B ∈ ℚ𝒵`, together with the exclusion
conditions (E0)–(E3), the conclusion of `multiplicity_prop` follows. `hmin` is the interface to
`prim_basis_from_minors` (the Minkowski reduction of the maximising minor). -/
theorem ze_engine {N r : ℕ} (D : ZEData N r) (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ)
    (m L : ℕ) (hρN : ρ ≤ N) (hM : PrimSys M) (hε : ¬(ε = true ∧ ρ = 0))
    (hm : m + 1 ≤ (if ε then 0 else 1) + ρ)
    (hLdich : L = (if ε then 0 else 1) + ρ - 1 ∨ L = (if ε then 0 else 1) + ρ)
    (hLpos : ε = false → 1 ≤ L)
    (hGoodB : L = (if ε then 0 else 1) + ρ - 1 →
      (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)))
    (hmin : ∀ (a : Fin N → ℝ), (∀ i, 0 < a i) →
      ∀ (J₀ : Finset (Fin N)) (hJ₀ : J₀.card = ρ),
        (∀ (I : Finset (Fin N)) (hI : I.card = ρ),
          |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
        ∃ M' : Fin ρ → Fin N → ℤ, PrimSys M' ∧
          Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
          (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
            (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N : ℝ) ^ ρ *
              |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i)
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod ε M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
        ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        (if ε then ((⌊D.δ 0⌋₊ : ℕ) : ℝ) else 1) *
          ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) :
    ∃ ρ' : ℕ, 1 ≤ ρ' ∧ ρ' < r ∧ ∀ a : Fin N → ℝ, (∀ i, 0 < a i) →
      ∃ M' : Fin ρ' → Fin N → ℤ, PrimSys M' ∧
        (fun i => (D.B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M' j i : ℚ)) ∧
        ∃ J : Finset (Fin N), J.card = ρ' ∧
          ((∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq (ρ' - 1) : ℝ) + 1) *
                ((D.Tq (ρ' - 1) + (ρ' - 1)).choose (ρ' - 1) : ℝ) ≤
              constA r ρ' * ∏ i ∈ J, (a i * D.δ i.succ) ∨
            (∏ j, ∑ i, a i * |(M' j i : ℝ)|) * ((D.Sq ρ' : ℝ) + 1) *
                ((D.Tq ρ' + ρ').choose ρ' : ℝ) ≤
              constB r ρ' * D.δ 0 * ∏ i ∈ J, (a i * D.δ i.succ)) := by
  classical
  have hNr' : N ≤ r := D.hNr
  have h2r : 2 ≤ r := D.hr
  cases ε with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left] at hLdich hLpos hGoodB hineq
    have hmρ : m ≤ ρ := by
      have hm1 : m + 1 ≤ 1 + ρ := by simpa using hm
      omega
    have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
        (((D.Tq m + L).choose L : ℕ) : ℝ) *
            (cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
          ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
          1 * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
          ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
      intro J hJ hΔ
      have h := hineq J hJ hΔ
      have hk : N + 1 - (1 + ρ) = N + 1 - (ρ + 1) := by rw [Nat.add_comm 1 ρ]
      rw [hk] at h
      simpa only [mul_one] using h
    have hcardF : D.Sq m + 1 ≤ cardMod false M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) := by
      rw [cardMod_false]
    by_cases hgood : L = ρ
    · have hBM := hGoodB (by omega)
      have hρ1 : 1 ≤ ρ := by have h := hLpos trivial; omega
      by_cases hρr : ρ < r
      · have hred : ∀ (I : Finset (Fin N)) (hI : I.card = ρ), minorJ M I hI ≠ 0 →
            (((D.Sq ρ : ℝ) + 1) * ((D.Tq ρ + ρ).choose ρ : ℝ)) * |(minorJ M I hI : ℝ)| ≤
              ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) :=
          fun I hI hΔI =>
            ze_cancel_false D ρ ρ ρ M m L hgood hmρ hρN hρN hcardF hineq' I hI hΔI
        exact ⟨ρ, hρ1, hρr, fun a ha => by
          obtain ⟨M', hP, hBs, J, hJc, hb⟩ :=
            ze_good_false D ρ M hρ1 hρN hM hρr hBM a ha (hmin a ha) hred
          exact ⟨M', hP, hBs, J, hJc, Or.inr hb⟩⟩
      · exact absurd (ze_rho_eq_r_false D ρ M m L hρN (by omega : ρ = r) (by omega : N = r)
          (by omega : m + 1 ≤ ρ + 1) hM (Or.inl hgood) hcardF hineq') (by simp)
    · have hLbad : L = ρ + 1 := by
        rcases hLdich with h | h
        · exact absurd h hgood
        · exact h.trans (Nat.add_comm 1 ρ)
      by_cases hρr : ρ < r
      · exact (ze_bad_false D ρ M m L hρN hM (by omega : m + 1 ≤ ρ + 1) hρr hLbad hcardF
          hineq').elim
      · exact (ze_rho_eq_r_false D ρ M m L hρN (by omega : ρ = r) (by omega : N = r)
          (by omega : m + 1 ≤ ρ + 1) hM (Or.inr hLbad) hcardF hineq').elim
  | true =>
    simp only [↓reduceIte, zero_add] at hLdich hGoodB hineq hm
    have hmρ : m ≤ ρ := by omega
    have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
        (((D.Tq m + L).choose L : ℕ) : ℝ) *
            (cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) : ℝ) *
          ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
          ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
          ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
      intro J hJ hΔ
      simpa using hineq J hJ hΔ
    have hρ1 : 1 ≤ ρ := by by_contra h; exact hε ⟨rfl, by omega⟩
    by_cases hρ2 : 2 ≤ ρ
    · have hcardT : D.Sq m + 1 ≤ cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) := by
        rw [cardMod_true_of_linearIndependent hρ2 M hM.1 (fun i => D.ℓ i) D.hℓ]
      by_cases hgood : L = ρ - 1
      · by_cases hρr : ρ < r
        · have hred : ∀ (I : Finset (Fin N)) (hI : I.card = ρ), minorJ M I hI ≠ 0 →
              (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) *
                |(minorJ M I hI : ℝ)| ≤
                ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) :=
            fun I hI hΔI =>
              ze_cancel_true D ρ (ρ - 1) (ρ - 1) M m L hgood
                (by omega : m ≤ ρ - 1) (by omega : ρ - 1 ≤ N) hρN hcardT hineq' I hI hΔI
          have hBM := hGoodB hgood
          exact ⟨ρ, hρ1, hρr, fun a ha => by
            obtain ⟨M', hP, hBs, J, hJc, hb⟩ :=
              ze_good_true D ρ M hρ1 hρN hM hρr hBM a ha (hmin a ha) hred
            exact ⟨M', hP, hBs, J, hJc, Or.inl hb⟩⟩
        · exact absurd (ze_rho_eq_r_true D ρ M m L hρN (by omega : ρ = r) hM
            (by omega : m + 1 ≤ ρ) hgood hcardT hineq') (by simp)
      · have hLbad : L = ρ := by
          rcases hLdich with h | h
          · exact absurd h hgood
          · exact h
        exact (ze_bad_true D ρ M m L hρN hM (by omega : m + 1 ≤ ρ) hρ2 hLbad hcardT hineq').elim
    · have hρe : ρ = 1 := by omega
      subst hρe
      by_cases hgood : L = 1 - 1
      · have hBM := hGoodB hgood
        have hcardT1 : D.Sq m + 1 ≤ cardMod true M (fun i => Complex.exp (D.ℓ i)) (D.Sq m) := by
          refine le_of_eq ?_
          exact (cardMod_true_rank_one M hM D.B D.hB hBM (fun i => D.ℓ i) D.hℓ D.𝒮 D.hSpos
            (le_trans (by exact_mod_cast sq_le_sum D.Sq (by omega : m ≤ N)) D.hSsum) D.hΛ).symm
        have hρr : (1 : ℕ) < r := by omega
        have hred : ∀ (I : Finset (Fin N)) (hI : I.card = 1), minorJ M I hI ≠ 0 →
            (((D.Sq (1 - 1) : ℝ) + 1) * ((D.Tq (1 - 1) + (1 - 1)).choose (1 - 1) : ℝ)) *
              |(minorJ M I hI : ℝ)| ≤
              ((N + 1).descFactorial 1 : ℝ) * ∏ i ∈ I, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) :=
          fun I hI hΔI =>
            ze_cancel_true D 1 (1 - 1) (1 - 1) M m L hgood
              (by omega : m ≤ 1 - 1) (by omega : 1 - 1 ≤ N) hρN hcardT1 hineq' I hI hΔI
        exact ⟨1, le_refl 1, hρr, fun a ha => by
          obtain ⟨M', hP, hBs, J, hJc, hb⟩ :=
            ze_good_true D 1 M (le_refl 1) hρN hM hρr hBM a ha (hmin a ha) hred
          exact ⟨M', hP, hBs, J, hJc, Or.inl hb⟩⟩
      · have hLbad : L = 1 := by
          rcases hLdich with h | h
          · exact absurd h hgood
          · exact h
        exact (ze_bad_true_one D M m L hM (by omega : m + 1 ≤ 1) hLbad hineq').elim

end Work.BW
end

/- SOURCE: Submission.Work.BW.DefsB -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Definitions for the split of `zero_estimate_stepwise` (blocks B1–B3 and the §5.1 chain).
Install as `Submission/Work/BW/DefsB.lean`, importing `Submission.Work.BW.DefsMult`, inside
`namespace Work.BW`. Conventions: an affine point of `G = G_a × G_m^N` is `y : Fin (N+1) → ℂ`
with `y (i.succ) ≠ 0`; the group law is `(a, y) · (b, z) = (a + b, y z)`; cone points
`x : Fin (N+1) × Fin 2 → ℂ` are acted on by `coneAct`; `transl g` is the pull-back
`F ↦ F ∘ (g ⋆ ·)` on `MR N`, a graded ring map. -/

/-- The multidegree vector `D` as a finitely supported function. -/
noncomputable def fsD {N : ℕ} (D : Fin (N + 1) → ℕ) : Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm D

/-- `y` is a point of `G = G_a × G_m^N` (affine coordinates). -/
def InG {N : ℕ} (y : Fin (N + 1) → ℂ) : Prop := ∀ i : Fin N, y i.succ ≠ 0

/-- Group law of `G` in affine coordinates. -/
noncomputable def gmul {N : ℕ} (g y : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cons (g 0 + y 0) (fun i : Fin N => g i.succ * y i.succ)

/-- Inverse in `G`. -/
noncomputable def ginv {N : ℕ} (g : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cons (-g 0) (fun i : Fin N => (g i.succ)⁻¹)

/-- Neutral element `(0, 1, …, 1)` of `G`. -/
noncomputable def gone (N : ℕ) : Fin (N + 1) → ℂ := Fin.cons 0 (fun _ : Fin N => 1)

/-- Action of `g ∈ G` on cone points: `X_{01} ↦ X_{01} + g₀ X_{00}`, `X_{i1} ↦ gᵢ X_{i1}`. -/
noncomputable def coneAct {N : ℕ} (g : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ) :
    Fin (N + 1) × Fin 2 → ℂ :=
  fun v => if v.2 = 0 then x v else if v.1 = 0 then x v + g 0 * x (0, 0) else g v.1 * x v

/-- Translation `τ_g` on the homogeneous coordinate ring: `eval x (τ_g F) = eval (g ⋆ x) F`. -/
noncomputable def transl {N : ℕ} (g : Fin (N + 1) → ℂ) : MR N →ₐ[ℂ] MR N :=
  MvPolynomial.aeval (fun v : Fin (N + 1) × Fin 2 =>
    if v.2 = 0 then MvPolynomial.X v
    else if v.1 = 0 then MvPolynomial.X v + MvPolynomial.C (g 0) * MvPolynomial.X (0, 0)
    else MvPolynomial.C (g v.1) * MvPolynomial.X v)

/-- Homogeneous invariant derivation with Lie vector `w`:
`w₀ X_{00} ∂/∂X_{01} + ∑ᵢ w_{i+1} X_{i+1,1} ∂/∂X_{i+1,1}` (multidegree preserving). -/
noncomputable def derH {N : ℕ} (w : Fin (N + 1) → ℂ) (F : MR N) : MR N :=
  MvPolynomial.C (w 0) * MvPolynomial.X (0, 0) * MvPolynomial.pderiv (0, 1) F +
    ∑ i : Fin N, MvPolynomial.C (w i.succ) * MvPolynomial.X (i.succ, 1) *
      MvPolynomial.pderiv (i.succ, 1) F

/-- `∏_k (derH (w k))^{t k}` applied to `F` (Philippon's `δ^t`, before translation). -/
noncomputable def applyH {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ) (F : MR N) :
    MR N :=
  (List.finRange q).foldr (fun m Q => (derH (w m))^[t m] Q) F

/-- Homogenisation of `P` to multidegree exactly `D`. -/
noncomputable def homog {N : ℕ} (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) : MR N :=
  ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
    ∏ i : Fin (N + 1), MvPolynomial.X (i, 1) ^ (s i) * MvPolynomial.X (i, 0) ^ (D i - s i)

/-- Generators of Philippon's `I_r`: `τ_{sγ} δ^t P^h` with `s ≤ A`, `|t| ≤ B`. -/
def chainGen {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (D : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ) : Set (MR N) :=
  {F | ∃ (s : ℕ) (t : Fin q → ℕ), s ≤ A ∧ ∑ k, t k ≤ B ∧
    F = transl (ptTheta θ s) (applyH w t (homog D P))}

/-- Philippon's `I_r` (with `A = ∑_{m<r-1} Sq m`, `B = ∑_{m<r-1} Tq m`). -/
noncomputable def chainIdeal {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (D : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ) : Ideal (MR N) :=
  Ideal.span (chainGen w θ D P A B)

/-- `p` passes through a point of `G` (on the cone). -/
def MeetsG (N : ℕ) (p : Ideal (MR N)) : Prop := ∃ x, OnG N x ∧ p ≤ ptIdeal N x

/-- `G`-points (affine) of `Z(𝔓)`. -/
def ZG {N : ℕ} (𝔓 : Ideal (MR N)) : Set (Fin (N + 1) → ℂ) :=
  {v | InG v ∧ ∀ F ∈ 𝔓, MvPolynomial.eval (conePt N v) F = 0}

/-- Philippon's `H_V(t)`: the `g ∈ G` with `τ_g δ^{t'} I ⊆ 𝔓` for all `|t'| ≤ t`. -/
def Hset {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (𝔓 I : Ideal (MR N)) (t : ℕ) :
    Set (Fin (N + 1) → ℂ) :=
  {g | InG g ∧ ∀ F ∈ I, ∀ t' : Fin q → ℕ, ∑ k, t' k ≤ t → transl g (applyH w t' F) ∈ 𝔓}

/-- Stabiliser `G_V = {g ∈ G : τ_g 𝔓 = 𝔓}`. -/
def stabG {N : ℕ} (𝔓 : Ideal (MR N)) : Set (Fin (N + 1) → ℂ) :=
  {g | InG g ∧ Ideal.map (transl g) 𝔓 = 𝔓}

/-- A Zariski-closed subgroup of `G`: a subgroup that is the zero set in `G` of polynomials. -/
def IsClosedSubG {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) : Prop :=
  (∀ y ∈ H, InG y) ∧ gone N ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, gmul a b ∈ H) ∧
    (∀ a ∈ H, ginv a ∈ H) ∧
    ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
      H = {y | InG y ∧ ∀ f ∈ S, MvPolynomial.eval y f = 0}

/-- The connected subgroup `G' = G_a^ε × ker 𝒵` as a set. -/
def subSet (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) : Set (Fin (N + 1) → ℂ) :=
  {y | InSub N ρ ε M y}

/-- Ideal of the closure of the coset `σ ⋆ G'`: `τ_{σ⁻¹}(I(G'))`. -/
noncomputable def cosetIdeal {N ρ : ℕ} (σ : Fin (N + 1) → ℂ) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) : Ideal (MR N) :=
  Ideal.map (transl (ginv σ)) (subIdeal N ρ ε M)

/-- Generators of Philippon's `J'`: `τ_v F`, `F ∈ chainGen`, `v ∈ V ∩ G`. -/
def bigGen {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (D : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ) (𝔓 : Ideal (MR N)) : Set (MR N) :=
  {F | ∃ v ∈ ZG 𝔓, ∃ Q ∈ chainGen w θ D P A B, F = transl v Q}

end Work.BW

end

/- SOURCE: Submission.Work.BW.homog_basic -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Basic properties of the homogenisation `homog`

`homog D P = ∑_{s ∈ P.support} P.coeff s * ∏_i X_{i,1}^{s_i} X_{i,0}^{D_i - s_i}` is the
homogenisation of `P` to the multidegree `D`.  This file records the three facts used everywhere
downstream:

* it is multihomogeneous of multidegree `D` (when the exponents of `P` fit into `D`);
* it does not kill a nonzero `P`;
* dehomogenising at `X_{i,0} = 1`, `X_{i,1} = y_i` recovers `eval y P`. -/

/-- The weighted degree of the monomial `∏ i, X (i,1)^(s i) * X (i,0)^(D i - s i)` is `fsD D`,
whenever the exponents `s i` fit into `D i`. -/
private lemma bwLocal556_sum_weight_monomial {N : ℕ} (D : Fin (N + 1) → ℕ) (s : Fin (N + 1) →₀ ℕ)
    (hs : ∀ i, s i ≤ D i) :
    (∑ i : Fin (N + 1), (s i • mdeg N (i, 1) + (D i - s i) • mdeg N (i, 0))) = fsD D := by
  have h2 : ∀ i, s i • mdeg N (i, 1) + (D i - s i) • mdeg N (i, 0)
      = D i • Finsupp.single i 1 := by
    intro i
    simp only [mdeg]
    rw [← add_nsmul, Nat.add_sub_cancel' (hs i)]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  ext j
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [fsD, Finsupp.equivFunOnFinite_symm_apply_apply]

lemma homog_basic {N : ℕ} (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ)
    (h : ∀ i, P.degreeOf i ≤ D i) :
    homog D P ∈ homPiece N (fsD D) ∧ (P ≠ 0 → homog D P ≠ 0) ∧
      ∀ y : Fin (N + 1) → ℂ,
        MvPolynomial.eval (conePt N y) (homog D P) = MvPolynomial.eval y P := by
  -- Dehomogenisation: evaluating `homog D P` at the cone point `(X_{i,0}, X_{i,1}) = (1, y i)`
  -- recovers `eval y P`.
  have h3 : ∀ y : Fin (N + 1) → ℂ,
      MvPolynomial.eval (conePt N y) (homog D P) = MvPolynomial.eval y P := by
    intro y
    rw [homog, MvPolynomial.eval_sum, MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_X]
    simp only [conePt]
    norm_num
  -- Multihomogeneity: every monomial of the sum has weighted degree `fsD D`.
  have h1 : homog D P ∈ homPiece N (fsD D) := by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule, homog]
    refine MvPolynomial.IsWeightedHomogeneous.sum (R := ℂ) (σ := Fin (N + 1) × Fin 2)
      (M := Fin (N + 1) →₀ ℕ) P.support
      (fun s => MvPolynomial.C (P.coeff s) *
        ∏ i : Fin (N + 1), MvPolynomial.X (i, 1) ^ (s i) * MvPolynomial.X (i, 0) ^ (D i - s i))
      (fsD D) ?_
    intro s hs
    have hsle : ∀ i, s i ≤ D i :=
      fun i => le_trans (MvPolynomial.le_degreeOf_of_mem_support i hs) (h i)
    have hprod : MvPolynomial.IsWeightedHomogeneous (R := ℂ) (mdeg N)
        (∏ i : Fin (N + 1), MvPolynomial.X (i, 1) ^ (s i) * MvPolynomial.X (i, 0) ^ (D i - s i))
        (∑ i : Fin (N + 1), (s i • mdeg N (i, 1) + (D i - s i) • mdeg N (i, 0))) := by
      apply MvPolynomial.IsWeightedHomogeneous.prod
      intro i _
      exact ((MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 1)).pow _).mul
        ((MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 0)).pow _)
    rw [bwLocal556_sum_weight_monomial D s hsle] at hprod
    exact MvPolynomial.IsWeightedHomogeneous.C_mul hprod _
  -- Nonvanishing: if `homog D P = 0` then `eval y P = 0` for every `y`, so `P = 0`.
  have h2 : P ≠ 0 → homog D P ≠ 0 := by
    intro hP hz
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [← h3 y, hz]
    simp
  exact ⟨h1, h2, h3⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.derH_comm -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `derH w` and `derH w'` commute

`derH w` is the multidegree-preserving invariant derivation
`w₀ X₀₀ ∂_{X₀₁} + ∑ᵢ wᵢ X_{i1} ∂_{X_{i1}}` of the homogeneous coordinate ring
`MR N = ℂ[X_{i0}, X_{i1} : i < N+1]`.  This file proves that any two such derivations
commute, i.e. `derH w (derH w' F) = derH w' (derH w F)` for every `F`.

The argument is the standard one for derivations with constant coefficient data.  Package
`derH w` as a genuine `Derivation ℂ (MR N) (MR N)`, namely the `ℂ`-sum of the derivations
`(C (w j) * X (bwLocal557_mulV j)) • ∂_{(j,1)}` (`bwLocal557_mulV j` is `X_{00}` for `j = 0`, i.e. the direction
of the `G_a`-factor, and `X_{j1}` otherwise).  The commutator `⁅derH w, derH w'⁆` is then a
derivation again, and since derivations of a polynomial ring are determined by their values
on the generators `X u`, it suffices to check the claim on `X u`.  There the explicit value
`derH v (X u) = if u.2 = 1 then C (v u.1) * X (bwLocal557_mulV u.1) else 0` reduces everything to a
one-line commutative-algebra identity.
-/

namespace Work.BW

open MvPolynomial (C X pderiv)

/-- The variable by which `derH v` multiplies in the direction `(j, 1)`: `X_{00}` for
`j = 0` (a translation along the `G_a` factor) and `X_{j1}` otherwise. -/
private def bwLocal557_mulV {N : ℕ} (j : Fin (N + 1)) : Fin (N + 1) × Fin 2 :=
  if j = 0 then (0, 0) else (j, 1)

/-- `derH v` written as a single sum over `Fin (N + 1)`. -/
private lemma bwLocal557_derH_eq_sum {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    derH v F = ∑ j : Fin (N + 1), C (v j) * X (bwLocal557_mulV j) * pderiv (j, 1) F := by
  rw [derH, Fin.sum_univ_succ]
  simp only [bwLocal557_mulV, ite_true, Fin.succ_ne_zero]
  simp

/-- Value of `derH v` on a coordinate variable. -/
private lemma bwLocal557_derH_X {N : ℕ} (v : Fin (N + 1) → ℂ) (u : Fin (N + 1) × Fin 2) :
    derH v (X u) = if u.2 = 1 then C (v u.1) * X (bwLocal557_mulV u.1) else 0 := by
  obtain ⟨j0, b⟩ := u
  rw [bwLocal557_derH_eq_sum]
  simp only [MvPolynomial.pderiv_X]
  by_cases hb : b = 1
  · subst hb
    rw [Finset.sum_eq_single j0]
    · rw [Pi.single_eq_same]; simp
    · intro x _ hx
      rw [Pi.single_eq_of_ne (by intro h; exact hx (Prod.ext_iff.mp h).1.symm)]; simp
    · intro h; exact absurd (Finset.mem_univ j0) h
  · rw [Finset.sum_eq_zero]
    · simp [hb]
    · intro x _
      rw [Pi.single_eq_of_ne (by intro h; exact hb (congrArg Prod.snd h))]; simp

/-- Value of `derH v` on the multiplier variable `X (bwLocal557_mulV j)`. -/
private lemma bwLocal557_derH_X_mulV {N : ℕ} (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    derH v (X (bwLocal557_mulV j)) = if j = 0 then 0 else C (v j) * X (bwLocal557_mulV j) := by
  rw [bwLocal557_derH_X]
  by_cases hj : j = 0
  · subst hj; simp [bwLocal557_mulV]
  · simp [bwLocal557_mulV, hj]

private lemma bwLocal557_derH_zero {N : ℕ} (v : Fin (N + 1) → ℂ) : derH v 0 = 0 := by simp [derH]

private lemma bwLocal557_derH_C_mul {N : ℕ} (v : Fin (N + 1) → ℂ) (c : ℂ) (F : MR N) :
    derH v (C c * F) = C c * derH v F := by
  simp only [derH, MvPolynomial.pderiv_C_mul]
  rw [mul_add, Finset.mul_sum]
  ring_nf

/-- `derH v` as a genuine derivation. -/
private noncomputable def bwLocal557_derHd {N : ℕ} (v : Fin (N + 1) → ℂ) :
    Derivation ℂ (MR N) (MR N) :=
  ∑ j : Fin (N + 1), (C (v j) * X (bwLocal557_mulV j)) • pderiv (j, 1)

private lemma bwLocal557_sum_deriv_apply {N : ℕ} (s : Finset (Fin (N + 1)))
    (D : Fin (N + 1) → Derivation ℂ (MR N) (MR N)) (F : MR N) :
    (∑ i ∈ s, D i) F = ∑ i ∈ s, D i F := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private lemma bwLocal557_derHd_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    bwLocal557_derHd v F = derH v F := by
  rw [bwLocal557_derH_eq_sum, bwLocal557_derHd, bwLocal557_sum_deriv_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.smul_apply, smul_eq_mul]

/-- Any two of the invariant derivations `derH w`, `derH w'` commute. -/
lemma derH_comm {N : ℕ} (w w' : Fin (N + 1) → ℂ) (F : MR N) :
    derH w (derH w' F) = derH w' (derH w F) := by
  have h : ⁅bwLocal557_derHd w, bwLocal557_derHd w'⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro u
    simp only [Derivation.commutator_apply, bwLocal557_derHd_apply, Derivation.zero_apply]
    by_cases h2 : u.2 = 1
    · by_cases h1 : u.1 = 0
      · rw [bwLocal557_derH_X w' u, bwLocal557_derH_X w u, if_pos h2, if_pos h2, bwLocal557_derH_C_mul, bwLocal557_derH_C_mul,
          bwLocal557_derH_X_mulV, bwLocal557_derH_X_mulV, if_pos h1, if_pos h1]
        simp
      · rw [bwLocal557_derH_X w' u, bwLocal557_derH_X w u, if_pos h2, if_pos h2, bwLocal557_derH_C_mul, bwLocal557_derH_C_mul,
          bwLocal557_derH_X_mulV, bwLocal557_derH_X_mulV, if_neg h1, if_neg h1]
        ring
    · rw [bwLocal557_derH_X w' u, bwLocal557_derH_X w u, if_neg h2, if_neg h2, bwLocal557_derH_zero, bwLocal557_derH_zero]
      ring
  have h2 : derH w (derH w' F) - derH w' (derH w F) = 0 := by
    have hh := Derivation.commutator_apply (D1 := bwLocal557_derHd w) (D2 := bwLocal557_derHd w') F
    rw [h, Derivation.zero_apply, bwLocal557_derHd_apply, bwLocal557_derHd_apply, bwLocal557_derHd_apply, bwLocal557_derHd_apply] at hh
    exact hh.symm
  exact sub_eq_zero.mp h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.derH_transl -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### B1 `derH_transl`: the invariant derivation commutes with translation

Node `derH_transl` of the block-B split of `zero_estimate_stepwise` (see DESIGN_B.md, item B1;
it is the third of the three B1 commutation statements, together with `transl_basic` and
`derH_basic`).

`transl g` is the pull-back `F ↦ F ∘ (g ⋆ ·)` on the homogeneous coordinate ring, realised as
`MvPolynomial.aeval (bwLocal558_uT g)` for the variable substitution `bwLocal558_uT g`

* `X_{i0} ↦ X_{i0}`,
* `X_{01} ↦ X_{01} + g₀ X_{00}`,
* `X_{i1} ↦ gᵢ X_{i1}`  (`i = j.succ`),

and `derH w = w₀ X_{00} ∂_{X_{01}} + ∑ᵢ wᵢ X_{i1} ∂_{X_{i1}}` is the invariant derivation with Lie
vector `w`.  Since `G = G_a × G_m^N` is abelian, the flows of `w` and of `g` commute, so `derH w`
commutes with `transl g`.

The proof is a chain-rule computation.  `derH w` is `ℂ`-linear, so it suffices to know, for the two
relevant variables `X_{01}` (with `c = 1`) and `X_{i1}` (`i = j.succ`, with `c = gᵢ`),

`∂_{X_k}(transl g F) = c · transl g (∂_{X_k} F)`.

This is the multivariate chain rule for `pderiv` under an `aeval` substitution `u` whose derivative
along `X_k` is concentrated at `X_k` itself: if `∂_{X_k}(u i) = c · δ_{ik}` then
`∂_{X_k}(aeval u F) = c · aeval u (∂_{X_k} F)`.  We prove that general statement (`bwLocal558_pderiv_aeval_eq`)
by `MvPolynomial.induction_on`, and then verify its hypothesis for `u = bwLocal558_uT g`. -/

namespace Work.BW

/-- The variable substitution defining `transl g`, named so that `transl g = aeval (bwLocal558_uT g)` holds by
definitional equality. -/
private noncomputable def bwLocal558_uT {N : ℕ} (g : Fin (N + 1) → ℂ) : Fin (N + 1) × Fin 2 → MR N :=
  fun v => if v.2 = 0 then MvPolynomial.X v
    else if v.1 = 0 then MvPolynomial.X v + MvPolynomial.C (g 0) * MvPolynomial.X (0, 0)
    else MvPolynomial.C (g v.1) * MvPolynomial.X v

/-- `aeval u` sends `∂_k X_i` to `δ_{ik}`. -/
private lemma bwLocal558_aeval_pderiv_X {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (u : σ → MvPolynomial σ R) (k i : σ) :
    MvPolynomial.aeval (R := R) u (MvPolynomial.pderiv k (MvPolynomial.X i)) =
      Pi.single (M := fun _ => MvPolynomial σ R) k (1 : MvPolynomial σ R) i := by
  rw [MvPolynomial.pderiv_X]
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- Multivariate chain rule, in the case that the derivative of the substitution `u` in the
direction `k` is concentrated at `k` with constant coefficient `c`:
`∂_k (aeval u F) = c · aeval u (∂_k F)`. -/
private lemma bwLocal558_pderiv_aeval_eq {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (u : σ → MvPolynomial σ R) (k : σ) (c : R)
    (h : ∀ i, MvPolynomial.pderiv k (u i) =
      MvPolynomial.C c * Pi.single (M := fun _ => MvPolynomial σ R) k (1 : MvPolynomial σ R) i)
    (F : MvPolynomial σ R) :
    MvPolynomial.pderiv k (MvPolynomial.aeval (R := R) u F)
      = MvPolynomial.C c * MvPolynomial.aeval (R := R) u (MvPolynomial.pderiv k F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
      simp only [MvPolynomial.pderiv_mul, map_mul, map_add, MvPolynomial.aeval_X,
        hp, h i, bwLocal558_aeval_pderiv_X u k i]
      ring

/-- The chain-rule hypothesis for `bwLocal558_uT g` and the variable `X_{01}` (with `c = 1`). -/
private lemma bwLocal558_uT_pderiv_zero_one {N : ℕ} (g : Fin (N + 1) → ℂ) :
    ∀ i, MvPolynomial.pderiv (0,1) (bwLocal558_uT g i) =
      MvPolynomial.C (1 : ℂ) * Pi.single (M := fun _ => MR N) (0,1) (1 : MR N) i := by
  intro i
  obtain ⟨a, b⟩ := i
  fin_cases b
  · simp [bwLocal558_uT, MvPolynomial.pderiv_X]
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ a
    · simp [bwLocal558_uT, MvPolynomial.pderiv_X]
    · simp [bwLocal558_uT, MvPolynomial.pderiv_X]

/-- The chain-rule hypothesis for `bwLocal558_uT g` and the variable `X_{i1}` (`i = j.succ`), with
`c = g i.succ`. -/
private lemma bwLocal558_uT_pderiv_succ {N : ℕ} (g : Fin (N + 1) → ℂ) (i : Fin N) :
    ∀ j, MvPolynomial.pderiv (i.succ,1) (bwLocal558_uT g j) =
      MvPolynomial.C (g i.succ) * Pi.single (M := fun _ => MR N) (i.succ,1) (1 : MR N) j := by
  intro j
  obtain ⟨a, b⟩ := j
  obtain rfl | ⟨b', rfl⟩ := Fin.eq_zero_or_eq_succ b
  · simp [bwLocal558_uT, MvPolynomial.pderiv_X]
  obtain rfl | ⟨a', rfl⟩ := Fin.eq_zero_or_eq_succ a
  · simp [bwLocal558_uT, MvPolynomial.pderiv_X]
  rw [bwLocal558_uT]
  simp only [Fin.succ_ne_zero, ite_false]
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  by_cases h : a' = i
  · subst h; simp [Subsingleton.elim b' 0]
  · rw [Pi.single_eq_of_ne (show (a'.succ, b'.succ) ≠ (i.succ, (1 : Fin 2)) by simp [h])]
    simp

/-- B1c (Philippon 4.3).  The invariant derivation `derH w` commutes with every translation
`transl g`: `τ_g(δ_w F) = δ_w(τ_g F)`.  Proof: `transl g = aeval (bwLocal558_uT g)`; the two chain-rule
identities `∂_{01}∘τ_g = τ_g∘∂_{01}` and `∂_{X_{i1}}∘τ_g = gᵢ · τ_g∘∂_{X_{i1}}` reduce the claim to
the definition of `derH w`, and the remaining products are rearranged by commutativity. -/
lemma derH_transl {N : ℕ} (w g : Fin (N + 1) → ℂ) (F : MR N) :
    transl g (derH w F) = derH w (transl g F) := by
  have hU0 : bwLocal558_uT g (0,0) = MvPolynomial.X (0,0) := by simp [bwLocal558_uT]
  have hU1 : ∀ i : Fin N, bwLocal558_uT g (i.succ, 1) =
      MvPolynomial.C (g i.succ) * MvPolynomial.X (i.succ, 1) := fun i => by simp [bwLocal558_uT]
  rw [show transl g = MvPolynomial.aeval (bwLocal558_uT g) from rfl]
  have chain01 : MvPolynomial.pderiv (0,1) (MvPolynomial.aeval (bwLocal558_uT g) F)
      = MvPolynomial.aeval (bwLocal558_uT g) (MvPolynomial.pderiv (0,1) F) := by
    simpa using bwLocal558_pderiv_aeval_eq (bwLocal558_uT g) (0,1) 1 (bwLocal558_uT_pderiv_zero_one g) F
  have chainS : ∀ i : Fin N,
      MvPolynomial.pderiv (i.succ,1) (MvPolynomial.aeval (bwLocal558_uT g) F)
        = MvPolynomial.C (g i.succ) * MvPolynomial.aeval (bwLocal558_uT g) (MvPolynomial.pderiv (i.succ,1) F) :=
    fun i => bwLocal558_pderiv_aeval_eq (bwLocal558_uT g) (i.succ,1) (g i.succ) (bwLocal558_uT_pderiv_succ g i) F
  simp only [derH, map_add, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, chain01, chainS, hU0, hU1]
  rw [add_right_inj]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.foldr_two -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If a map `g` commutes with every member `f i` of a family indexed by `L`, then
`g` commutes with the fold of the family. -/
lemma foldr_comm_apply {ι α : Type*} (L : List ι) (f : ι → α → α) (g : α → α)
    (h : ∀ i z, g (f i z) = f i (g z)) (x : α) :
    g (L.foldr f x) = L.foldr f (g x) := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [h i (L.foldr f x), ih x]

/-- Two families of commuting endomorphisms: the fold of the composite family equals
the composite of the two folds. -/
lemma foldr_prod {ι α : Type*} (L : List ι) (F F' : ι → α → α)
    (hcomm : ∀ i j z, F i (F' j z) = F' j (F i z)) (x : α) :
    L.foldr F (L.foldr F' x) = L.foldr (fun i Q => F i (F' i Q)) x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [← foldr_comm_apply L F (F' i) (fun j z => (hcomm j i z).symm) (L.foldr F' x)]
    rw [ih x]

lemma foldr_two {ι α : Type*} (L : List ι) (G : ι → ℕ → α → α)
    (hmul : ∀ i n n', G i (n + n') = G i n ∘ G i n')
    (hcomm : ∀ i j n n' x, G i n (G j n' x) = G j n' (G i n x))
    (t t' : ι → ℕ) (x : α) :
    L.foldr (fun i Q => G i (t i) Q) (L.foldr (fun i Q => G i (t' i) Q) x)
      = L.foldr (fun i Q => G i (t i + t' i) Q) x := by
  have key := foldr_prod L (fun i => G i (t i)) (fun i => G i (t' i))
    (fun i j z => hcomm i j (t i) (t' j) z) x
  rw [key]
  have hfun : (fun i Q => G i (t i) (G i (t' i) Q)) = (fun i Q => G i (t i + t' i) Q) := by
    funext i Q
    rw [hmul i (t i) (t' i)]
    rfl
  rw [hfun]

end Work.BW

end

/- SOURCE: Submission.Work.BW.transl_basic -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### B1a `transl_basic`: pull-back by the translation action of `G` on the cone

Node `transl_basic` of the block-B split of `zero_estimate_stepwise` (see DESIGN_B.md; the design
table lists it under **B1**, the first wave, with no dependencies and size 0.6-1k).

All the work is bookkeeping about `MvPolynomial.aeval`.  The substitution `transl g` is, by
definition, `MvPolynomial.aeval (bwLocal560_uTrans g)` where `bwLocal560_uTrans g` is the map on variables

* `X_{i0} ↦ X_{i0}` (the `i = 0` factor included),
* `X_{01} ↦ X_{01} + g₀X_{00}`,
* `X_{i1} ↦ gᵢ X_{i1}` for `i = j.succ`.

Each of the five assertions is then read off from the corresponding property of `aeval`:
`MvPolynomial.comp_aeval_apply` for the pull-back and functoriality statements, a general gradedness
statement `bwLocal560_isWeightedHomogeneous_aeval` for the multidegree preservation, and
`MvPolynomial.aeval_X_left` for `transl (gone N) = id`.  The helpers below are `private` on purpose:
the sibling nodes of block B are all imported together, and none of them should have to worry about
names here. -/

namespace Work.BW

/-- The variable substitution defining `transl g`: `aeval (bwLocal560_uTrans g) = transl g` by definition. -/
private noncomputable def bwLocal560_uTrans {N : ℕ} (g : Fin (N + 1) → ℂ) : Fin (N + 1) × Fin 2 → MR N :=
  fun v => if v.2 = 0 then MvPolynomial.X v
    else if v.1 = 0 then MvPolynomial.X v + MvPolynomial.C (g 0) * MvPolynomial.X (0, 0)
    else MvPolynomial.C (g v.1) * MvPolynomial.X v

private lemma bwLocal560_transl_eq_aeval {N : ℕ} (g : Fin (N + 1) → ℂ) :
    transl g = MvPolynomial.aeval (bwLocal560_uTrans g) := rfl

/-- An algebra map sending every variable to a weighted homogeneous polynomial of the corresponding
weighted degree is graded: it preserves every weighted homogeneous submodule. -/
private lemma bwLocal560_isWeightedHomogeneous_aeval {M : Type*} [AddCommMonoid M] {σ τ : Type*}
    {w : τ → M} {w' : σ → M} (u : σ → MvPolynomial τ ℂ)
    (hu : ∀ i, (u i).IsWeightedHomogeneous w (w' i))
    {F : MvPolynomial σ ℂ} {m : M} (hF : F.IsWeightedHomogeneous w' m) :
    (MvPolynomial.aeval u F).IsWeightedHomogeneous w m := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum F.support
    (fun d => MvPolynomial.aeval u (MvPolynomial.monomial d (F.coeff d))) m ?_
  intro d hd
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hdeg : (∑ i ∈ d.support, (d i) • w' i) = m := by
    rw [← hF (Finsupp.mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum]
  have hmem := MvPolynomial.IsWeightedHomogeneous.prod d.support
    (fun i => u i ^ (d i)) (fun i => (d i) • w' i) (fun i _ => (hu i).pow (d i))
  rw [hdeg] at hmem
  exact hmem.C_mul _

/-- Every variable image under `bwLocal560_uTrans g` is homogeneous of its own multidegree. -/
private lemma bwLocal560_uTrans_isWeightedHomogeneous {N : ℕ} (g : Fin (N + 1) → ℂ)
    (v : Fin (N + 1) × Fin 2) :
    (bwLocal560_uTrans g v).IsWeightedHomogeneous (mdeg N) (mdeg N v) := by
  obtain ⟨i, b⟩ := v
  fin_cases b
  · simpa [bwLocal560_uTrans] using MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 0)
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simpa [bwLocal560_uTrans] using (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (0, 1)).add
        ((MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (0, 0)).C_mul (g 0))
    · simpa [bwLocal560_uTrans] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (j.succ, 1)).C_mul (g j.succ)

/-- `τ_g` preserves every multidegree piece of the homogeneous coordinate ring. -/
private lemma bwLocal560_homPiece_transl {N : ℕ} (g : Fin (N + 1) → ℂ) (d : Fin (N + 1) →₀ ℕ) (F : MR N)
    (hF : F ∈ homPiece N d) : transl g F ∈ homPiece N d := by
  rw [homPiece] at hF ⊢
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hF ⊢
  exact bwLocal560_isWeightedHomogeneous_aeval (bwLocal560_uTrans g) (bwLocal560_uTrans_isWeightedHomogeneous g) hF

/-- Composition of the substitutions: `aeval (bwLocal560_uTrans g) ∘ aeval (bwLocal560_uTrans h) = aeval (bwLocal560_uTrans (g·h))`. -/
private lemma bwLocal560_uTrans_comp {N : ℕ} (g h : Fin (N + 1) → ℂ) :
    (fun v => MvPolynomial.aeval (bwLocal560_uTrans g) (bwLocal560_uTrans h v)) = bwLocal560_uTrans (gmul g h) := by
  funext v
  obtain ⟨i, b⟩ := v
  fin_cases b
  · simp [bwLocal560_uTrans]
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [bwLocal560_uTrans, gmul, Fin.cons]; ring
    · simp [bwLocal560_uTrans, gmul, Fin.cons]; ring

/-- `τ` is a (right) action: `τ_g ∘ τ_h = τ_{g·h}`. -/
private lemma bwLocal560_transl_transl {N : ℕ} (g h : Fin (N + 1) → ℂ) (F : MR N) :
    transl g (transl h F) = transl (gmul g h) F := by
  rw [show transl g (transl h F) =
      MvPolynomial.aeval (bwLocal560_uTrans g) (MvPolynomial.aeval (bwLocal560_uTrans h) F) from rfl,
    MvPolynomial.comp_aeval_apply (bwLocal560_uTrans h) (MvPolynomial.aeval (bwLocal560_uTrans g)) F, bwLocal560_uTrans_comp]
  rfl

/-- The substitution attached to the neutral element is the identity on variables. -/
private lemma bwLocal560_uTrans_gone {N : ℕ} : bwLocal560_uTrans (gone N) = fun v => MvPolynomial.X v := by
  funext v
  obtain ⟨i, b⟩ := v
  fin_cases b
  · simp [bwLocal560_uTrans]
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [bwLocal560_uTrans, gone, Fin.cons]
    · simp [bwLocal560_uTrans, gone, Fin.cons]

/-- `τ` at the neutral element of `G` is the identity. -/
private lemma bwLocal560_transl_gone {N : ℕ} (F : MR N) : transl (gone N) F = F := by
  rw [show transl (gone N) F = MvPolynomial.aeval (bwLocal560_uTrans (gone N)) F from rfl, bwLocal560_uTrans_gone]
  exact MvPolynomial.aeval_X_left_apply F

/-- `g⁻¹ · g = 1` in `G` for `g ∈ G`. -/
private lemma bwLocal560_gmul_ginv {N : ℕ} {g : Fin (N + 1) → ℂ} (hg : InG g) : gmul (ginv g) g = gone N := by
  funext i
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · simp [gmul, ginv, gone, Fin.cons]
  · simp [gmul, ginv, gone, Fin.cons, hg j]

/-- `τ_g` is the pull-back of the action `g ⋆ ·` on cone points. -/
private lemma bwLocal560_eval_transl {N : ℕ} (g : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ) (F : MR N) :
    MvPolynomial.eval x (transl g F) = MvPolynomial.eval (coneAct g x) F := by
  have key : (fun v => MvPolynomial.eval x (bwLocal560_uTrans g v)) = coneAct g x := by
    funext v
    obtain ⟨i, b⟩ := v
    fin_cases b
    · simp [bwLocal560_uTrans, coneAct]
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simp [bwLocal560_uTrans, coneAct]
      · simp [bwLocal560_uTrans, coneAct]
  calc MvPolynomial.eval x (transl g F)
      = MvPolynomial.eval x (MvPolynomial.aeval (bwLocal560_uTrans g) F) := rfl
    _ = MvPolynomial.aeval (fun v => MvPolynomial.eval x (bwLocal560_uTrans g v)) F :=
        MvPolynomial.comp_aeval_apply (bwLocal560_uTrans g) (MvPolynomial.aeval x) F
    _ = MvPolynomial.aeval (coneAct g x) F := by rw [key]
    _ = MvPolynomial.eval (coneAct g x) F := rfl

/-- `coneAct` on the cone point over `y` is the cone point over `g · y`. -/
private lemma bwLocal560_coneAct_conePt {N : ℕ} (g : Fin (N + 1) → ℂ) (y : Fin (N + 1) → ℂ) :
    coneAct g (conePt N y) = conePt N (gmul g y) := by
  ext ⟨i, b⟩
  fin_cases b
  · simp [coneAct, conePt]
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [coneAct, conePt, gmul, Fin.cons]; ring
    · simp [coneAct, conePt, gmul, Fin.cons]

/-- B1a (Philippon 4.1, `c_i = 1`). `τ_g` is the pull-back by `g ⋆ ·`: it maps cone points over
`y` to cone points over `g y`, composes as the group law, preserves every multidegree piece, and
is inverted by `τ_{g⁻¹}` for `g ∈ G`. Proof: `MvPolynomial.aeval` bookkeeping on the variables;
each substitution is linear in its `P¹` factor. Size 0.6–1k. -/
theorem transl_basic {N : ℕ} (g h : Fin (N + 1) → ℂ) :
    (∀ (x : Fin (N + 1) × Fin 2 → ℂ) (F : MR N),
      MvPolynomial.eval x (transl g F) = MvPolynomial.eval (coneAct g x) F) ∧
    (∀ y : Fin (N + 1) → ℂ, coneAct g (conePt N y) = conePt N (gmul g y)) ∧
    (∀ F : MR N, transl g (transl h F) = transl (gmul g h) F) ∧
    (∀ (d : Fin (N + 1) →₀ ℕ) (F : MR N), F ∈ homPiece N d → transl g F ∈ homPiece N d) ∧
    (InG g → ∀ F : MR N, transl (ginv g) (transl g F) = F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x F; exact bwLocal560_eval_transl g x F
  · intro y; exact bwLocal560_coneAct_conePt g y
  · intro F; exact bwLocal560_transl_transl g h F
  · intro d F hF; exact bwLocal560_homPiece_transl g d F hF
  · intro hg F
    rw [bwLocal560_transl_transl, bwLocal560_gmul_ginv hg, bwLocal560_transl_gone]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bwScale -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The torus action on the coordinate ring of `(P¹)^{N+1}`.

`scaleEnd N lam` is the ℂ-algebra endomorphism of `MR N = ℂ[X_{i,0},X_{i,1}]` sending
`X_{i,j} ↦ lam i * X_{i,j}`.  `wtPow N lam d = ∏ᵢ lamᵢ^{dᵢ}` and `degSup N φ` is the finite set
of multidegrees of the monomials of `φ`.
-/

namespace Work.BW

open MvPolynomial

/-- The scaling endomorphism `X_{i,j} ↦ lam i * X_{i,j}` of `MR N`. -/
noncomputable def scaleEnd (N : ℕ) (lam : Fin (N + 1) → ℂ) : MR N →ₐ[ℂ] MR N :=
  MvPolynomial.aeval (fun v : Fin (N + 1) × Fin 2 => MvPolynomial.C (lam v.1) * MvPolynomial.X v)

/-- The weight `∏ᵢ lamᵢ^{dᵢ}` attached to a multidegree `d`. -/
noncomputable def wtPow (N : ℕ) (lam : Fin (N + 1) → ℂ) (d : Fin (N + 1) →₀ ℕ) : ℂ :=
  ∏ i, lam i ^ (d i)

/-- The finite set of multidegrees of the monomials occurring in `φ`. -/
noncomputable def degSup (N : ℕ) (φ : MR N) : Finset (Fin (N + 1) →₀ ℕ) :=
  φ.support.image (Finsupp.weight (mdeg N))

/-- The inverse of a torus point, as a plain complex point. -/
noncomputable def invPt {N : ℕ} (lam : Fin (N + 1) → ℂˣ) : Fin (N + 1) → ℂ :=
  fun i => ((lam i)⁻¹ : ℂˣ)

variable {N : ℕ}

lemma scaleEnd_X (lam : Fin (N + 1) → ℂ) (v : Fin (N + 1) × Fin 2) :
    scaleEnd N lam (MvPolynomial.X v) = MvPolynomial.C (lam v.1) * MvPolynomial.X v := by
  simp [scaleEnd]

lemma scaleEnd_monomial_aux (lam mu : Fin (N + 1) → ℂ) (v : Fin (N + 1) × Fin 2) :
    scaleEnd N lam (MvPolynomial.C (mu v.1) * MvPolynomial.X v) =
      MvPolynomial.C (lam v.1 * mu v.1) * MvPolynomial.X v := by
  rw [map_mul, scaleEnd_X]
  have h : (scaleEnd N lam) (MvPolynomial.C (mu v.1)) = MvPolynomial.C (mu v.1) := by
    simp [scaleEnd]
  rw [h, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm (mu v.1) (lam v.1)]

lemma scaleEnd_comp (lam mu : Fin (N + 1) → ℂ) :
    (scaleEnd N lam).comp (scaleEnd N mu) = scaleEnd N (fun i => lam i * mu i) := by
  rw [scaleEnd, scaleEnd, scaleEnd, MvPolynomial.comp_aeval]
  congr 1
  funext v
  exact scaleEnd_monomial_aux lam mu v

lemma scaleEnd_one : scaleEnd N (fun _ : Fin (N + 1) => (1 : ℂ)) = AlgHom.id ℂ (MR N) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp [scaleEnd_X]

lemma scaleEnd_mul_invPt (lam : Fin (N + 1) → ℂˣ) :
    (fun i => (lam i : ℂ) * invPt lam i) = fun _ : Fin (N + 1) => (1 : ℂ) := by
  funext i
  simp [invPt]

lemma scaleEnd_invPt_mul (lam : Fin (N + 1) → ℂˣ) :
    (fun i => invPt lam i * (lam i : ℂ)) = fun _ : Fin (N + 1) => (1 : ℂ) := by
  funext i
  simp [invPt]

lemma scaleEnd_comp_invPt (lam : Fin (N + 1) → ℂˣ) :
    (scaleEnd N (fun i => (lam i : ℂ))).comp (scaleEnd N (invPt lam)) = AlgHom.id ℂ (MR N) := by
  rw [scaleEnd_comp, scaleEnd_mul_invPt, scaleEnd_one]


lemma scaleEnd_invPt_comp (lam : Fin (N + 1) → ℂˣ) :
    (scaleEnd N (invPt lam)).comp (scaleEnd N (fun i => (lam i : ℂ))) = AlgHom.id ℂ (MR N) := by
  rw [scaleEnd_comp, scaleEnd_invPt_mul, scaleEnd_one]

lemma wtPow_pt (t : ℂ) (c : Fin (N + 1) → ℕ) (e : Fin (N + 1) →₀ ℕ) :
    wtPow N (fun i => t ^ (c i)) e = t ^ (∑ i, c i * e i) := by
  rw [wtPow]
  have h : ∀ i : Fin (N + 1), (t ^ (c i)) ^ (e i) = t ^ (c i * e i) := fun i => by rw [pow_mul]
  simp only [h]
  rw [Finset.prod_pow_eq_pow_sum]

/-- The quotient class of a scaled sum of multihomogeneous components, expanded. -/
lemma mk_scale_sum (p : Ideal (MR N)) (D : Finset (Fin (N + 1) →₀ ℕ)) (t : ℂ)
    (c : Fin (N + 1) → ℕ) (r : MR N) :
    (Ideal.Quotient.mkₐ ℂ p)
        (∑ e ∈ D, wtPow N (fun i => t ^ (c i)) e •
          MvPolynomial.weightedHomogeneousComponent (mdeg N) e r)
      = ∑ e ∈ D, (algebraMap ℂ (MR N ⧸ p) t) ^ (∑ i, c i * e i) *
          (Ideal.Quotient.mkₐ ℂ p) (MvPolynomial.weightedHomogeneousComponent (mdeg N) e r) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHomClass.commutes, wtPow_pt, map_pow]

end Work.BW

end

/- SOURCE: Submission.Work.BW.linWeight_inj -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic tool: if `c0` beats `M` and both `S, S'` are `≤ M`, then the value
`c0 * a + S` determines `a`. -/
private theorem bwLocal562_sep_arith {c0 M S S' : ℕ} (hM : M < c0) (hS : S ≤ M) (hS' : S' ≤ M) :
    ∀ a b, c0 * a + S = c0 * b + S' → a = b := by
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · have hb : a + 1 ≤ b := h
    have hlt : c0 * a + S < c0 * b + S' := by
      calc c0 * a + S ≤ c0 * a + M := Nat.add_le_add_left hS _
        _ < c0 * a + c0 := by rw [Nat.add_lt_add_iff_left]; exact hM
        _ = c0 * (a + 1) := (Nat.mul_succ c0 a).symm
        _ ≤ c0 * b := Nat.mul_le_mul_left c0 hb
        _ ≤ c0 * b + S' := Nat.le_add_right _ _
    exact absurd hab (ne_of_lt hlt)
  · exact h
  · have ha : b + 1 ≤ a := h
    have hlt : c0 * b + S' < c0 * a + S := by
      calc c0 * b + S' ≤ c0 * b + M := Nat.add_le_add_left hS' _
        _ < c0 * b + c0 := by rw [Nat.add_lt_add_iff_left]; exact hM
        _ = c0 * (b + 1) := (Nat.mul_succ c0 b).symm
        _ ≤ c0 * a := Nat.mul_le_mul_left c0 ha
        _ ≤ c0 * a + S := Nat.le_add_right _ _
    exact absurd hab.symm (ne_of_lt hlt)

/-- Separating linear weights for a finite set of functions `Fin n → ℕ`.
Proved by induction on `n`, peeling off the coordinate at `0`: the head
coordinate gets a coefficient larger than every value the tail-weight can take,
so the total weight recovers the head, and then injectivity of the tail weight
finishes. -/
theorem linWeight_inj_fun {n : ℕ} (D : Finset (Fin n → ℕ)) :
    ∃ c : Fin n → ℕ, ∀ d ∈ D, ∀ d' ∈ D,
      (∑ i, c i * d i) = (∑ i, c i * d' i) → d = d' := by
  induction n with
  | zero =>
      exact ⟨fun i => i.elim0, by intro d _ d' _ _; exact Subsingleton.elim d d'⟩
  | succ n ih =>
      let T : Finset (Fin n → ℕ) := D.image (fun d : Fin (n+1) → ℕ => fun i : Fin n => d i.succ)
      obtain ⟨c', hc'⟩ := ih T
      let S : (Fin n → ℕ) → ℕ := fun t => ∑ i, c' i * t i
      let M : ℕ := T.sup S
      refine ⟨Fin.cons (M + 1) c', ?_⟩
      intro d hd d' hd' hsum
      have hdT : (fun i : Fin n => d i.succ) ∈ T := by
        simp only [T, Finset.mem_image]; exact ⟨d, hd, rfl⟩
      have hdT' : (fun i : Fin n => d' i.succ) ∈ T := by
        simp only [T, Finset.mem_image]; exact ⟨d', hd', rfl⟩
      have hSd : S (fun i : Fin n => d i.succ) ≤ M := by
        simp only [M]; exact Finset.le_sup hdT
      have hSd' : S (fun i : Fin n => d' i.succ) ≤ M := by
        simp only [M]; exact Finset.le_sup hdT'
      have hsum' : (M + 1) * d 0 + S (fun i : Fin n => d i.succ)
          = (M + 1) * d' 0 + S (fun i : Fin n => d' i.succ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
        simp only [Fin.cons_zero, Fin.cons_succ] at hsum
        simpa only [S] using hsum
      have h0 : d 0 = d' 0 :=
        bwLocal562_sep_arith (Nat.lt_succ_self M) hSd hSd' (d 0) (d' 0) hsum'
      have htail : (fun i : Fin n => d i.succ) = (fun i : Fin n => d' i.succ) := by
        have hcancel : S (fun i : Fin n => d i.succ) = S (fun i : Fin n => d' i.succ) := by
          rw [h0] at hsum'
          exact Nat.add_left_cancel hsum'
        exact hc' (fun i : Fin n => d i.succ) hdT (fun i : Fin n => d' i.succ) hdT' hcancel
      have htail' : Fin.tail d = Fin.tail d' := htail
      rw [← Fin.cons_self_tail d, ← Fin.cons_self_tail d', h0, htail']

theorem linWeight_inj {n : ℕ} (D : Finset (Fin n →₀ ℕ)) :
    ∃ c : Fin n → ℕ, ∀ d ∈ D, ∀ d' ∈ D,
      (∑ i, c i * d i) = (∑ i, c i * d' i) → d = d' := by
  obtain ⟨c, hc⟩ := linWeight_inj_fun (D.image (fun d : Fin n →₀ ℕ => (⇑d : Fin n → ℕ)))
  refine ⟨c, ?_⟩
  intro d hd d' hd' hsum
  have hmem : (⇑d : Fin n → ℕ) ∈ D.image (fun d : Fin n →₀ ℕ => (⇑d : Fin n → ℕ)) :=
    Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hmem' : (⇑d' : Fin n → ℕ) ∈ D.image (fun d : Fin n →₀ ℕ => (⇑d : Fin n → ℕ)) :=
    Finset.mem_image.mpr ⟨d', hd', rfl⟩
  have hfun : (⇑d : Fin n → ℕ) = (⇑d' : Fin n → ℕ) := hc _ hmem _ hmem' hsum
  exact Finsupp.ext (fun i => congr_fun hfun i)

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_smul_pow_eq_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- If a `ℂ`-algebra integral domain `K` satisfies the polynomial-type relation
`∑ a ∈ s, (algebraMap ℂ K t) ^ (n a) * c a = 0` for all nonzero complex `t`,
where the exponents `n a` are pairwise distinct on `s`, then every coefficient
`c a` is zero.

The proof evaluates the polynomial `P = ∑ a ∈ s, C (c a) * X ^ (n a) ∈ K[X]`
at the infinitely many points `algebraMap ℂ K t`, `t ≠ 0`.  Since `algebraMap ℂ K`
is injective (a ring map from a field to a nontrivial ring) these give infinitely
many distinct roots of `P`, forcing `P = 0`; reading off the coefficient of
`X ^ (n a)` (nonzero terms are separated by the injectivity hypothesis on `n`)
gives `c a = 0`. -/
theorem sum_smul_pow_eq_zero {ι K : Type*} [CommRing K] [IsDomain K] [Algebra ℂ K]
    (s : Finset ι) (c : ι → K) (n : ι → ℕ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, n a = n b → a = b)
    (h : ∀ t : ℂ, t ≠ 0 → ∑ a ∈ s, (algebraMap ℂ K t) ^ (n a) * c a = 0) :
    ∀ a ∈ s, c a = 0 := by
  -- The structure map `ℂ → K` is injective since `ℂ` is a field and `K` is nontrivial.
  have halg_inj : Function.Injective (algebraMap ℂ K) := by
    intro x y hxy
    have hsub : algebraMap ℂ K (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_contra hne
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
    have h2 : algebraMap ℂ K ((x - y) * (x - y)⁻¹) = (1 : K) := by
      rw [mul_inv_cancel₀ hz, map_one]
    rw [map_mul, hsub, zero_mul] at h2
    exact one_ne_zero h2.symm
  -- The polynomial whose values are given by the hypothesis.
  set P : K[X] := ∑ a ∈ s, Polynomial.C (c a) * Polynomial.X ^ (n a) with hP
  -- Every `algebraMap ℂ K t`, `t ≠ 0`, is a root of `P`.
  have hroot : ∀ t : ℂ, t ≠ 0 → P.IsRoot (algebraMap ℂ K t) := by
    intro t ht
    show P.eval (algebraMap ℂ K t) = 0
    rw [hP, Polynomial.eval_finsetSum]
    have heq : (∑ a ∈ s, (Polynomial.C (c a) * Polynomial.X ^ (n a)).eval (algebraMap ℂ K t))
        = ∑ a ∈ s, (algebraMap ℂ K t) ^ (n a) * c a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_comm _ _
    rw [heq]
    exact h t ht
  -- Infinitely many roots: the numbers `algebraMap ℂ K ((m : ℂ) + 1)` are distinct.
  have hInf : Set.Infinite {x : K | Polynomial.IsRoot P x} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => algebraMap ℂ K ((m : ℂ) + 1)) ?_ ?_
    · intro m1 m2 hmm
      have hcast : (m1 : ℂ) + 1 = (m2 : ℂ) + 1 := halg_inj hmm
      have : (m1 : ℂ) = (m2 : ℂ) := by simpa using hcast
      exact Nat.cast_injective this
    · intro m
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by
        have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Nat.cast_ne_zero]
        exact Nat.succ_ne_zero m
      exact hroot _ hm1
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hInf
  intro a ha
  have hcoeff : P.coeff (n a) = 0 := by rw [hP0, Polynomial.coeff_zero]
  -- The coefficient of `X ^ (n a)` in `P` is exactly `c a`.
  have hcoeff' : P.coeff (n a) = c a := by
    rw [hP, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => by
      rw [Polynomial.coeff_C_mul_X_pow,
          if_neg (fun hnab => hba (hinj a ha b hb hnab).symm)])]
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_pos rfl
  rw [hcoeff'] at hcoeff
  exact hcoeff

end Work.BW

end

/- SOURCE: Submission.Work.BW.bwExtract -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Multihomogeneous components of an element of a torus-invariant ideal

If a prime ideal `p` of `MR N` is invariant under the torus action `scaleEnd`, then every
element of `p` has all its multihomogeneous components in `p` (i.e. `p` is multihomogeneous).
-/

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

private lemma bwLocal564_wtPow_add' (lam : Fin (N+1) → ℂ) (d d' : Fin (N+1) →₀ ℕ) :
    wtPow N lam (d + d') = wtPow N lam d * wtPow N lam d' := by
  simp only [wtPow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma bwLocal564_wtPow_smul_single (lam : Fin (N+1) → ℂ) (n : ℕ) (i : Fin (N+1)) :
    wtPow N lam (n • Finsupp.single i 1) = lam i ^ n := by
  rw [wtPow, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hj, smul_zero, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma bwLocal564_wtPow_weight_eq_prod (lam : Fin (N+1) → ℂ) (m : (Fin (N+1) × Fin 2) →₀ ℕ) :
    wtPow N lam (Finsupp.weight (mdeg N) m) = m.prod (fun v k => lam v.1 ^ k) := by
  classical
  induction m using Finsupp.induction with
  | zero => simp [wtPow]
  | single_add a b f haf hb ih =>
    have h1 : Finsupp.weight (mdeg N) ((fun₀ | a => b) + f)
        = b • Finsupp.single a.1 1 + Finsupp.weight (mdeg N) f := by
      rw [map_add, Finsupp.weight_single]
      rfl
    rw [h1, bwLocal564_wtPow_add', bwLocal564_wtPow_smul_single, ih,
      Finsupp.prod_add_index' (by intro x; simp) (by intro x y z; rw [pow_add]),
      Finsupp.prod_single_index (by simp)]

private lemma bwLocal564_scaleEnd_monomial' (lam : Fin (N+1) → ℂ) (m : (Fin (N+1) × Fin 2) →₀ ℕ) (a : ℂ) :
    scaleEnd N lam (MvPolynomial.monomial m a)
      = wtPow N lam (Finsupp.weight (mdeg N) m) • MvPolynomial.monomial m a := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : (scaleEnd N lam) (MvPolynomial.C a) = MvPolynomial.C a := by simp [scaleEnd]
  rw [hC]
  have hP : (scaleEnd N lam) (m.prod fun n e => MvPolynomial.X n ^ e)
      = MvPolynomial.C (wtPow N lam (Finsupp.weight (mdeg N) m)) *
        (m.prod fun n e => MvPolynomial.X n ^ e) := by
    show (scaleEnd N lam) (m.support.prod fun n => MvPolynomial.X n ^ m n) = _
    rw [map_prod]
    rw [Finset.prod_congr rfl (fun n _ => by rw [map_pow, scaleEnd_X, mul_pow, ← map_pow])]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hbridge : (∏ x ∈ m.support, lam x.1 ^ m x) = m.prod (fun v k => lam v.1 ^ k) := rfl
    rw [← map_prod, hbridge, bwLocal564_wtPow_weight_eq_prod]
  rw [hP, ← MvPolynomial.C_mul']
  ring

private lemma bwLocal564_scaleEnd_of_mem' (lam : Fin (N+1) → ℂ) {d : Fin (N+1) →₀ ℕ} {φ : MR N}
    (h : φ ∈ homPiece N d) : scaleEnd N lam φ = wtPow N lam d • φ := by
  have key : ∀ (p : MR N), p.IsWeightedHomogeneous (mdeg N) d →
      scaleEnd N lam p = wtPow N lam d • p := by
    intro p hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q hp hq ihp ihq => rw [map_add, ihp, ihq, smul_add]
    | monomial m a hm =>
      rw [bwLocal564_scaleEnd_monomial']
      congr 1
      rw [show (Finsupp.weight (mdeg N) m) = d from hm]
  exact key φ h

private lemma bwLocal564_sum_components_degSup' (φ : MR N) :
    ∑ d ∈ degSup N φ, MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ = φ := by
  have h := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) φ
  rw [finsum_eq_sum_of_support_subset
    (f := fun d => MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ)
    (s := degSup N φ) ?_] at h
  · exact h
  · intro d hd
    rw [Function.mem_support] at hd
    by_contra hmem
    rw [Finset.mem_coe] at hmem
    exact hd (MvPolynomial.weightedHomogeneousComponent_eq_zero' d φ
      (fun m hm hw => hmem (Finset.mem_image.mpr ⟨m, hm, hw⟩)))

private lemma bwLocal564_scaleEnd_apply_local (lam : Fin (N+1) → ℂ) (φ : MR N) :
    scaleEnd N lam φ =
      ∑ d ∈ degSup N φ,
        wtPow N lam d • MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ := by
  calc scaleEnd N lam φ
      = scaleEnd N lam (∑ d ∈ degSup N φ,
          MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ) := by
        rw [bwLocal564_sum_components_degSup']
    _ = ∑ d ∈ degSup N φ,
          scaleEnd N lam (MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ) := by
        rw [map_sum]
    _ = ∑ d ∈ degSup N φ,
          wtPow N lam d • MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ := by
        exact Finset.sum_congr rfl fun d _ =>
          bwLocal564_scaleEnd_of_mem' lam (MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) φ d)


/-- The torus scaling acts on a polynomial by scaling each multihomogeneous component by the
corresponding weight.  (Proved here from scratch so that this file is self-contained.) -/
theorem scaleEnd_components_formula {N : ℕ} (lam : Fin (N + 1) → ℂ) (φ : MR N) :
    scaleEnd N lam φ =
      ∑ d ∈ degSup N φ,
        wtPow N lam d • MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ :=
  bwLocal564_scaleEnd_apply_local lam φ

/-- Auxiliary form of `components_mem_of_scale_inv`, taking the diagonalisation formula for
`scaleEnd` as an explicit hypothesis. -/
theorem components_mem_of_scale_inv_aux (p : Ideal (MR N)) (hp : p.IsPrime)
    (hinv : ∀ (lam : Fin (N + 1) → ℂˣ) (r : MR N), r ∈ p →
      scaleEnd N (fun i => (lam i : ℂ)) r ∈ p)
    (hform : ∀ (lam : Fin (N + 1) → ℂ) (φ : MR N), scaleEnd N lam φ =
      ∑ d ∈ degSup N φ,
        wtPow N lam d • MvPolynomial.weightedHomogeneousComponent (mdeg N) d φ)
    {r : MR N} (hr : r ∈ p) (d : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.weightedHomogeneousComponent (mdeg N) d r ∈ p := by
  classical
  haveI := hp
  by_cases hd : d ∈ degSup N r
  · obtain ⟨c, hc⟩ := linWeight_inj (degSup N r)
    have key : ∀ t : ℂ, t ≠ 0 → ∑ e ∈ degSup N r,
        (algebraMap ℂ (MR N ⧸ p) t) ^ (∑ i, c i * e i) *
          (Ideal.Quotient.mkₐ ℂ p)
            (MvPolynomial.weightedHomogeneousComponent (mdeg N) e r) = 0 := by
      intro t ht
      rw [← mk_scale_sum p (degSup N r) t c r]
      change Ideal.Quotient.mk p _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h1 : scaleEnd N (fun i => t ^ (c i)) r ∈ p := by
        have h2 := hinv (fun i => Units.mk0 (t ^ (c i)) (pow_ne_zero _ ht)) r hr
        simpa using h2
      rwa [hform] at h1
    have h3 := sum_smul_pow_eq_zero (s := degSup N r)
      (fun e => (Ideal.Quotient.mkₐ ℂ p)
        (MvPolynomial.weightedHomogeneousComponent (mdeg N) e r))
      (fun e => ∑ i, c i * e i) (fun a ha b hb h => hc a ha b hb h) key d hd
    change Ideal.Quotient.mk p
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d r) = 0 at h3
    rwa [Ideal.Quotient.eq_zero_iff_mem] at h3
  · rw [MvPolynomial.weightedHomogeneousComponent_eq_zero' _ _
      (fun m hm hw => hd (Finset.mem_image.mpr ⟨m, hm, hw⟩))]
    exact Submodule.zero_mem _

/-- Every multihomogeneous component of an element of a prime ideal invariant under the torus
action again lies in the ideal. -/
theorem components_mem_of_scale_inv (p : Ideal (MR N)) (hp : p.IsPrime)
    (hinv : ∀ (lam : Fin (N + 1) → ℂˣ) (r : MR N), r ∈ p →
      scaleEnd N (fun i => (lam i : ℂ)) r ∈ p)
    {r : MR N} (hr : r ∈ p) (d : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.weightedHomogeneousComponent (mdeg N) d r ∈ p :=
  components_mem_of_scale_inv_aux p hp hinv bwLocal564_scaleEnd_apply_local hr d

end Work.BW

end

/- SOURCE: Submission.Work.BW.map_scaleEnd_eq_self -/
section


/-!
# The scaling action on associated primes of the coordinate ring of `(P¹)^{N+1}`

Let `MR N = ℂ[X_{i,0}, X_{i,1}]_{i ≤ N}` and let `scaleEnd N lam` be the ℂ-algebra endomorphism
sending `X_{i,j} ↦ lam i * X_{i,j}`.  For `lam` a tuple of *units* this endomorphism is an
automorphism, with inverse `scaleEnd N (invPt lam)`.

The main result: if an ideal `I` is stable under all the endomorphisms `scaleEnd N lam`
(`lam : Fin (N+1) → ℂ` arbitrary), then every associated prime `p` of the module
`R ⧸ I` is stable under the automorphisms `scaleEnd N lam` for `lam` a tuple of units.
Equivalently, `p` is invariant under the torus action.

The proof: stability of `I` under all scalings makes it stable under the *invertible* scalings
`σ_μ`, so `σ_μ` induces an automorphism of `R ⧸ I`; consequently `σ_μ (p)` is again an associated
prime of `R ⧸ I`.  Since there are only finitely many associated primes, the orbit of `p` under any
one-parameter family of scalings is finite, so some iterate `σ_μ^m p = p` with `1 ≤ m ≤ #Ass`.
The automorphisms `σ_μ` commute with the action, so `σ_μ^{m!} p = p`.  Finally every tuple of units
`lam` has a `k`-th root `μ` for every `k ≥ 1`; taking `k = #Ass !` gives
`σ_lam p = σ_μ^{k} p = p`.
-/

open MvPolynomial

set_option linter.style.haveILetI false

namespace Work.BW

variable {N : ℕ}

/-- `scaleEnd N lam` for a tuple of units, as an algebra equivalence. -/
private noncomputable def bwLocal565_scaleAlgEquiv (N : ℕ) (lam : Fin (N + 1) → ℂˣ) : MR N ≃ₐ[ℂ] MR N :=
  AlgEquiv.ofAlgHom (scaleEnd N (fun i => (lam i : ℂ))) (scaleEnd N (invPt lam))
    (scaleEnd_comp_invPt lam) (scaleEnd_invPt_comp lam)

/-- The scaling equivalence acts on ideals through `scaleEnd`. -/
private lemma bwLocal565_scaleAlgEquiv_apply_eq (N : ℕ) (lam : Fin (N + 1) → ℂˣ) (I : Ideal (MR N)) :
    Ideal.map (bwLocal565_scaleAlgEquiv N lam) I = Ideal.map (scaleEnd N (fun i => (lam i : ℂ))) I := rfl

/-- A scaling-stable ideal is stable under the scaling equivalences. -/
private lemma bwLocal565_map_scaleAlgEquiv_eq (I : Ideal (MR N))
    (hσI : ∀ (lam : Fin (N + 1) → ℂ) (r : MR N), r ∈ I → scaleEnd N lam r ∈ I)
    (lam : Fin (N + 1) → ℂˣ) : Ideal.map (bwLocal565_scaleAlgEquiv N lam) I = I := by
  rw [bwLocal565_scaleAlgEquiv_apply_eq]
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact hσI (fun i => (lam i : ℂ)) r hr
  · intro r hr
    have hx : scaleEnd N (invPt lam) r ∈ I := hσI (invPt lam) r hr
    have h1 : scaleEnd N (fun i => (lam i : ℂ)) (scaleEnd N (invPt lam) r) = r := by
      have h := congrArg (fun (f : MR N →ₐ[ℂ] MR N) => f r) (scaleEnd_comp_invPt lam)
      simpa using h
    rw [← h1]
    exact Ideal.mem_map_of_mem (scaleEnd N (fun i => (lam i : ℂ))) hx

/-- The scaling of `invPt lam` is a left inverse of the scaling of `lam` on ideals. -/
private lemma bwLocal565_map_invPt_scaleEnd (lam : Fin (N + 1) → ℂˣ) (p : Ideal (MR N)) :
    Ideal.map (scaleEnd N (invPt lam)) (Ideal.map (scaleEnd N (fun i => (lam i : ℂ))) p) = p := by
  have hcomp : (scaleEnd N (invPt lam)).comp (scaleEnd N (fun i => (lam i : ℂ))) =
      AlgHom.id ℂ (MR N) := by
    rw [scaleEnd_comp, scaleEnd_invPt_mul, scaleEnd_one]
  rw [Ideal.map_mapₐ, hcomp, Ideal.map_idₐ]

/-- The action of the unit scalings on ideals is multiplicative. -/
private lemma bwLocal565_map_map_scaleEnd (lam nu : Fin (N + 1) → ℂˣ) (p : Ideal (MR N)) :
    Ideal.map (scaleEnd N (fun i => (lam i : ℂ)))
        (Ideal.map (scaleEnd N (fun i => (nu i : ℂ))) p) =
      Ideal.map (scaleEnd N (fun i => (((lam i) * (nu i) : ℂˣ) : ℂ))) p := by
  have h : (fun i => ((lam i : ℂ) * (nu i : ℂ))) =
      (fun i => (((lam i * nu i) : ℂˣ) : ℂ)) := by
    funext i
    simp
  rw [Ideal.map_mapₐ, scaleEnd_comp, h]

/-- An algebra equivalence fixing `I` preserves the associated primes of `R ⧸ I`. -/
private theorem bwLocal565_map_mem_associatedPrimes (I : Ideal (MR N)) (e : MR N ≃ₐ[ℂ] MR N)
    (hI : Ideal.map e I = I) {p : Ideal (MR N)}
    (hp : p ∈ associatedPrimes (MR N) (MR N ⧸ I)) :
    Ideal.map e p ∈ associatedPrimes (MR N) (MR N ⧸ I) := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp ⊢
  obtain ⟨hpprime, x, hpx⟩ := hp
  haveI := hpprime
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨inferInstance, Ideal.Quotient.mk I (e r), ?_⟩
  rw [hpx]
  have hmem : ∀ a : MR N, e a ∈ I ↔ a ∈ I := by
    intro a
    constructor
    · intro ha
      rw [← hI] at ha
      rw [Ideal.mem_map_iff_of_surjective e e.surjective] at ha
      obtain ⟨b, hb, hba⟩ := ha
      have : b = a := e.injective hba
      rwa [← this]
    · intro ha
      rw [← hI]
      exact Ideal.mem_map_of_mem e ha
  have hsmul : ∀ (b x : MR N), b • (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (b * x) := by
    intro b x
    rw [← Ideal.Quotient.mk_eq_mk,
      ← Submodule.Quotient.mk_smul (p := (I : Submodule (MR N) (MR N))) b x]
    simp
  have key : ∀ a : MR N,
      a ∈ Ideal.map e ((⊥ : Submodule (MR N) (MR N ⧸ I)).colon {Ideal.Quotient.mk I r}) ↔
        a * e r ∈ I := by
    intro a
    rw [Ideal.mem_map_iff_of_surjective e e.surjective]
    constructor
    · rintro ⟨b, hb, hba⟩
      rw [Submodule.mem_colon_singleton, hsmul] at hb
      simp only [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hb
      rw [← hba, ← map_mul]
      exact (hmem (b * r)).mpr hb
    · intro ha
      refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      rw [Submodule.mem_colon_singleton, hsmul, Submodule.mem_bot,
        Ideal.Quotient.eq_zero_iff_mem]
      rw [(hmem (e.symm a * r)).symm]
      rwa [map_mul, e.apply_symm_apply]
  ext a
  rw [key a, Submodule.mem_colon_singleton, hsmul]
  simp only [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]

/-- The scaling of a unit tuple preserves the associated primes of `R ⧸ I`. -/
private lemma bwLocal565_scaleEnd_mem_associatedPrimes (I : Ideal (MR N))
    (hσI : ∀ (lam : Fin (N + 1) → ℂ) (r : MR N), r ∈ I → scaleEnd N lam r ∈ I)
    (lam : Fin (N + 1) → ℂˣ) {p : Ideal (MR N)}
    (hp : p ∈ associatedPrimes (MR N) (MR N ⧸ I)) :
    Ideal.map (scaleEnd N (fun i => (lam i : ℂ))) p ∈ associatedPrimes (MR N) (MR N ⧸ I) := by
  have h := bwLocal565_map_mem_associatedPrimes I (bwLocal565_scaleAlgEquiv N lam) (bwLocal565_map_scaleAlgEquiv_eq I hσI lam) hp
  rwa [bwLocal565_scaleAlgEquiv_apply_eq] at h

/-- The action of a unit tuple of scalars on ideals. -/
private noncomputable def bwLocal565_scaleId (N : ℕ) (nu : Fin (N + 1) → ℂˣ) :
    Ideal (MR N) → Ideal (MR N) :=
  fun q => Ideal.map (scaleEnd N (fun i => (nu i : ℂ))) q

private lemma bwLocal565_scaleId_apply (nu : Fin (N + 1) → ℂˣ) (q : Ideal (MR N)) :
    bwLocal565_scaleId N nu q = Ideal.map (scaleEnd N (fun i => (nu i : ℂ))) q := rfl

private lemma bwLocal565_scaleId_mul (nu nu' : Fin (N + 1) → ℂˣ) (q : Ideal (MR N)) :
    bwLocal565_scaleId N (fun i => nu i * nu' i) q = bwLocal565_scaleId N nu (bwLocal565_scaleId N nu' q) := by
  rw [bwLocal565_scaleId_apply, bwLocal565_scaleId_apply, bwLocal565_scaleId_apply]
  exact (bwLocal565_map_map_scaleEnd nu nu' q).symm

private lemma bwLocal565_scaleId_one (q : Ideal (MR N)) :
    bwLocal565_scaleId N (fun _ : Fin (N + 1) => 1) q = q := by
  rw [bwLocal565_scaleId_apply]
  have h : (fun _ : Fin (N + 1) => (((1 : ℂˣ)) : ℂ)) = (fun _ => (1 : ℂ)) := by
    funext i
    simp
  rw [h, scaleEnd_one, Ideal.map_idₐ]

private lemma bwLocal565_scaleId_injective (nu : Fin (N + 1) → ℂˣ) : Function.Injective (bwLocal565_scaleId N nu) := by
  intro q q' h
  have h1 := congrArg (fun r => Ideal.map (scaleEnd N (invPt nu)) r) h
  rw [bwLocal565_scaleId_apply, bwLocal565_scaleId_apply] at h1
  rwa [bwLocal565_map_invPt_scaleEnd, bwLocal565_map_invPt_scaleEnd] at h1

private lemma bwLocal565_scaleId_pow (nu : Fin (N + 1) → ℂˣ) (k : ℕ) (q : Ideal (MR N)) :
    bwLocal565_scaleId N (fun i => nu i ^ k) q = (bwLocal565_scaleId N nu)^[k] q := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply]
    rw [show (fun i => nu i ^ 0) = (fun _ : Fin (N + 1) => 1) from
      funext (fun i => pow_zero (nu i))]
    exact bwLocal565_scaleId_one q
  | succ k ih =>
    rw [show (fun i => nu i ^ (k + 1)) = (fun i => nu i * nu i ^ k) from
      funext (fun i => pow_succ' (nu i) k)]
    rw [bwLocal565_scaleId_mul nu (fun i => nu i ^ k) q, ih, Function.iterate_succ_apply']

/-- Every tuple of units has a coordinatewise `k`-th root, for `k ≥ 1`. -/
private lemma bwLocal565_exists_root_units (lam : Fin (N + 1) → ℂˣ) (k : ℕ) (hk : 0 < k) :
    ∃ mu : Fin (N + 1) → ℂˣ, ∀ i, mu i ^ k = lam i := by
  have hex : ∀ i, ∃ w : ℂˣ, w ^ k = lam i := by
    intro i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((lam i : ℂ)) hk
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow hk.ne'] at hz
      exact (lam i).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

theorem map_scaleEnd_eq_self {N : ℕ} (I : Ideal (MR N))
    (hσI : ∀ (lam : Fin (N + 1) → ℂ) (r : MR N), r ∈ I → scaleEnd N lam r ∈ I)
    (p : Ideal (MR N)) (hp : p ∈ associatedPrimes (MR N) (MR N ⧸ I)) :
    ∀ lam : Fin (N + 1) → ℂˣ,
      Ideal.map (scaleEnd N (fun i => (lam i : ℂ))) p = p := by
  classical
  intro lam
  -- the finite set of associated primes of `R ⧸ I`
  set s : Finset (Ideal (MR N)) := (associatedPrimes.finite (MR N) (MR N ⧸ I)).toFinset with hs
  have hmem_s : ∀ q : Ideal (MR N), q ∈ s ↔ q ∈ associatedPrimes (MR N) (MR N ⧸ I) := by
    intro q
    rw [hs, Set.Finite.mem_toFinset]
  have hps : p ∈ s := (hmem_s p).mpr hp
  -- the scaling action maps `s` into itself
  have hstep : ∀ (nu : Fin (N + 1) → ℂˣ) (q : Ideal (MR N)), q ∈ s → bwLocal565_scaleId N nu q ∈ s := by
    intro nu q hq
    rw [hmem_s] at hq ⊢
    rw [bwLocal565_scaleId_apply]
    exact bwLocal565_scaleEnd_mem_associatedPrimes I hσI nu hq
  have hiter_mem : ∀ (nu : Fin (N + 1) → ℂˣ) (n : ℕ), (bwLocal565_scaleId N nu)^[n] p ∈ s := by
    intro nu n
    induction n with
    | zero => simpa using hps
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep nu _ ih
  -- pigeonhole: for every `nu` some positive power at most `#s` fixes `p`
  have key : ∀ nu : Fin (N + 1) → ℂˣ, ∃ m, 0 < m ∧ m ≤ s.card ∧ (bwLocal565_scaleId N nu)^[m] p = p := by
    intro nu
    obtain ⟨a, ha, b, hb, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (s.card + 1)) (t := s) (by simp)
        (f := fun n => (bwLocal565_scaleId N nu)^[n] p)
        (fun n _ => hiter_mem nu n)
    rw [Finset.mem_range] at ha hb
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨b - a, Nat.sub_pos_of_lt hlt, by omega,
        Function.iterate_cancel (bwLocal565_scaleId_injective nu) heq.symm⟩
    · exact ⟨a - b, Nat.sub_pos_of_lt hlt, by omega,
        Function.iterate_cancel (bwLocal565_scaleId_injective nu) heq⟩
  -- hence the factorial power fixes `p`
  have key2 : ∀ nu : Fin (N + 1) → ℂˣ, (bwLocal565_scaleId N nu)^[(s.card).factorial] p = p := by
    intro nu
    obtain ⟨m, hmpos, hmle, hm⟩ := key nu
    have haux : ∀ r : ℕ, ((bwLocal565_scaleId N nu)^[m])^[r] p = p := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, hm]
    obtain ⟨r, hr⟩ := Nat.dvd_factorial hmpos hmle
    rw [hr, Function.iterate_mul]
    exact haux r
  -- root extraction and conclusion
  obtain ⟨mu, hmu⟩ := bwLocal565_exists_root_units lam (s.card).factorial (Nat.factorial_pos _)
  have hfinal : bwLocal565_scaleId N (fun i => mu i ^ (s.card).factorial) p = p := by
    rw [bwLocal565_scaleId_pow]
    exact key2 mu
  rw [show (fun i => mu i ^ (s.card).factorial) = lam from funext hmu] at hfinal
  simpa only [bwLocal565_scaleId_apply] using hfinal

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiHom_assPrime -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `multiHom_assPrime`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
Definitions: Submission.Work.BW.Defs and Submission.Work.BW.DefsMult (namespace Work.BW).
All 19 nodes of this block are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement in place. The earlier-dispatched nodes (minkowski_basis, etc.) are also live.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name.
Mathlib (pinned) HAS: Lasker (RingTheory/Lasker.lean), associated primes, Krull height, regular sequences (RingTheory/Regular/RegularSequence.lean), the Rees depth theorem (RingTheory/Regular/Depth.lean), graded homogeneous ideals, MvPolynomial weighted homogeneity, and Polynomial.hilbertPoly. It does NOT have Cohen–Macaulay theory, Hilbert–Serre, or multigraded Hilbert polynomials.
Do not weaken numeric constants. If you believe the statement is false, give a concrete counterexample.

===== DESIGN_MULT.md =====
# BW multiplicity block: design (phase 2, 2026-09-27)

This replaces `multiplicity_prop` (BW §10) and `group_reduction` (BW §21) of `bw/DESIGN.md` with a
route through Philippon's zero estimate. The route is P86*, a stepwise form, verified in §1 below.
No other team's Lean was read.

**Sources.**
* Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF 114 (1986)
  355–383. Read in full from the Numdam text (§2–§5).
* BW §10 and §20–21, from the GDZ scan.

**Files in this directory.**
* `DefsMult.lean`: definitions, no `sorry`. Install it as `Submission/Work/BW/DefsMult.lean`,
  importing `Submission.Work.BW.Defs`, in `namespace Work.BW`.
* 19 node statement files. Each ends in `:= by sorry` and has no import or namespace lines.

**Elaboration check.** On 3.144 I built one scratch file: `import Mathlib`,
`import Submission.Work.BW.Defs`, `namespace Work.BW`, then `DefsMult` and all 19 statements. I ran

the workspace. Result: **19 `sorry` warnings, no errors** (Mathlib 5ed2965256). The workspace was
not touched.

---

## 1. P86*: verified

### 1.1 The statement

Take `G = G_a × G_m^N ⊂ (P¹)^{N+1}` and `n = N+1`. Let `A` be the analytic subgroup with Lie
algebra `W`, and let `Σ_1, …, Σ_n` be finite sets, each containing `0`.

**Hypothesis.** `P ≠ 0` has multidegree `D`, and `ord_A P ≥ T_1+⋯+T_n+1` at every point of
`Σ_1+⋯+Σ_n`.

**Conclusion.** There are a connected algebraic subgroup `G' ≠ G` and an index `j ≤ codim G'` with

    C(T_j + ℓ, ℓ) · #((Σ_j + G')/G') · H(G'; D) ≤ H(G; D),     ℓ = dim W − dim(W ∩ Lie G').

This is node `zero_estimate_stepwise`. There it is combined with `subgroup_rayDeg`, which gives
`G' = G_a^ε × ker 𝒵` and bounds `H(G'; D)` below by minors.

### 1.2 Philippon's proof (§5), with the stepwise data marked

The embedding constants are `c_i = 1` here. Def. 4.1 needs formulas of degree `c_i` for
`(h, z) ↦ h + g + Φ(z)`. On each `P¹` factor these are linear:
* `G_a`: `(x₀:x₁) ↦ (x₀ : x₁ + (g+z)x₀)`;
* `G_m`: `(x₀:x₁) ↦ (x₀ : e^{g+z}x₁)`.

A single chart covers `G`. So every `δ^x_{g}P` again has multidegree exactly `D`, and translations
are graded automorphisms of `R`.

**(a) The chain of ideals.** Philippon sets `I_1 = (𝔊, P)` and
`I_r = (𝔊, δ^x_{g}P : |x| ≤ (r−1)T, g ∈ Σ(r−1))`. Stepwise, I set

    I_{r} = (δ^x_{g}P : |x| ≤ T_1+⋯+T_{r−1},  g ∈ Σ_1+⋯+Σ_{r−1}).

Here `𝔊 = 0`, because `G` is dense in `(P¹)^{N+1}`.

Prop 4.3 says `δ^k_g δ^{k'}_{g'} I` and `δ^{k+k'}_{g+g'} I` have the same components meeting `G`.
A multi-index of order `≤ T_1+⋯+T_r` splits into one of order `≤ T_r` and one of order
`≤ T_1+⋯+T_{r−1}`. So, up to components not meeting `G`,

    I_{r+1} = (δ^{T_r}_g I_r : g ∈ Σ_r).                                        (*)

The step-`r` data `(Σ_r, T_r)` enter **only** through (*).

**(b) The chain stops, with a bounded index.** Put `Z_r = G ∩ Z(I_r)` and `d_r = dim Z_r`.
* By the hypothesis, every generator of `I_{n+1}` vanishes at `0 ∈ Σ_1+⋯+Σ_n`. So `Z_{n+1} ∋ 0`
  and `d_{n+1} ≥ 0`.
* `d_0 = n` and `d_1 = n − 1`, since `P ≠ 0` on the irreducible `G`.
* So `n−1 = d_1 ≥ d_2 ≥ ⋯ ≥ d_{n+1} ≥ 0`. There are `n+1` values in `[0, n−1]`, so a first `r ≥ 1`
  with `d_r = d_{r+1}` exists.
* Before `r` the values drop strictly, so **`d_r ≤ n − r`**.

**(c) Philippon's Lemma 5.1 at step r.**
* Some irreducible `V` of dimension `d_r` is a component of both `Z_r` and `Z_{r+1}`. (A component
  of `Z_{r+1}` of dimension `d_r` lies in a component of `Z_r` of dimension `≤ d_r`.)
* By (*) and Prop 4.4, `g + V ⊂ Z(δ^{T_r} I_r)` for every `g ∈ Σ_r`, so `Σ_r ⊂ H_V(T_r)`. This is
  where `Σ_r` and `T_r` enter.
* `H_V(0)` is a finite union of cosets of the stabiliser `G_V`, and `0 ∈ Σ_r` gives
  `G_V ⊂ H_V(T_r)`.
* Take `J' = (δ^x_{g+v}P : |x| ≤ T_1+⋯+T_{r−1}, g ∈ Σ_1+⋯+Σ_{r−1}, v ∈ V)`. Its generators have
  multidegree `D`, whatever the step sizes. Its `G`-part is `H_V(0)`.
* Prop 4.7 (Wüstholz), applied with `T = T_r`, shows that `J'` defines each `σ + G_V^0`,
  `σ ∈ S + S_0`, with length `≥ C(T_r+s, s)`, where `s = codim_A(A ∩ G_V^0)`.
* Prop 3.3 (refined Bezout, with `I₀ = 0` perfect at the points of `G`), Lemma 4.5
  (translation) and `#S ≥ #((Σ_r+G_V)/G_V)` then give the displayed inequality with
  `(Σ_r, T_r)` and `G' = G_V^0`.

**(d) The index is at most the codimension.** `G_V + v ⊂ V` for `v ∈ V`, so
`dim G' ≤ dim V = d_r ≤ n − r`. Hence **`j := r ≤ codim G'`** and `G' ≠ G`.

**(e) Monotone sequences.** With nonincreasing `(Sq m, Tq m)` (step `j` = index `m = j−1`), the
inequality at `j ≤ k` implies it at `m = k−1`. This is exactly Wüstholz's indexing in LNM 1290
Thm 1.1 (codimension `m+1` goes with `(𝒮_m, 𝒯_m)`).

**Verdict.** Every use of `(Σ, T)` in §5 is local to the step at which the chain stabilises, and the
rest of the argument is untouched. **P86* is verified**, conditional only on Philippon's §3–4 (a
published paper, widely used). One caveat: I worked from Numdam's text extraction, with some OCR
noise in the formulas.

The safest fallback is Philippon 2.1 exactly as stated (Σ(n), order nT). That version is **not**
enough for BW; see §4.

---

## 2. Block A: multigraded Hilbert functions and Bezout, without Cohen–Macaulay theory

### 2.1 Pinned Mathlib inventory (5ed2965256, grep scoped to `…/Mathlib`)

| need | status |
|---|---|
| Lasker–Noether | ✓ `RingTheory/Lasker.lean`: `IsLasker`, `IsMinimalPrimaryDecomposition`, `isLasker` |
| associated primes | ✓ `Ideal/AssociatedPrime/*`: `associatedPrimes.finite`, prime filtrations `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime` |
| minimal primes finite | ✓ `Ideal.finite_minimalPrimes_of_isNoetherianRing` |
| gradings | ✓ `MvPolynomial.weightedHomogeneousSubmodule` / `weightedHomogeneousComponent` with any `AddCommMonoid` weights; ✓ `GradedAlgebra/Homogeneous/Ideal` (prime criteria need a linearly ordered index; use `Lex (Fin (N+1) →₀ ℕ)`) |
| Hilbert polynomial | ◐ `RingTheory/Polynomial/HilbertPoly.lean` has only the power-series side (`hilbertPoly p d`); **no Hilbert–Serre**, no graded modules |
| Krull dimension | ✓ `ringKrullDim`, `Ideal.height`, `KrullsHeightTheorem.lean` (`height_le_spanRank_toENat`) |
| regular sequences | ✓ `Regular/RegularSequence.lean` (`RingTheory.Sequence.IsRegular`, permutation lemmas) |
| depth | ◐ only `Depth/Rees.lean`: `ModuleCat.exists_isRegular_tfae` (Ext characterisation) |
| regular local rings | ◐ `RegularLocalRing/Defs.lean`, `Polynomial.lean` (definitions only) |
| Cohen–Macaulay | ✗ (no `CohenMacaulay` anywhere) |
| multigraded Hilbert polynomial, multiprojective Bezout | ✗ |
| Nullstellensatz, `Module.length`, `NoetherNormalization` | ✓ |

### 2.2 Two design decisions

**(i) Single-graded via the ray `tD`.** Philippon only ever evaluates `H(·; d)` at `d = D`, and all
polynomials have multidegree exactly `D`. So define
`H(I; D) := (dim)! · lc(t ↦ dim(R/I)_{tD})` (`rayDeg`), the Hilbert polynomial of the
Segre–Veronese section `⊕_t R_{tD}`. That ring is standard graded and generated by `R_D`. Hence:
* only the **single-graded** Hilbert–Serre theorem is needed (A2);
* Philippon 3.1 becomes the exact sequence `0 → (R/I)_{(t−1)D} →·P (R/I)_{tD} → (R/(I,P))_{tD} → 0`
  (A3a);
* `H(G; D) = (N+1)!∏D_i` is `∏(tD_i+1)` (A3c);
* translation invariance (4.5) is trivial, since translations are graded automorphisms;
* subgroup degrees (B4) come from an explicit character count, with no intersection theory.

**(ii) Cohen–Macaulay is replaced by one local fact.**
* **Where CM is used.** CM enters Philippon only in Prop 3.3's second inequality, via Fact E: `J_b`
  has no embedded component through a point of `G`.
* **It is genuinely needed.** Philippon's Remark after 3.3 gives a counterexample without it.
  Also, embedded primes of dimension `δ` in the last complete intersection sit inside `Z(J')` and
  cannot be avoided by a generic combination: I checked this against the
  `(K:Q)/K` term of the exact sequence.
* **Only one fact is needed.** Here `I₀ = 0`, and by construction `J_b` is, locally at each
  `𝔪 ∈ 𝒰_b`, generated by a regular sequence. So it suffices to know:

  > Macaulay unmixedness in `ℂ[σ]_𝔪`: associated primes of `A/(f)`, for `f` regular, are minimal
  > over `(f)`.

  That follows from:
  * A5a: Matsumura 17.2 in "regular sequence" form, fully elementary (Nakayama plus one
    associated-prime step; no depth invariance);
  * A5b: depth drops by one modulo a regular element, from Mathlib's Rees theorem plus the
    `Ext` long exact sequence;
  * A5c: `ℂ[σ]_𝔪` has a regular sequence of length `|σ|` and dimension `≤ |σ|`, by Krull.

  **No general CM theory, no "regular ⇒ CM", no dimension formula.**
* **Alternatives I rejected.**
  * Chardin- or Nesterenko-style Bezout bounds need Koszul, linkage or Chow-form machinery. They are
    heavier, not lighter.
  * A "top-dimensional part via Lasker" shortcut fails at exactly the last step. The `(K:Q)/K`
    term has dimension `δ` and enters with the wrong sign.
  * Quotienting by `G'` before Bezout turns the problem into BKK mixed volumes, which is worse.

### 2.3 Block A nodes (statements in the `.lean` files)

| node | content | k lines |
|---|---|---|
| `multiHom_assPrime` (A1) | associated primes of `R/I` multihomogeneous | 1.5–3 |
| `rayHilb_poly` (A2) | eventual polynomiality of `t ↦ dim(R/I)_{tD}`, degree `≤ N+1` (Segre–Veronese reduction plus single-graded Hilbert–Serre for f.g. graded modules over `ℂ[z]`) | 4–7 |
| `rayDeg_hyperplane` (A3a) | cut by a non-zerodivisor `P ∈ R_D`: dim −1, `H` unchanged | 1–2 |
| `rayDeg_additive` (A3b) | `H(I) = ∑_{top minimal p} length((R/I)_p)·H(p)` (graded prime filtration) | 3–5 |
| `rayDeg_bot` (A3c) | `H(G;D) = (N+1)!∏D` | 0.5–1 |
| `rayDeg_mono` (A3d) | `I ≤ J`, same dim ⇒ `H(J) ≤ H(I)` | 0.3–0.6 |
| `rayDim_lt_of_lt` (A3e) | strict dimension drop along relevant primes | 1–2 |
| `refined_bezout` (A4) | Philippon 3.3 (second inequality), `I₀ = 0`, `𝒰` = cone points over `G` | 6–10 |
| `regSeq_le_dim_of_ass` (A5a) | regular-sequence length `≤ dim A/p` for `p ∈ Ass` | 1.5–2.5 |
| `regSeq_quotient` (A5b) | `A/(f)` keeps a regular sequence of length `n − \|f\|` | 1.5–3 |
| `mvpoly_local_regSeq` (A5c) | full-length regular sequence in `ℂ[σ]_𝔪`, `dim ≤ \|σ\|` | 1–2 |
| `unmixed_regSeq` (A5d) | Macaulay unmixedness in `ℂ[σ]_𝔪` | 1–2 |
| **block A total** | | **22–40k** |

**Order.**
1. **Wave 1, parallel:** A1, A2, A5a, A5b, A5c.
2. **Then:** A3a–e, which need A2, and A5d, which needs A5a–c.
3. **Then:** A4, which needs A1, A3a/b/e, A5d and Lasker.

The critical path is A2 → A3 → A4, about 12–20k.

---

## 3. Blocks B and C, and the restated nodes

| node | content | k lines | deps |
|---|---|---|---|
| `subgroup_rayDeg` (B4) | closure of `G_a^ε × ker 𝒵`: `dim = N+1−k`; `H ≥ (N+1−k)!·\|Δ_J\|·D₀^ε·∏_{i∉J}D_{i+1}` (count box classes in `ℤ^N/𝒵`; characters independent) | 2–4 | A2 |
| `zero_estimate_stepwise` (B5 = P86*) | §1.1 with explicit subgroup and degree; internally: B1 operators `δ^x_g` (Philippon 4.1–4.4), B2 connected subgroups are `G_a^ε × ker𝒵`, 𝒵 saturated (binomial ideals via character independence), B3 Wüstholz's length bound (4.6–4.7), Lemma 5.1 assembly | 9–16 | A1–A4, B4 |
| `prim_basis_from_minors` (C1) | for the `J` maximising `\|Δ_J\|∏_J a`, a basis with `∏ℛ ≤ 2^{1−ρ}(ρ!)²r^ρ\|Δ_J\|∏_J a` (Cramer gives `∑a\|x\| ≤ r∑_J a\|x\|`; then `minkowski_basis` on the `J`-projection) | 1–2 | `minkowski_basis` (dispatched) |
| `split_conditions` | the half split fits the budgets and satisfies (E0)–(E3) | 2–4 | — |
| `rank_drop_numerics` | (30) for both cases | 1.5–3 | — |
| `multiplicity_prop` (restated) | assembly, below | 3–6 | B5, C1 |
| `group_reduction` (same signature) | BW §21 with the half split | 2–4 | `multiplicity_prop`, numerics |

**Totals.**
* Blocks B and C, including `group_reduction`: **20.5–39k**.
* **The whole replacement of `multiplicity_prop` and `group_reduction`: ≈43–79k, central ≈58k.** This
  is higher than the scoping estimate of 35–65k, because the numerics and assembly are now counted
  as separate nodes.

**`multiplicity_prop` (restated).** The file carries the exact statement.
* **Hypotheses:**
  * the budgets are sums: `∑_{m≤r} Sq m ≤ 𝒮` and `∑ Tq m ≤ 𝒯`, as on BW p. 32; the dispatched draft
    had dropped this;
  * `1 ≤ 𝒟₀`;
  * (E0) `(r+1)𝒟_j < Tq 0 + 1`, which excludes point collisions for `G_a × ker χ`;
  * (E1) for `m < r` and `|e| = m+1`: `(r+1)!/(r−m)!·𝒟^e < (Sq m+1)·C(Tq m+m+1, m+1)`. This
    excludes transversal subgroups (`ℓ = k`). The factor `(r+1)!/(r−m)!` is Philippon's
    normalisation;
  * (E2) `(r+1)!∏𝒟 < (Sq r+1)·C(Tq r+r, r)`, which excludes `0 × 1`;
  * (E3) `(r+1)!∏_{i≥1}𝒟_i < (Sq(r−1)+1)·C(Tq(r−1)+r−1, r−1)`, which excludes `G_a × 1`;
  * `B` is **integral**;
  * `‖∑B_iℓ_i‖ < π/𝒮`.
* **Conclusion:** there is `1 ≤ ρ < r` such that for every `a > 0` there are a primitive `M ∋ B`
  (ℚ-span) and a `ρ`-set `J` with
  * **case `G_a × H'`:** `∏ℛ·(Sq(ρ−1)+1)·C(Tq(ρ−1)+ρ−1, ρ−1) ≤ constA·∏_J a_i𝒟_i`, or
  * **case `0 × H'`:** `∏ℛ·(Sq ρ+1)·C(Tq ρ+ρ, ρ) ≤ constB·𝒟₀∏_J a_i𝒟_i`.

  Here `constA = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r+1−ρ)!` and `constB = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r−ρ)!`.

**Proof plan for `multiplicity_prop`.**
1. **Degree-zero coordinates.** Let `Z = {i ≥ 1 : 𝒟_i < 1}`; then `deg_{Y_i}P = 0` for `i ∈ Z`.
   * Work on `G/T_Z = G_a × G_m^{Z^c}` with `W̄ = π(W)`. This is needed because P86* requires
     `D_i ≥ 1`, and padding with `D_i = 1` would cost up to `2^I/D_i` per coordinate.
   * `ℓ` is unchanged: `dim W − dim(W∩Lie G') = dim W̄ − dim(W̄∩Lie Ḡ')` when `Lie G' ⊇ Lie T_Z`.
   * The conditions for `Ḡ` follow from (E0)–(E1), because `(r'+1)!/(r'−m)! ≤ (r+1)!/(r−m)!`.
   * The quotient's `G_a×1` and `0×1` pull back to legitimate case-A/B outputs with `ρ = r' < r`.
2. **Operators.** `applyDer c t0 t` and the `applyW` family `(e₀, (0,c_m))` span the same operator
   algebra, since the derivations commute.
3. **Apply `zero_estimate_stepwise`** with `D_i = ⌊𝒟_i⌋`, `θ_j = e^{ℓ_j}` and `Σ_m = {0..Sq m}`.
4. **Cases.** For `G' = G_a^ε × ker𝒵`: `ℓ = k−1` iff `B ∈ ℚ𝒵` (then `B^⊥ ⊇ 𝒵^⊥`), and otherwise
   `ℓ = k`.
   * `ℓ = k` is excluded by (E1); with a collision, by (E0).
   * `G_a × 1` is excluded by (E3), and `0 × 1` by (E2).
   * **Collisions** happen only for `ρ = 1`, since `ℓ` is ℚ-independent. If `B ∈ ℚχ`, then
     integral `B = mχ` gives `|sχ(ℓ)| ≤ S|Λ'| < π`, so there is no collision.
5. **Primitive basis.** `prim_basis_from_minors`, with the maximising `J`.

**`group_reduction`: signature unchanged.** It consumes `PolyOut` and `h10`, as dispatched.
* **Data:** `𝒟 = calD`, `𝒮 = calS`, `𝒯 = calT`, **`Sq/Tq = halfSplit`** (`x/2` for step 0, `x/(2r)`
  for later steps), `a = σ`, `ℓ = lamP`, `c_m = derVec b k L (ι m)`.
* **Integral `B`:** clear the denominators of the rational `B` with `b = ∑B_iL_i`. The denominator
  divides a minor of `L`, which is `≤ r!∏(2^v dσ_j)`. `log` of that is `≪ 9·2^r SD`, so (10) still
  gives `hΛ`.
* **Conditions:** `split_conditions`.
* **(30):** `rank_drop_numerics` plus `κ(ρ) = (64nd)^{r−ρ}κ(r)`.

**Recomputed margins** (natural log, `h = 1`, `σ_j ≥ 1/d`; script in the session scratchpad,
`mult/recheck.py`):
* (E1) ≥ 4.8, tightest at `m = 0`, `e = e₀`, `r = 2`, `d = 1`; ≥ 7.7 for large `r`;
* (E0) ≥ 6.5;
* (E2) ≥ 44;
* (E3) ≥ 86;
* (30) case A ≥ 85 and case B ≥ 42.

All margins grow with `r` and `d`, and the checks are `D`-homogeneous and `h`-monotone.

---

## 4. Recheck of the BW §21 finding, and interface impact

**Independent recheck.** I read BW p. 59–60 again and recomputed from `Defs.lean`.
* BW take `𝒮_i = 𝒮/(r+1)` and `𝒯_i = [𝒯/(r+1)]` for all `i`.
* (5) at `m = 0`, `m₀ = 1` reads `𝒮₀(𝒯₀+1) ≥ 𝒟₀ = h(D₀+1)`. Here `𝒮𝒯 = 2ξ·16rdh·11.75rD` and
  `D₀ = ⌊rD/(2log 2rd)⌋`.
* So the ratio is `752ξ·d·r·log(2rd)/(r+1)²`. It drops below 1 at **`r = 7198` (d = 1)**,
  `16707` (d = 2) and `109807` (d = 10). The script's E1 margin changes sign between r = 7197 and
  7199.
* BW only justify `𝒮_m(𝒯_m+1) ≥ 𝒟₀/r`, which covers `m ≥ 1` but not `m = 0`, `m₀ = 1`.
* **Confirmed.**

**Correction to my scoping note.** I had called this condition "necessary". What is necessary is
only `(𝒮+1)(𝒯+1) > 𝒟₀`, which the ratio `752ξ·r·d·log 2rd` satisfies easily. The split-specific
condition is what the estimate's *proof* needs, because its first step sees only `(𝒮₀, 𝒯₀)`. So:
* BW's Proposition cannot be invoked for `r ≥ 7198`;
* BW's final Theorem is not refuted;
* the half split repairs the gap.

`bw/MULTIPLICITY_SCOPING.md` is amended accordingly.

**Which dispatched statements encode the equal split?** None.
* `PolyOut` (Defs) fixes only `𝒮 = 2ξ^{-rI}S`, `𝒯 = ξ^{rI+1}T` and the degree bounds.
* `analytic_core` and `bw_independent` consume or produce `PolyOut` and `BH` only.
* The split lived only in the (undispatched) `group_reduction` doc comment, which is rewritten
  here.

**Interface changes to dispatched nodes: none.**
* `group_reduction` keeps its signature; `analytic_core`, `bw_independent` and `PolyOut` are
  untouched.
* What is new:
  * the definitions file `DefsMult.lean`;
  * the changed `multiplicity_prop` statement (not previously dispatched);
  * `group_reduction`'s proof imports `minkowski_basis` indirectly, through
    `prim_basis_from_minors`.
-/

namespace Work.BW

/-- Block A1. Associated primes of `R/I` for a multihomogeneous ideal `I` of the coordinate
ring of `(P¹)^{N+1}` are multihomogeneous (grade by `Lex (Fin (N+1) →₀ ℕ)` to reuse the
linearly ordered graded-ideal API). -/
theorem multiHom_assPrime {N : ℕ} (I : Ideal (MR N)) (hI : MultiHom N I) (p : Ideal (MR N))
    (hp : p ∈ associatedPrimes (MR N) (MR N ⧸ I)) : MultiHom N p := by
  -- `I` is stable under every torus scaling
  have hσI : ∀ (lam : Fin (N + 1) → ℂ) (r : MR N), r ∈ I → scaleEnd N lam r ∈ I := by
    intro lam r hr
    rw [scaleEnd_components_formula]
    exact Submodule.sum_mem _ fun d _ => by
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ (hI r hr d)
  -- so `p` is fixed by every torus scaling
  have hmap := map_scaleEnd_eq_self I hσI p hp
  have hpprime : p.IsPrime := (AssociatedPrimes.mem_iff.mp hp).isPrime
  intro f hf d
  exact components_mem_of_scale_inv p hpprime
    (fun lam r hr => by
      have h := Ideal.mem_map_of_mem (scaleEnd N (fun i => (lam i : ℂ))) hr
      rwa [hmap lam] at h)
    hf d

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayPoly_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial over `ℚ` is determined by its values on all sufficiently large natural
numbers: if `q₁` and `q₂` agree at `t` for all large `t`, then `q₁ = q₂`. -/
lemma IsRayPoly.unique {N : ℕ} {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)} {q₁ q₂ : Polynomial ℚ}
    (h₁ : IsRayPoly N D I q₁) (h₂ : IsRayPoly N D I q₂) : q₁ = q₂ := by
  rw [IsRayPoly] at h₁ h₂
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.mp h₁
  obtain ⟨a₂, ha₂⟩ := Filter.eventually_atTop.mp h₂
  -- `q₁ - q₂` has infinitely many roots, namely `↑(n + max a₁ a₂)` for `n : ℕ`.
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f := fun n : ℕ => ((n + max a₁ a₂ : ℕ) : ℚ)) ?_)
  · rintro x ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have h1 : ((rayHilb N D I (n + max a₁ a₂) : ℕ) : ℚ) = q₁.eval ((n + max a₁ a₂ : ℕ) : ℚ) :=
      ha₁ _ (by omega)
    have h2 : ((rayHilb N D I (n + max a₁ a₂) : ℕ) : ℚ) = q₂.eval ((n + max a₁ a₂ : ℕ) : ℚ) :=
      ha₂ _ (by omega)
    rw [← h1, h2]
  · intro n₁ n₂ h
    exact Nat.add_right_cancel (Nat.cast_injective h)

/-- The ray Hilbert polynomial is unique: if a polynomial `q` agrees with `t ↦ dim (R/I)_{tD}`
for all large `t`, then `q = rayPoly N D I`. (A nonzero polynomial over `ℚ` has finitely many
roots and `t ↦ (t : ℚ)` is injective on `ℕ`.) -/
theorem rayPoly_eq {N : ℕ} {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)} {q : Polynomial ℚ}
    (h : IsRayPoly N D I q) : rayPoly N D I = q := by
  unfold rayPoly
  rw [dif_pos (show ∃ q, IsRayPoly N D I q from ⟨q, h⟩)]
  exact IsRayPoly.unique (Classical.choose_spec _) h

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_finite -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The multihomogeneous piece `homPiece N d ⊆ MvPolynomial (Fin (N+1) × Fin 2) ℂ` consisting of the
polynomials all of whose monomials have multidegree `d` is finite-dimensional over `ℂ`: by
`MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported` it is the span of the monomials
`monomial m 1` with `Finsupp.weight (mdeg N) m = d`, and the set of such `m` is finite because
`Finsupp.weight (mdeg N) m = d` forces `m v ≤ d v.1` for every `v`. This fact is needed to apply
the `finrank` lemmas (`Submodule.finrank_quotient_add_finrank`,
`Submodule.finrank_sup_add_finrank_inf_eq`) to the quotients that define `rayHilb`. -/
theorem rayHilb_finite (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    Module.Finite ℂ ↥(homPiece N d) := by
  rw [Module.Finite.iff_fg]
  refine Submodule.FG.of_le
    (MvPolynomial.homogeneousSubmodule_fg (Fin (N + 1) × Fin 2) ℂ (∑ i, d i)) ?_
  intro p hp
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous]
  intro a ha
  -- For `a` an exponent vector appearing in `p`, `Finsupp.weight (mdeg N) a = d`; we show that the
  -- total degree of `a` is `∑ i, d i`.
  have hkey : (Finsupp.degree a : ℕ) = ∑ i, Finsupp.weight (mdeg N) a i := by
    have h : (Finsupp.degree (Finsupp.weight (mdeg N) a) : ℕ) = ∑ v, a v := by
      rw [Finsupp.weight_eq_sum, map_sum]
      simp [mdeg, Finsupp.degree_single]
    rw [Finsupp.degree_eq_sum (f := a),
      (Finsupp.degree_eq_sum (f := Finsupp.weight (mdeg N) a)).symm, h]
  have hwa : Finsupp.weight (mdeg N) a = d := hp ha
  have h1 : Finsupp.weight (1 : Fin (N + 1) × Fin 2 → ℕ) a = Finsupp.degree a := by
    simp only [Finsupp.weight, Finsupp.degree_eq_weight_one]; rfl
  rw [h1, hkey, hwa]

end Work.BW

end

/- SOURCE: Submission.Work.RB.Defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Multigraded Hilbert function: definitions

Setting: `R = MvPolynomial σ ℂ` graded by `ℕ^n = (Fin n →₀ ℕ)` via a weight function
`w : σ → Fin n →₀ ℕ` (each variable gets a weight).  `homPiece w d` is the span of the
monomials of weighted degree `d`, and `hilb w I d` is `dim_ℂ (R/I)_d` for a `w`-homogeneous
ideal `I`.  `IsEventuallyPoly` is the "eventually equal to a polynomial" predicate on the
monoid `Fin n →₀ ℕ`.
-/

namespace Work.RB

open MvPolynomial

noncomputable section

variable {n : ℕ} {σ : Type*} [Fintype σ]

/-- The `d`-th multigraded piece of `R = MvPolynomial σ ℂ`. -/
def homPiece (w : σ → Fin n →₀ ℕ) (d : Fin n →₀ ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ w d

@[simp] theorem mem_homPiece (w : σ → Fin n →₀ ℕ) (d : Fin n →₀ ℕ)
    (p : MvPolynomial σ ℂ) :
    p ∈ homPiece w d ↔ p.IsWeightedHomogeneous w d := Iff.rfl

/-- The Hilbert function of `R/I` at multidegree `d`. -/
def hilb (w : σ → Fin n →₀ ℕ) (I : Ideal (MvPolynomial σ ℂ)) (d : Fin n →₀ ℕ) : ℕ :=
  Module.finrank ℂ (homPiece w d ⧸
    Submodule.comap (homPiece w d).subtype (I.restrictScalars ℂ))

/-- `I` is a `w`-homogeneous (multigraded) ideal. -/
def IsWHomog (w : σ → Fin n →₀ ℕ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ p ∈ I, ∀ d, MvPolynomial.weightedHomogeneousComponent w d p ∈ I

/-- `f` agrees with a polynomial on all `d` with all coordinates large enough. -/
def IsEventuallyPoly (f : (Fin n →₀ ℕ) → ℚ) : Prop :=
  ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ),
    ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) → f d = P.eval (fun i => (d i : ℚ))

end

end Work.RB

end

/- SOURCE: Submission.Work.RB.faulhaber -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Partial sums of polynomials over `ℚ`

For every polynomial `Q` over `ℚ`, the partial sums `t ↦ ∑_{s < t} Q(s)` are again given by a
polynomial in `t` (Faulhaber's formula, obtained here from Mathlib's Bernoulli polynomials).
-/

namespace Work.RB

open Polynomial

/-- Faulhaber's formula: `t ↦ ∑_{s < t} s ^ e` is a polynomial in `t`. -/
theorem exists_sum_pow_poly (e : ℕ) :
    ∃ F : Polynomial ℚ, ∀ t : ℕ, F.eval (t : ℚ) = ∑ s ∈ Finset.range t, (s : ℚ) ^ e := by
  refine ⟨(Polynomial.bernoulli (e+1) - Polynomial.C ((Polynomial.bernoulli (e+1)).eval 0)) *
      Polynomial.C (((e+1 : ℕ) : ℚ)⁻¹), ?_⟩
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C]
  have h := bernoulli_succ_eval t e
  rw [show _root_.bernoulli e.succ = (Polynomial.bernoulli (e+1)).eval 0 from
      (Polynomial.bernoulli_eval_zero (e+1)).symm] at h
  rw [h]
  rw [show (((e:ℚ)) + 1) = ((e+1 : ℕ) : ℚ) by push_cast; ring]
  have hne : (((e+1 : ℕ)) : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Partial sums of a polynomial over `ℚ` are again polynomial. -/
theorem exists_partial_sum_poly (Q : Polynomial ℚ) :
    ∃ R : Polynomial ℚ, ∀ t : ℕ, R.eval (t : ℚ) = ∑ s ∈ Finset.range t, Q.eval (s : ℚ) := by
  classical
  choose F hF using exists_sum_pow_poly
  refine ⟨Q.sum (fun e c => Polynomial.C c * F e), ?_⟩
  intro t
  rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have step : ∀ e ∈ Q.support, Q.coeff e * (F e).eval (t:ℚ) =
      ∑ s ∈ Finset.range t, Q.coeff e * (s:ℚ)^e := by
    intro e _; rw [hF e t, Finset.mul_sum]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- Shifted partial sums: for `t ≥ M`, `∑_{M ≤ s < t} Q(s)` is polynomial in `t`. -/
theorem exists_partial_sum_poly_shift (Q : Polynomial ℚ) (M : ℕ) :
    ∃ R : Polynomial ℚ, ∀ t : ℕ, M ≤ t →
      R.eval (t : ℚ) = ∑ k ∈ Finset.range (t - M), Q.eval ((M + k : ℕ) : ℚ) := by
  obtain ⟨R0, hR0⟩ := exists_partial_sum_poly Q
  refine ⟨R0 - Polynomial.C (R0.eval (M:ℚ)), ?_⟩
  intro t ht
  rw [Polynomial.eval_sub, Polynomial.eval_C, hR0 t, hR0 M]
  have hsplit : ∑ s ∈ Finset.range t, Q.eval (s:ℚ) =
      (∑ s ∈ Finset.range M, Q.eval (s:ℚ)) +
        ∑ k ∈ Finset.range (t-M), Q.eval ((M+k : ℕ):ℚ) := by
    rw [← Finset.sum_range_add_sum_Ico (fun s => Q.eval (s:ℚ)) ht]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
  rw [hsplit]
  ring

end Work.RB

end

/- SOURCE: Submission.Work.RB.sumPoly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Partial sums of multivariable polynomials along a coordinate

For `Q : MvPolynomial (Fin (n+1)) ℚ` and `M : ℕ` we produce a polynomial `R` such that for every
`d : Fin (n+1) →₀ ℕ` with `M ≤ d 0`,

`R(d) = ∑_{k < d 0 - M} Q(M + k, d 1, …, d n)`.

The construction is the standard one: view `Q` as a polynomial in `X 0` with coefficients in
`ℚ[X 1, …, X n]` (via `MvPolynomial.finSuccEquiv`), replace each power `X ^ e` by the Faulhaber
polynomial for `∑_{k < t - M} (M + k) ^ e` (`Work.RB.exists_partial_sum_poly_shift`), and map back.
-/

namespace Work.RB

open MvPolynomial

/-- Evaluation of an `MvPolynomial` in `Fin (n+1)` variables factors through `finSuccEquiv`:
the `0`-th coordinate becomes the polynomial variable and the remaining coordinates evaluate the
coefficients. -/
theorem eval_finSuccEquiv {n : ℕ} (f : MvPolynomial (Fin (n+1)) ℚ) (x : Fin (n+1) → ℚ) :
    f.eval x = Polynomial.eval₂ (MvPolynomial.eval (fun j : Fin n => x j.succ)) (x 0)
      (MvPolynomial.finSuccEquiv ℚ n f) := by
  let ee : Fin (n+1) ≃ Option (Fin n) := _root_.finSuccEquiv n
  let g : Option (Fin n) → ℚ := fun o => Option.elim o (x 0) (fun j => x j.succ)
  have hg : g ∘ ee = x := by
    funext i
    exact Fin.cases (by simp [g, ee, _root_.finSuccEquiv_zero])
      (fun j => by simp [g, ee, _root_.finSuccEquiv_succ]) i
  have h1 : (MvPolynomial.eval g) (MvPolynomial.rename ee f) = f.eval x := by
    rw [MvPolynomial.eval_rename, hg]
  rw [← h1, MvPolynomial.optionEquivLeft_elim_eval, Polynomial.eval_map]
  congr 1

/-- Same evaluation identity, specialised to a point whose `0`-th coordinate is `a`. -/
theorem eval_at_update_zero {n : ℕ} (Q : MvPolynomial (Fin (n+1)) ℚ) (x : Fin (n+1) → ℚ)
    (a : ℚ) :
    Q.eval (Function.update x 0 a) =
      Polynomial.eval₂ (MvPolynomial.eval (fun j : Fin n => x j.succ)) a
        (MvPolynomial.finSuccEquiv ℚ n Q) := by
  rw [eval_finSuccEquiv]
  have h1 : (fun j : Fin n => Function.update x 0 a j.succ) = (fun j : Fin n => x j.succ) := by
    funext j; exact Function.update_of_ne (Fin.succ_ne_zero j) a x
  have h2 : Function.update x 0 a 0 = a := Function.update_self 0 a x
  rw [h1, h2]

/-- The Faulhaber polynomial for the shifted partial sums `∑_{k < t - M} (M + k) ^ e`. -/
noncomputable def shiftSumPoly (M e : ℕ) : Polynomial ℚ :=
  (exists_partial_sum_poly_shift (Polynomial.X ^ e) M).choose

theorem shiftSumPoly_spec (M e : ℕ) (t : ℕ) (ht : M ≤ t) :
    (shiftSumPoly M e).eval (t : ℚ) = ∑ k ∈ Finset.range (t - M), ((M + k : ℕ) : ℚ) ^ e := by
  have h := (exists_partial_sum_poly_shift (Polynomial.X ^ e) M).choose_spec t ht
  simpa [shiftSumPoly, Polynomial.eval_pow] using h

theorem eval₂_map_algebraMap_rat {B : Type*} [CommSemiring B] [Algebra ℚ B]
    (f : B →+* ℚ) (hf : f.comp (algebraMap ℚ B) = RingHom.id ℚ) (x : ℚ) (p : Polynomial ℚ) :
    Polynomial.eval₂ f x (p.map (algebraMap ℚ B)) = p.eval x := by
  rw [Polynomial.eval₂_map, hf, Polynomial.eval₂_id]

/-- The assembled polynomial in the `finSuccEquiv` picture: `X ^ e` is replaced by
`shiftSumPoly M e`. -/
noncomputable def mkSumPoly {B : Type*} [CommSemiring B] [Algebra ℚ B] (M : ℕ)
    (q : Polynomial B) : Polynomial B :=
  ∑ e ∈ q.support, Polynomial.C (q.coeff e) * (shiftSumPoly M e).map (algebraMap ℚ B)

theorem eval₂_mkSumPoly {B : Type*} [CommSemiring B] [Algebra ℚ B]
    (f : B →+* ℚ) (hf : f.comp (algebraMap ℚ B) = RingHom.id ℚ) (x : ℚ) (M : ℕ)
    (q : Polynomial B) :
    Polynomial.eval₂ f x (mkSumPoly M q) =
      ∑ e ∈ q.support, f (q.coeff e) * (shiftSumPoly M e).eval x := by
  rw [mkSumPoly, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, eval₂_map_algebraMap_rat f hf]

theorem sumPoly {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℚ) (M : ℕ) :
    ∃ R : MvPolynomial (Fin (n + 1)) ℚ, ∀ d : Fin (n + 1) →₀ ℕ, M ≤ d 0 →
      R.eval (fun i => (d i : ℚ)) =
        ∑ k ∈ Finset.range (d 0 - M),
          Q.eval (Function.update (fun i => (d i : ℚ)) 0 ((M + k : ℕ) : ℚ)) := by
  classical
  refine ⟨(MvPolynomial.finSuccEquiv ℚ n).symm
      (mkSumPoly M ((MvPolynomial.finSuccEquiv ℚ n) Q)), ?_⟩
  intro d hd
  set x : Fin (n + 1) → ℚ := fun i => (d i : ℚ) with hx
  have hx0 : x 0 = ((d 0 : ℕ) : ℚ) := by rw [hx]
  have hf : (MvPolynomial.eval (fun j : Fin n => x j.succ)).comp
      (algebraMap ℚ (MvPolynomial (Fin n) ℚ)) = RingHom.id ℚ := by
    ext c; simp
  rw [eval_finSuccEquiv, AlgEquiv.apply_symm_apply,
    eval₂_mkSumPoly (f := MvPolynomial.eval (fun j : Fin n => x j.succ)) (hf := hf)]
  have hL : ∑ e ∈ ((MvPolynomial.finSuccEquiv ℚ n) Q).support,
        (MvPolynomial.eval (fun j : Fin n => x j.succ)) (((MvPolynomial.finSuccEquiv ℚ n) Q).coeff e) *
          (shiftSumPoly M e).eval (x 0)
      = ∑ e ∈ ((MvPolynomial.finSuccEquiv ℚ n) Q).support,
        (MvPolynomial.eval (fun j : Fin n => x j.succ)) (((MvPolynomial.finSuccEquiv ℚ n) Q).coeff e) *
          ∑ k ∈ Finset.range (d 0 - M), ((M + k : ℕ) : ℚ) ^ e := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [hx0, shiftSumPoly_spec M e (d 0) hd]
  have hR : (∑ k ∈ Finset.range (d 0 - M), Q.eval (Function.update x 0 ((M + k : ℕ) : ℚ)))
      = ∑ e ∈ ((MvPolynomial.finSuccEquiv ℚ n) Q).support,
        (MvPolynomial.eval (fun j : Fin n => x j.succ)) (((MvPolynomial.finSuccEquiv ℚ n) Q).coeff e) *
          ∑ k ∈ Finset.range (d 0 - M), ((M + k : ℕ) : ℚ) ^ e := by
    have step : ∀ k, Q.eval (Function.update x 0 ((M + k : ℕ) : ℚ)) =
        ∑ e ∈ ((MvPolynomial.finSuccEquiv ℚ n) Q).support,
          (MvPolynomial.eval (fun j : Fin n => x j.succ)) (((MvPolynomial.finSuccEquiv ℚ n) Q).coeff e) *
            (((M + k : ℕ)) : ℚ) ^ e := by
      intro k
      rw [eval_at_update_zero, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [Finset.sum_congr rfl (fun k hk => step k), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [← Finset.mul_sum]
  rw [hL, hR]

end Work.RB

end

/- SOURCE: Submission.Work.RB.telescope_coord0 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

theorem telescope_coord0 {n : ℕ} (f : (Fin (n + 1) →₀ ℕ) → ℚ)
    (Q : MvPolynomial (Fin (n + 1)) ℚ) (M : ℕ)
    (h : ∀ x : Fin (n + 1) →₀ ℕ, (∀ j, M ≤ x j) →
      f (x + Finsupp.single 0 1) - f x = Q.eval (fun j => (x j : ℚ)))
    (d : Fin (n + 1) →₀ ℕ) (hd : ∀ j, M ≤ d j) :
    f d - f (d - Finsupp.single 0 (d 0) + Finsupp.single 0 M) =
      ∑ k ∈ Finset.range (d 0 - M),
        Q.eval (Function.update (fun j => (d j : ℚ)) 0 ((M + k : ℕ) : ℚ)) := by
  have hd0 : M ≤ d 0 := hd 0
  -- The intermediate points of the telescoping path along coordinate `0`:
  -- `x k` agrees with `d` off coordinate `0`, and has coordinate `0` equal to `M + k`.
  let e : Fin (n + 1) →₀ ℕ := d - Finsupp.single 0 (d 0)
  let x : ℕ → Fin (n + 1) →₀ ℕ := fun k => e + Finsupp.single 0 (M + k)
  have hx0 : ∀ k, x k 0 = M + k := by
    intro k
    simp only [x, e]
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
    simp
  have hxj : ∀ k (j : Fin (n+1)), j ≠ 0 → x k j = d j := by
    intro k j hj
    simp only [x, e]
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj]
    simp
  have hxmem : ∀ k j, M ≤ x k j := by
    intro k j
    by_cases hj : j = 0
    · subst hj; rw [hx0 k]; exact Nat.le_add_right M k
    · rw [hxj k j hj]; exact hd j
  have hstep : ∀ k, x k + Finsupp.single 0 1 = x (k+1) := by
    intro k
    ext j
    rw [Finsupp.add_apply]
    by_cases hj : j = 0
    · subst hj
      rw [hx0 k, hx0 (k+1), Finsupp.single_eq_same]
      omega
    · rw [hxj k j hj, hxj (k+1) j hj, Finsupp.single_eq_of_ne hj]
      simp
  have hxd : x (d 0 - M) = d := by
    ext j
    by_cases hj : j = 0
    · subst hj
      rw [hx0 (d 0 - M)]
      omega
    · rw [hxj _ j hj]
  have hx0' : x 0 = d - Finsupp.single 0 (d 0) + Finsupp.single 0 M := by
    simp only [x, e, Nat.add_zero]
  have hQ : ∀ k, Q.eval (fun j => (x k j : ℚ)) =
      Q.eval (Function.update (fun j => (d j : ℚ)) 0 ((M + k : ℕ) : ℚ)) := by
    intro k
    have hfun : (fun j => (x k j : ℚ)) = Function.update (fun j => (d j : ℚ)) 0 ((M + k : ℕ) : ℚ) := by
      funext j
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self, hx0 k]
      · rw [Function.update_of_ne hj, hxj k j hj]
    rw [hfun]
  have htel := Finset.sum_range_sub (fun k => f (x k)) (d 0 - M)
  have h1 : f d - f (d - Finsupp.single 0 (d 0) + Finsupp.single 0 M) = f d - f (x 0) := by
    rw [hx0']
  have h2 : f (x (d 0 - M)) - f (x 0) = f d - f (x 0) := by
    rw [hxd]
  calc f d - f (d - Finsupp.single 0 (d 0) + Finsupp.single 0 M)
      = f d - f (x 0) := h1
    _ = f (x (d 0 - M)) - f (x 0) := h2.symm
    _ = ∑ k ∈ Finset.range (d 0 - M), (f (x (k+1)) - f (x k)) := htel.symm
    _ = ∑ k ∈ Finset.range (d 0 - M),
          Q.eval (Function.update (fun j => (d j : ℚ)) 0 ((M + k : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [← hstep k, h (x k) (hxmem k), hQ k]

end Work.RB

end

/- SOURCE: Submission.Work.RB.eventuallyPoly_of_diffs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `IsEventuallyPoly` from polynomial first differences

If every first difference `d ↦ f (d + eᵢ) - f (d)` of `f : (Fin n →₀ ℕ) → ℚ` agrees with a
polynomial on the region `{d | ∀ j, M ≤ d j}` (uniformly in `i`), then `f` itself agrees with a
polynomial on a region of that form.

The proof is by strong induction on `n`.  At the inductive step the base point is taken to be
`Finsupp.cons M d'` (coordinate `0` set to `M`).  The auxiliary function
`hfun d' := f (Finsupp.cons M d')` on `ℕ^{n}` has polynomial first differences, so it is
eventually polynomial by the induction hypothesis.  For the remaining variation in coordinate
`0`, the sum of the `0`-th differences is packaged as a polynomial by `Work.RB.sumPoly`, and
`Work.RB.telescope_coord0` identifies that sum with `f d - f (Finsupp.cons M (tail d))`.
-/

namespace Work.RB

open MvPolynomial

noncomputable section

/-! ## Elementary substitution lemmas -/

/-- Composing `eval₂Hom C g` with `eval x` is evaluating after evaluating the `g i` at `x`. -/
private lemma bwLocal573_eval_eval₂Hom_C {σ τ : Type*} (g : σ → MvPolynomial τ ℚ) (x : τ → ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.eval₂Hom MvPolynomial.C g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
  rw [show MvPolynomial.eval x = MvPolynomial.eval₂Hom (RingHom.id ℚ) x from rfl]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  rw [show (MvPolynomial.eval₂Hom (RingHom.id ℚ) x).comp MvPolynomial.C = RingHom.id ℚ by
    ext r; simp]
  rfl

/-- Prepending to a `Finsupp` along coordinate `0` commutes with the unit step in coordinate
`i`. -/
private lemma bwLocal573_cons_add_single {m : ℕ} (M : ℕ) (d : Fin m →₀ ℕ) (i : Fin m) :
    Finsupp.cons M (d + Finsupp.single i 1) =
      Finsupp.cons M d + Finsupp.single i.succ 1 := by
  ext j
  cases j using Fin.cases with
  | zero => simp [Finsupp.add_apply]
  | succ k => simp [Finsupp.add_apply, Finsupp.single_apply]

/-- Prepending `M` to the tail of `d` is `d` with coordinate `0` overwritten by `M`. -/
private lemma bwLocal573_cons_tail_eq {m : ℕ} (M : ℕ) (d : Fin (m + 1) →₀ ℕ) :
    Finsupp.cons M (Finsupp.tail d) =
      d - Finsupp.single 0 (d 0) + Finsupp.single 0 M := by
  ext j
  cases j using Fin.cases with
  | zero => simp [Finsupp.add_apply]
  | succ k => simp [Finsupp.add_apply, Finsupp.tail_apply]

/-- Substitution putting the constant `M` in the variable `0` and shifting the rest. -/
private def bwLocal573_psi {m : ℕ} (M : ℕ) : Fin (m + 1) → MvPolynomial (Fin m) ℚ :=
  fun k => Fin.cases (MvPolynomial.C (M : ℚ)) (fun j => MvPolynomial.X j) k

/-- If all the first differences `d ↦ f(d + eᵢ) - f(d)` of a function `f : ℕⁿ → ℚ` agree with a
polynomial on the region where all coordinates are `≥ M` (uniformly in `i`), then `f` itself
agrees with a polynomial on a region of that form. -/
theorem eventuallyPoly_of_diffs {n : ℕ} {f : (Fin n →₀ ℕ) → ℚ}
    (h : ∃ M : ℕ, ∀ i : Fin n, ∃ Q : MvPolynomial (Fin n) ℚ,
      ∀ d : Fin n →₀ ℕ, (∀ j, M ≤ d j) →
        f (d + Finsupp.single i 1) - f d = Q.eval (fun j => (d j : ℚ))) :
    IsEventuallyPoly f := by
  suffices H : ∀ n : ℕ, ∀ f : (Fin n →₀ ℕ) → ℚ,
      (∃ M : ℕ, ∀ i : Fin n, ∃ Q : MvPolynomial (Fin n) ℚ,
        ∀ d : Fin n →₀ ℕ, (∀ j, M ≤ d j) →
          f (d + Finsupp.single i 1) - f d = Q.eval (fun j => (d j : ℚ))) →
      IsEventuallyPoly f from H n f h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f h
    rcases n with _ | m
    · -- no variables: `Fin 0 →₀ ℕ` is a single point
      refine ⟨MvPolynomial.C (f 0), 0, ?_⟩
      intro d _
      have hd0 : d = 0 := by
        ext i
        exact Fin.elim0 i
      rw [hd0, MvPolynomial.eval_C]
    · -- inductive step
      obtain ⟨M, hQ⟩ := h
      choose QQ hQQ using hQ
      let hfun : (Fin m →₀ ℕ) → ℚ := fun d' => f (Finsupp.cons M d')
      have hdiff : ∃ M' : ℕ, ∀ i : Fin m, ∃ Q : MvPolynomial (Fin m) ℚ,
          ∀ d' : Fin m →₀ ℕ, (∀ j, M' ≤ d' j) →
            hfun (d' + Finsupp.single i 1) - hfun d' = Q.eval (fun j => (d' j : ℚ)) := by
        refine ⟨M, fun i => ⟨MvPolynomial.eval₂Hom MvPolynomial.C (bwLocal573_psi M) (QQ i.succ), ?_⟩⟩
        intro d' hd'
        have hge : ∀ j : Fin (m + 1), M ≤ Finsupp.cons M d' j := by
          intro j
          cases j using Fin.cases with
          | zero => simp
          | succ k => simpa using hd' k
        have hdiff' := hQQ i.succ (Finsupp.cons M d') hge
        have hQ'eval : (MvPolynomial.eval₂Hom MvPolynomial.C (bwLocal573_psi M) (QQ i.succ)).eval
              (fun j => (d' j : ℚ)) =
            (QQ i.succ).eval (fun k => (Finsupp.cons M d' k : ℚ)) := by
          rw [bwLocal573_eval_eval₂Hom_C]
          have hpsi : (fun k => MvPolynomial.eval (fun j => (d' j : ℚ)) (bwLocal573_psi M k)) =
              (fun k => (Finsupp.cons M d' k : ℚ)) := by
            funext k
            cases k using Fin.cases with
            | zero => simp [bwLocal573_psi, Finsupp.cons_zero]
            | succ j => simp [bwLocal573_psi, Finsupp.cons_succ]
          rw [hpsi]
        show f (Finsupp.cons M (d' + Finsupp.single i 1)) - f (Finsupp.cons M d') =
          (MvPolynomial.eval₂Hom MvPolynomial.C (bwLocal573_psi M) (QQ i.succ)).eval (fun j => (d' j : ℚ))
        rw [bwLocal573_cons_add_single M d' i, hdiff', ← hQ'eval]
      obtain ⟨Ph, Nh, hPh⟩ := ih m (Nat.lt_succ_self m) hfun hdiff
      obtain ⟨sumR, hsumR⟩ := sumPoly (QQ 0) M
      refine ⟨MvPolynomial.rename Fin.succ Ph + sumR, max Nh M, ?_⟩
      intro d hd
      have hdle : ∀ j : Fin (m + 1), M ≤ d j := fun j => le_trans (le_max_right _ _) (hd j)
      have hdtail : ∀ j : Fin m, Nh ≤ Finsupp.tail d j := by
        intro j
        rw [Finsupp.tail_apply]
        exact le_trans (le_max_left _ _) (hd j.succ)
      have key1 : (MvPolynomial.rename Fin.succ Ph).eval (fun i => (d i : ℚ)) =
          Ph.eval (fun j => (Finsupp.tail d j : ℚ)) := by
        rw [MvPolynomial.eval_rename]
        congr 1
      have key2 : hfun (Finsupp.tail d) = f (Finsupp.cons M (Finsupp.tail d)) := rfl
      have key3 : Ph.eval (fun j => (Finsupp.tail d j : ℚ)) = hfun (Finsupp.tail d) :=
        (hPh (Finsupp.tail d) hdtail).symm
      have key4 : sumR.eval (fun i => (d i : ℚ)) =
          f d - f (Finsupp.cons M (Finsupp.tail d)) := by
        rw [hsumR d (hdle 0)]
        rw [bwLocal573_cons_tail_eq M d]
        exact (telescope_coord0 f (QQ 0) M (hQQ 0) d hdle).symm
      simp only [map_add, key1, key2, key3, key4]
      ring

end

end Work.RB

end

/- SOURCE: Submission.Work.RB.finrank_quotient_eq_add_finrank_map -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

theorem finrank_quotient_eq_add_finrank_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {P Q : Submodule K V} (h : P ≤ Q) :
    Module.finrank K (V ⧸ P) =
      Module.finrank K (V ⧸ Q) + Module.finrank K (Submodule.map P.mkQ Q) := by
  -- Rank-nullity in the ambient space `V ⧸ P`, for the submodule `Q.map P.mkQ`,
  -- combined with the third isomorphism theorem `(V ⧸ P) ⧸ (Q.map P.mkQ) ≃ V ⧸ Q`.
  rw [← Submodule.finrank_quotient_add_finrank (Q.map P.mkQ),
    LinearEquiv.finrank_eq (Submodule.quotientQuotientEquivQuotient P Q h)]

end Work.RB

end

/- SOURCE: Submission.Work.BW.weightedHomogeneousComponent_mul_of_mem -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- If `P` is weighted homogeneous of weighted degree `D`, then the weighted homogeneous
component of `P * f` of weighted degree `m + D` is `P` times the weighted homogeneous
component of `f` of weighted degree `m`. -/
theorem weightedHomogeneousComponent_mul_of_mem {R : Type*} [CommSemiring R] {σ M : Type*}
    [AddCommMonoid M] [IsCancelAdd M] {w : σ → M} {D : M} {P : MvPolynomial σ R}
    (hP : P ∈ MvPolynomial.weightedHomogeneousSubmodule R w D) (f : MvPolynomial σ R) (m : M) :
    MvPolynomial.weightedHomogeneousComponent w (m + D) (P * f) =
      P * MvPolynomial.weightedHomogeneousComponent w m f := by
  classical
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hP
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    by_cases h : Finsupp.weight w d = m
    · -- `monomial d a` is homogeneous of degree `m`, so `P * monomial d a` has degree `D + m`.
      have hhom : IsWeightedHomogeneous w (P * monomial d a) (m + D) := by
        have := hP.mul (isWeightedHomogeneous_monomial w d a h)
        simpa [add_comm] using this
      rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same hhom,
        IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (isWeightedHomogeneous_monomial w d a h)]
    · -- Otherwise `monomial d a` has no component of degree `m`, and `P * monomial d a` has no
      -- component of degree `m + D` because `M` is cancellative.
      have hcomp : weightedHomogeneousComponent w m (monomial d a) = 0 :=
        IsWeightedHomogeneous.weightedHomogeneousComponent_ne (w := w) m
          (isWeightedHomogeneous_monomial w d a rfl) (Ne.symm h)
      have hhom : IsWeightedHomogeneous w (P * monomial d a) (D + Finsupp.weight w d) :=
        hP.mul (isWeightedHomogeneous_monomial w d a rfl)
      have hne : (m + D) ≠ (D + Finsupp.weight w d) := by
        rw [add_comm m D]
        intro heq
        exact h (add_left_cancel heq).symm
      rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne (w := w) (m + D) hhom hne,
        hcomp, mul_zero]
  | add p q ihp ihq =>
    -- Both sides are additive in `f`.
    rw [mul_add, map_add, map_add, mul_add, ihp, ihq]

end Work.BW

end

/- SOURCE: Submission.Work.RB.hilb_add_X -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The dimension identity `dim (R/I)_{d + w v} = dim (R/J)_{d + w v} + dim (R/I'')_d`

With `R = MvPolynomial σ ℂ` graded by a weight function `w : σ → ℕ^n`, `I` a `w`-homogeneous
ideal, `J = I + (X v)` and `I'' = (I : X v)`, the multiplication-by-`X v` map fits into the exact
sequence of graded `ℂ`-vector spaces
`(R/I)_d --X v--> (R/I)_{d + w v} → (R/J)_{d + w v} → 0`
whose kernel on `(R/I)_d` is `(I''/I)_d`.  Taking dimensions gives the stated identity.

The key point is that `X v` acts on graded pieces the way multiplication by a variable must: every
element of `(R/I)_{d + w v}` lying in `J/I` is the image of `X v` on `(R/I)_d` (this is
`exists_sub_mul_X_mem_of_mem`, a consequence of multiplicativity of weighted homogeneous
components).
-/

set_option linter.style.haveILetI false

namespace Work.RB

open MvPolynomial

noncomputable section

variable {n : ℕ} {σ : Type*} [Fintype σ]


/-- The `i`-th coordinate of the weighted degree of `D` is `∑ v, D v * (w v) i`. -/
lemma weight_apply_coord (w : σ → Fin n →₀ ℕ) (D : σ →₀ ℕ) (i : Fin n) :
    (Finsupp.weight w D) i = ∑ v, D v * (w v) i := by
  rw [Finsupp.weight_eq_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.smul_apply, smul_eq_mul]

/-- Summing the coordinates of the weighted degree `weight w D` gives the `ℕ`-weight of `D`
with respect to `v ↦ ∑ i, w v i`. -/
lemma weight_sum_coord (w : σ → Fin n →₀ ℕ) (D : σ →₀ ℕ) :
    Finsupp.weight (fun v => ∑ i, (w v) i) D = ∑ i, (Finsupp.weight w D) i := by
  have h1 : Finsupp.weight (fun v => ∑ i, (w v) i) D = ∑ v, ∑ i, D v * (w v) i := by
    rw [Finsupp.weight_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]
  have h2 : ∑ i, (Finsupp.weight w D) i = ∑ i, ∑ v, D v * (w v) i :=
    Finset.sum_congr rfl fun i _ => weight_apply_coord w D i
  rw [h1, h2, Finset.sum_comm]

/-- Every weighted homogeneous piece is finite dimensional over `ℂ` when no variable has
weight `0`. -/
theorem homPiece_moduleFinite_aux {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ)
    (hw : ∀ v : σ, w v ≠ 0) (d : Fin n →₀ ℕ) :
    Module.Finite ℂ ↥(homPiece w d) := by
  have hW0 : ∀ v, (∑ i, (w v) i) ≠ 0 := by
    intro v hv
    refine hw v (Finsupp.ext fun i => ?_)
    exact (Finset.sum_eq_zero_iff.mp hv) i (Finset.mem_univ i)
  have hfin : ({(D : σ →₀ ℕ) | Finsupp.weight w D = d}).Finite := by
    refine Set.Finite.subset (Finsupp.finite_of_nat_weight_eq (fun v => ∑ i, (w v) i) hW0
      (∑ i, d i)) ?_
    intro D hD
    simp only [Set.mem_ofPred_eq] at hD ⊢
    rw [weight_sum_coord w D, hD]
  rw [homPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    ← MvPolynomial.restrictSupport]
  haveI := hfin.to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ _)

/-- Multiplication by the variable `X v`, as a `ℂ`-linear map from the `d`-th multigraded piece
to the `(d + w v)`-th multigraded piece. -/
def mulXv (w : σ → Fin n →₀ ℕ) (v : σ) (d : Fin n →₀ ℕ) :
    homPiece w d →ₗ[ℂ] homPiece w (d + w v) :=
  LinearMap.codRestrict (homPiece w (d + w v))
    ((LinearMap.mulLeft ℂ (MvPolynomial.X v : MvPolynomial σ ℂ)).comp (homPiece w d).subtype)
    (fun p => by
      have hP : MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.X v : MvPolynomial σ ℂ)
          (w v) := MvPolynomial.isWeightedHomogeneous_X ℂ w v
      have hp : MvPolynomial.IsWeightedHomogeneous w ((p : MvPolynomial σ ℂ)) d :=
        (mem_homPiece w d (p : MvPolynomial σ ℂ)).mp p.2
      exact (mem_homPiece w (d + w v) _).mpr (by simpa [add_comm] using hP.mul hp))

@[simp]
lemma mulXv_apply (w : σ → Fin n →₀ ℕ) (v : σ) (d : Fin n →₀ ℕ) (p : homPiece w d) :
    (mulXv w v d p : MvPolynomial σ ℂ) =
      (MvPolynomial.X v : MvPolynomial σ ℂ) * (p : MvPolynomial σ ℂ) :=
  rfl

/-- **Key step.**  If `y` lies in the `(d + w v)`-th graded piece and in `I + (X v)`, then `y` is
congruent modulo `I` to `X v * p` for some `p` in the `d`-th graded piece. -/
theorem exists_sub_mul_X_mem_of_mem (w : σ → Fin n →₀ ℕ) {v : σ}
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsWHomog w I) (d : Fin n →₀ ℕ)
    {y : MvPolynomial σ ℂ} (hyB : y ∈ homPiece w (d + w v))
    (hyJ : y ∈ I ⊔ Ideal.span {MvPolynomial.X v}) :
    ∃ p : MvPolynomial σ ℂ, p ∈ homPiece w d ∧ y - MvPolynomial.X v * p ∈ I := by
  obtain ⟨i, hi, x, hx, hix⟩ := Submodule.mem_sup.mp hyJ
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨MvPolynomial.weightedHomogeneousComponent w d r,
    MvPolynomial.weightedHomogeneousComponent_mem w r d, ?_⟩
  have hy : y = i + MvPolynomial.X v * r := hix.symm
  have hX : MvPolynomial.X v ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ w (w v) :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w (w v) _).mpr
      (MvPolynomial.isWeightedHomogeneous_X ℂ w v)
  have hcomp := Work.BW.weightedHomogeneousComponent_mul_of_mem (R := ℂ) hX r d
  have hπy : MvPolynomial.weightedHomogeneousComponent w (d + w v) y = y :=
    MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same
      ((mem_homPiece w (d + w v) y).mp hyB)
  have hy' : y = MvPolynomial.weightedHomogeneousComponent w (d + w v) i +
      MvPolynomial.X v * MvPolynomial.weightedHomogeneousComponent w d r := by
    rw [hπy.symm, hy, map_add, hcomp]
  have hsub : y - MvPolynomial.X v * MvPolynomial.weightedHomogeneousComponent w d r =
      MvPolynomial.weightedHomogeneousComponent w (d + w v) i := by
    rw [hy']; abel
  rw [hsub]
  exact hI i hi (d + w v)

theorem hilb_add_X {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ)
    (hw : ∀ v : σ, w v ≠ 0) {v : σ}
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsWHomog w I) (d : Fin n →₀ ℕ) :
    hilb w I (d + w v) =
      hilb w (I ⊔ Ideal.span {MvPolynomial.X v}) (d + w v) +
        hilb w (Submodule.colon (I : Submodule (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
          ({MvPolynomial.X v} : Set (MvPolynomial σ ℂ))) d := by
  have hfinB : Module.Finite ℂ ↥(homPiece w (d + w v)) :=
    homPiece_moduleFinite_aux w hw (d + w v)
  simp only [hilb]
  set J : Ideal (MvPolynomial σ ℂ) := I ⊔ Ideal.span {MvPolynomial.X v} with hJ
  set P : Submodule ℂ ↥(homPiece w (d + w v)) :=
    Submodule.comap (homPiece w (d + w v)).subtype (I.restrictScalars ℂ) with hP
  set Q : Submodule ℂ ↥(homPiece w (d + w v)) :=
    Submodule.comap (homPiece w (d + w v)).subtype (J.restrictScalars ℂ) with hQ
  set I'' : Ideal (MvPolynomial σ ℂ) :=
    Submodule.colon (I : Submodule (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
      ({MvPolynomial.X v} : Set (MvPolynomial σ ℂ)) with hI''
  set P' : Submodule ℂ ↥(homPiece w d) :=
    Submodule.comap (homPiece w d).subtype (I''.restrictScalars ℂ) with hP'
  have hle : P ≤ Q := by
    intro x hx
    rw [hP, Submodule.mem_comap, Submodule.restrictScalars_mem] at hx
    rw [hQ, Submodule.mem_comap, Submodule.restrictScalars_mem, hJ]
    exact Submodule.mem_sup_left hx
  set ψ : ↥(homPiece w d) →ₗ[ℂ] (↥(homPiece w (d + w v)) ⧸ P) :=
    P.mkQ.comp (mulXv w v d) with hψ
  have hker : ψ.ker = P' := by
    rw [hψ, hP', hI'', hP]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul, mulXv_apply]
    constructor <;> intro h <;> rwa [mul_comm] at h
  have hrange : ψ.range = Submodule.map P.mkQ Q := by
    rw [hψ, LinearMap.range_comp]
    refine le_antisymm ?_ ?_
    · apply Submodule.map_mono
      intro z hz
      rw [LinearMap.mem_range] at hz
      obtain ⟨p, rfl⟩ := hz
      rw [hQ, hJ]
      simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
        mulXv_apply]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨p, rfl⟩)
    · intro z hz
      obtain ⟨y, hyQ, hyz⟩ := Submodule.mem_map.mp hz
      rw [← hyz]
      have hyJ : (y : MvPolynomial σ ℂ) ∈ I ⊔ Ideal.span {MvPolynomial.X v} := by
        rw [hQ, Submodule.mem_comap, Submodule.restrictScalars_mem, hJ] at hyQ
        exact hyQ
      obtain ⟨p, hpA, hpI⟩ := exists_sub_mul_X_mem_of_mem w hI d y.2 hyJ
      refine Submodule.mem_map.mpr ⟨mulXv w v d ⟨p, hpA⟩, ?_, ?_⟩
      · exact LinearMap.mem_range.mpr ⟨⟨p, hpA⟩, rfl⟩
      · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hP]
        simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.subtype_apply]
        have h' : (MvPolynomial.X v : MvPolynomial σ ℂ) * p - y ∈ I := by
          have := neg_mem hpI
          rwa [neg_sub] at this
        simpa using h'
  have key1 := finrank_quotient_eq_add_finrank_map (K := ℂ)
    (V := ↥(homPiece w (d + w v))) hle
  have key2 : Module.finrank ℂ (Submodule.map P.mkQ Q) =
      Module.finrank ℂ (↥(homPiece w d) ⧸ P') := by
    rw [← hrange, ← hker]
    exact (LinearEquiv.finrank_eq ψ.quotKerEquivRange).symm
  rw [key1, key2]

end

end Work.RB

end

/- SOURCE: Submission.Work.RB.weight_mapDomain -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The weight of a `mapDomain`ed finsupp

If `f : α → β` and `s : α →₀ ℕ`, then pushing `s` forward along `f` and taking the weight
with respect to `w : β → M` agrees with taking the weight of `s` with respect to the
pullback weight `w ∘ f`.  This is the formal statement that the monomial exponents of a
`rename`/substitution pull back weights exactly.
-/

namespace Work.RB

theorem weight_mapDomain {α β M : Type*} [AddCommMonoid M] (w : β → M) (f : α → β)
    (s : α →₀ ℕ) : Finsupp.weight w (s.mapDomain f) = Finsupp.weight (w ∘ f) s := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun b => by simp) (fun b m₁ m₂ => by simp [add_smul])

end Work.RB

end

/- SOURCE: Submission.Work.RB.isWeightedHomogeneous_rename -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

/-- The additive homomorphism `ℕ →+ M` sending `n` to `n • m`. -/
private def bwLocal578_smulNatHom {M : Type*} [AddCommMonoid M] (m : M) : ℕ →+ M where
  toFun n := n • m
  map_zero' := zero_smul ℕ m
  map_add' x y := add_nsmul m x y

/-- The weight of the pushforward of an exponent vector along a map is the weight of the
exponent vector with respect to the pulled-back weight function. -/
lemma bwDuplicate578_weight_mapDomain {σ τ M : Type*} [AddCommMonoid M]
    (w : τ → M) (f : σ → τ) (d : σ →₀ ℕ) :
    Finsupp.weight w (d.mapDomain f) = Finsupp.weight (w ∘ f) d := by
  have key := Finsupp.sum_mapDomain_index_addMonoidHom (f := f) (s := d)
    (fun b : τ => bwLocal578_smulNatHom (w b))
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact key

theorem isWeightedHomogeneous_rename {σ τ M R : Type*} [CommSemiring R] [AddCommMonoid M]
    (w : τ → M) (f : σ → τ) (hf : Function.Injective f) {d : M} {p : MvPolynomial σ R}
    (hp : p.IsWeightedHomogeneous (w ∘ f) d) :
    (p.rename f).IsWeightedHomogeneous w d := by
  intro e he
  obtain ⟨u, hu, hu'⟩ := MvPolynomial.coeff_rename_ne_zero f p e he
  rw [← hu, bwDuplicate578_weight_mapDomain w f u]
  exact hp hu'

end Work.RB

end

/- SOURCE: Submission.Work.RB.isWeightedHomogeneous_killCompl -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Weighted homogeneity is preserved by `MvPolynomial.killCompl`

If `f : σ → τ` is injective and `p : MvPolynomial τ R` is weighted homogeneous of degree `d`
with respect to a weight `w : τ → M`, then the polynomial `p.killCompl hf : MvPolynomial σ R`
(which only keeps the variables lying in the range of `f`, relabelled along `f`) is weighted
homogeneous of the same degree with respect to the pulled back weight `w ∘ f`.

The key point is the coefficient formula `coeff_killCompl`, together with the fact that
`Finsupp.weight (w ∘ f) s = Finsupp.weight w (s.mapDomain f)`, i.e. that the ambient weighted
degree is compatible with `Finsupp.mapDomain` for an injective `f`.
-/

namespace Work.RB

open MvPolynomial

/-- The weighted degree of a `Finsupp` commutes with `Finsupp.mapDomain` along an injective
map, after pulling the weights back. -/
private theorem bwLocal579_weight_comp_mapDomain {σ τ M : Type*} [AddCommMonoid M]
    (w : τ → M) (f : σ → τ) (s : σ →₀ ℕ) :
    Finsupp.weight (w ∘ f) s = Finsupp.weight w (Finsupp.mapDomain f s) := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (f := f) (h := fun b m => m • w b) (by intro b; simp)
      (by intro b m1 m2; simp [add_smul])]
  rfl

theorem isWeightedHomogeneous_killCompl {σ τ M R : Type*} [CommSemiring R] [AddCommMonoid M]
    (w : τ → M) {f : σ → τ} (hf : Function.Injective f) {d : M} {p : MvPolynomial τ R}
    (hp : p.IsWeightedHomogeneous w d) :
    (p.killCompl hf).IsWeightedHomogeneous (w ∘ f) d := by
  intro s hs
  rw [coeff_killCompl] at hs
  rw [bwLocal579_weight_comp_mapDomain w f s]
  exact hp hs

end Work.RB

end

/- SOURCE: Submission.Work.RB.rename_killCompl_sub_mem_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

/-- Auxiliary lemma: if an algebra endomorphism `ψ` of `MvPolynomial σ ℂ` fixes every variable
`X i` modulo an ideal `I`, then it fixes every polynomial modulo `I`. -/
lemma algHom_sub_mem_of_X_sub_mem {σ : Type*} (I : Ideal (MvPolynomial σ ℂ))
    (ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hX : ∀ i, ψ (MvPolynomial.X i) - MvPolynomial.X i ∈ I) :
    ∀ p, ψ p - p ∈ I := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      have h : ψ (p + q) - (p + q) = (ψ p - p) + (ψ q - q) := by simp; ring
      rw [h]
      exact I.add_mem hp hq
  | mul_X p n hp =>
      have h : ψ (p * MvPolynomial.X n) - p * MvPolynomial.X n =
          (ψ p - p) * ψ (MvPolynomial.X n) + p * (ψ (MvPolynomial.X n) - MvPolynomial.X n) := by
        simp; ring
      rw [h]
      exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hX n))

theorem rename_killCompl_sub_mem_span {σ : Type*} (v : σ) (a : MvPolynomial σ ℂ) :
    MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ)
      (MvPolynomial.killCompl (f := Subtype.val) (Subtype.val_injective (p := fun x => x ≠ v)) a) - a ∈
      Ideal.span {MvPolynomial.X v} := by
  have hX : ∀ i : σ, ((MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ)).comp
        (MvPolynomial.killCompl (f := Subtype.val) (Subtype.val_injective (p := fun x => x ≠ v))))
        (MvPolynomial.X i : MvPolynomial σ ℂ) - (MvPolynomial.X i : MvPolynomial σ ℂ) ∈
        Ideal.span {(MvPolynomial.X v : MvPolynomial σ ℂ)} := by
    intro i
    by_cases hi : i = v
    · subst i
      have hcomp : (MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ))
          (MvPolynomial.killCompl (f := Subtype.val)
            (Subtype.val_injective (p := fun x => x ≠ v))
            (MvPolynomial.X v : MvPolynomial σ ℂ)) = 0 := by
        rw [MvPolynomial.killCompl, MvPolynomial.aeval_X]
        rw [dif_neg]
        · simp
        · rintro ⟨x, hx⟩
          exact x.2 hx
      rw [AlgHom.comp_apply, hcomp]
      simp
    · have hcomp : (MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ))
          (MvPolynomial.killCompl (f := Subtype.val)
            (Subtype.val_injective (p := fun x => x ≠ v))
            (MvPolynomial.X i : MvPolynomial σ ℂ)) = MvPolynomial.X i := by
        rw [MvPolynomial.killCompl, MvPolynomial.aeval_X]
        rw [dif_pos ⟨⟨i, hi⟩, rfl⟩]
        rw [MvPolynomial.rename_X]
        congr 1
        exact congrArg Subtype.val (Equiv.ofInjective_symm_apply
          (Subtype.val_injective (p := fun x => x ≠ v)) ⟨i, hi⟩)
      rw [AlgHom.comp_apply, hcomp, sub_self]
      exact Ideal.zero_mem _
  have h := algHom_sub_mem_of_X_sub_mem
    (Ideal.span {(MvPolynomial.X v : MvPolynomial σ ℂ)}) _ hX a
  simpa [AlgHom.comp_apply] using h

end Work.RB

end

/- SOURCE: Submission.Work.RB.finrank_quot_eq_of_retract -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

theorem finrank_quot_eq_of_retract {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (ψ : N →ₗ[ℂ] M) (T : M →ₗ[ℂ] N)
    (A : Submodule ℂ M) (B : Submodule ℂ N) (J : Submodule ℂ M) (J' : Submodule ℂ N)
    (hψA : ∀ b ∈ B, ψ b ∈ A) (hTB : ∀ a ∈ A, T a ∈ B)
    (hψJ' : ∀ b, b ∈ J' → ψ b ∈ J) (hTJ : ∀ a, a ∈ J → T a ∈ J')
    (hTψ : ∀ b ∈ B, T (ψ b) = b)
    (hψT : ∀ a ∈ A, ψ (T a) - a ∈ J) :
    Module.finrank ℂ (↥A ⧸ Submodule.comap A.subtype J) =
      Module.finrank ℂ (↥B ⧸ Submodule.comap B.subtype J') := by
  -- The compatible restrictions of `ψ` and `T` to `B` resp. `A`.
  let f : ↥B →ₗ[ℂ] ↥A := LinearMap.codRestrict A (ψ.domRestrict B) (fun b => hψA b.1 b.2)
  let g : ↥A →ₗ[ℂ] ↥B := LinearMap.codRestrict B (T.domRestrict A) (fun a => hTB a.1 a.2)
  have hf_coe : ∀ b : ↥B, (f b : M) = ψ (b : N) := fun b => rfl
  have hg_coe : ∀ a : ↥A, (g a : N) = T (a : M) := fun a => rfl
  -- `g` maps `A ∩ J` into `B ∩ J'` ...
  have hle1 : Submodule.comap A.subtype J ≤ Submodule.comap g (Submodule.comap B.subtype J') := by
    intro a ha
    change (a : M) ∈ J at ha
    change (g a : N) ∈ J'
    rw [hg_coe]
    exact hTJ a.1 ha
  -- ... and conversely `g⁻¹(B ∩ J') ⊆ A ∩ J`.
  have hle2 : Submodule.comap g (Submodule.comap B.subtype J') ≤ Submodule.comap A.subtype J := by
    intro a ha
    change (g a : N) ∈ J' at ha
    rw [hg_coe] at ha
    change (a : M) ∈ J
    have h1 : ψ (T (a : M)) ∈ J := hψJ' (T (a : M)) ha
    have h2 : ψ (T (a : M)) - (a : M) ∈ J := hψT a.1 a.2
    simpa using J.sub_mem h1 h2
  -- `g ∘ f = id` on `B`, because `T ∘ ψ = id` there.
  have hgf : ∀ b : ↥B, g (f b) = b := by
    intro b
    apply Subtype.ext
    rw [hg_coe, hf_coe]
    exact hTψ b.1 b.2
  -- the induced map on quotients
  set φ : ↥A ⧸ Submodule.comap A.subtype J →ₗ[ℂ] ↥B ⧸ Submodule.comap B.subtype J' :=
    (Submodule.comap A.subtype J).mapQ (Submodule.comap B.subtype J') g hle1 with hφ
  -- it is injective, since `comap g B' = A'`
  have hker : LinearMap.ker φ = ⊥ := by
    rw [hφ, Submodule.ker_mapQ]
    have heq : Submodule.comap g (Submodule.comap B.subtype J') = Submodule.comap A.subtype J :=
      le_antisymm hle2 hle1
    rw [heq, Submodule.mkQ_map_self]
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
  -- it is surjective, since `g ∘ f = id`
  have hsurj : Function.Surjective φ := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H b =>
      refine ⟨Submodule.Quotient.mk (f b), ?_⟩
      rw [hφ]
      simp only [Submodule.mapQ_apply]
      rw [hgf b]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)

end Work.RB

end

/- SOURCE: Submission.Work.RB.hilb_reduce -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

open MvPolynomial

set_option linter.unusedVariables false in
/-- If the homogeneous ideal `J` contains the variable `X v`, then `R/J` only involves the
remaining variables: the Hilbert function of `R/J` in `σ` equals that of the corresponding
quotient of `MvPolynomial {x // x ≠ v} ℂ`. -/
theorem hilb_reduce {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ) {v : σ}
    (J : Ideal (MvPolynomial σ ℂ)) (hX : MvPolynomial.X v ∈ J) (hJ : IsWHomog w J)
    (d : Fin n →₀ ℕ) :
    hilb w J d = hilb (fun x : {x : σ // x ≠ v} => w x.1)
      (Ideal.comap (MvPolynomial.rename (Subtype.val)) J) d := by
  classical
  -- `(X v)` is contained in `J`, since `X v ∈ J`.
  have hspan : Ideal.span {MvPolynomial.X v} ≤ J := by
    rw [Ideal.span_le]
    simpa using hX
  -- `ψ = rename Subtype.val` sends `R' = ℂ[x : x ≠ v]` into `R`, `T = killCompl` is its
  -- left inverse (it substitutes `X v = 0`).
  have hψA : ∀ b ∈ homPiece (fun x : {x : σ // x ≠ v} => w x.1) d,
      (MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ)) b ∈ homPiece w d := by
    intro b hb
    exact isWeightedHomogeneous_rename (M := Fin n →₀ ℕ) w (Subtype.val)
      Subtype.val_injective hb
  have hTB : ∀ a ∈ homPiece w d,
      (MvPolynomial.killCompl (f := Subtype.val)
        (Subtype.val_injective (p := fun x => x ≠ v))) a ∈
        homPiece (fun x : {x : σ // x ≠ v} => w x.1) d := by
    intro a ha
    exact isWeightedHomogeneous_killCompl (M := Fin n →₀ ℕ) w
      (f := (Subtype.val : {x : σ // x ≠ v} → σ))
      (Subtype.val_injective (p := fun x => x ≠ v)) ha
  have key : Module.finrank ℂ (homPiece w d ⧸
        Submodule.comap (homPiece w d).subtype (J.restrictScalars ℂ)) =
      Module.finrank ℂ (homPiece (fun x : {x : σ // x ≠ v} => w x.1) d ⧸
        Submodule.comap (homPiece (fun x : {x : σ // x ≠ v} => w x.1) d).subtype
          ((Ideal.comap (MvPolynomial.rename (Subtype.val)) J).restrictScalars ℂ)) := by
    refine finrank_quot_eq_of_retract
      ((MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ)).toLinearMap)
      ((MvPolynomial.killCompl (f := Subtype.val)
        (Subtype.val_injective (p := fun x => x ≠ v))).toLinearMap)
      (homPiece w d) (homPiece (fun x : {x : σ // x ≠ v} => w x.1) d)
      (J.restrictScalars ℂ)
      ((Ideal.comap (MvPolynomial.rename (Subtype.val)) J).restrictScalars ℂ)
      hψA hTB ?_ ?_ ?_ ?_
    · -- `ψ` maps the pulled-back ideal into `J`
      intro b hb
      exact hb
    · -- `T` maps `J` into the pulled-back ideal: `ψ (T a) ≡ a (mod X v)` and `X v ∈ J`
      intro a ha
      have h1 : (MvPolynomial.rename (Subtype.val : {x : σ // x ≠ v} → σ)
          (MvPolynomial.killCompl (f := Subtype.val)
            (Subtype.val_injective (p := fun x => x ≠ v)) a) - a) ∈ J :=
        hspan (rename_killCompl_sub_mem_span v a)
      simpa using J.add_mem h1 ha
    · -- `T` is a left inverse of `ψ`
      intro b _
      exact MvPolynomial.killCompl_rename_app (Subtype.val_injective (p := fun x => x ≠ v)) b
    · -- `ψ (T a) ≡ a` modulo `J`
      intro a _
      exact hspan (rename_killCompl_sub_mem_span v a)
  unfold hilb
  exact key

end Work.RB

end

/- SOURCE: Submission.Work.RB.weightedHomogeneousComponent_monomial -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

open MvPolynomial

theorem weightedHomogeneousComponent_monomial {σ M R : Type*} [CommSemiring R] [AddCommMonoid M]
    [DecidableEq M] (w : σ → M) (n : M) (d : σ →₀ ℕ) (a : R) :
    MvPolynomial.weightedHomogeneousComponent w n (MvPolynomial.monomial d a) =
      if Finsupp.weight w d = n then MvPolynomial.monomial d a else 0 := by
  by_cases hw : Finsupp.weight w d = n
  · rw [if_pos hw]
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_same
      (isWeightedHomogeneous_monomial w d a hw)
  · rw [if_neg hw]
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne n
      (isWeightedHomogeneous_monomial w d a rfl) (Ne.symm hw)

end Work.RB

end

/- SOURCE: Submission.Work.RB.isWHomog_colon -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

/-- The colon ideal `(I : X v)` of a `w`-homogeneous ideal `I` is again `w`-homogeneous. -/
theorem isWHomog_colon {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ) {v : σ}
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsWHomog w I) :
    IsWHomog w (Submodule.colon (I : Submodule (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
      ({MvPolynomial.X v} : Set (MvPolynomial σ ℂ))) := by
  intro p hp d
  -- Unfold the colon: `p ∈ (I : X v) ↔ p * X v ∈ I`, and likewise for the goal.
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp ⊢
  -- `I` is `w`-homogeneous, so the `(d + w v)`-component of `p * X v` lies in `I`.
  have key := hI (p * MvPolynomial.X v) hp (d + w v)
  -- `X v` is weighted homogeneous of degree `w v`, so multiplying by it shifts the
  -- weighted homogeneous component by exactly `w v`; the other components die.
  have h1 := Work.BW.weightedHomogeneousComponent_mul_of_mem (R := ℂ) (w := w) (D := w v)
    (P := MvPolynomial.X v) (MvPolynomial.isWeightedHomogeneous_X ℂ w v) p d
  have hcomp : MvPolynomial.weightedHomogeneousComponent w (d + w v) (p * MvPolynomial.X v)
      = MvPolynomial.weightedHomogeneousComponent w d p * MvPolynomial.X v := by
    rw [mul_comm p (MvPolynomial.X v), h1, mul_comm]
  rwa [hcomp] at key

end Work.RB

end

/- SOURCE: Submission.Work.RB.isWHomog_sup_span_X -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

open MvPolynomial

/-- If `X v` divides `p`, then it divides every weighted homogeneous component of `p`.
This is the coefficient-wise statement that the homogeneity decomposition of a multiple of
`X v` is again a multiple of `X v`. -/
lemma X_dvd_weightedHomogeneousComponent {n : ℕ} {σ : Type*} [Fintype σ]
    (w : σ → Fin n →₀ ℕ) {v : σ} {p : MvPolynomial σ ℂ}
    (h : MvPolynomial.X v ∣ p) (d : Fin n →₀ ℕ) :
    MvPolynomial.X v ∣ MvPolynomial.weightedHomogeneousComponent w d p := by
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext m
  by_cases hm : Finsupp.single v 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm]; simp
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm,
      MvPolynomial.coeff_weightedHomogeneousComponent]
    have hp : p.coeff m = 0 := by
      rw [← MvPolynomial.coeff_modMonomial_of_not_le p hm, h]
      simp
    rw [hp]; simp

/-- A sum of two `w`-homogeneous ideals is `w`-homogeneous. -/
lemma isWHomog_sup {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ)
    {I J : Ideal (MvPolynomial σ ℂ)} (hI : IsWHomog w I) (hJ : IsWHomog w J) :
    IsWHomog w (I ⊔ J) := by
  intro p hp d
  rw [Submodule.mem_sup] at hp
  obtain ⟨a, ha, b, hb, hab⟩ := hp
  rw [← hab, map_add]
  exact Submodule.add_mem_sup (hI a ha d) (hJ b hb d)

/-- The principal ideal `(X v)` is `w`-homogeneous, since its generator `X v` is
`w`-homogeneous of weight `w v`. -/
lemma isWHomog_span_X {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ) (v : σ) :
    IsWHomog w (Ideal.span {MvPolynomial.X v}) := by
  intro p hp d
  rw [Ideal.mem_span_singleton] at hp ⊢
  exact X_dvd_weightedHomogeneousComponent w hp d

/-- `I + (X v)` of a `w`-homogeneous ideal `I` is again `w`-homogeneous. -/
theorem isWHomog_sup_span_X {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ) {v : σ}
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsWHomog w I) :
    IsWHomog w (I ⊔ Ideal.span {MvPolynomial.X v}) :=
  isWHomog_sup w hI (isWHomog_span_X w v)

end Work.RB

end

/- SOURCE: Submission.Work.RB.graded_hilbert -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.RB

open MvPolynomial

noncomputable section

variable {n : ℕ}

/-! ## Elementary helpers -/

/-- Evaluation after substitution: `(aeval f P).eval x = P.eval (fun j => (f j).eval x)`. -/
theorem eval_aeval_apply (f : Fin n → MvPolynomial (Fin n) ℚ) (x : Fin n → ℚ)
    (P : MvPolynomial (Fin n) ℚ) :
    (MvPolynomial.aeval f P).eval x = P.eval (fun j => (f j).eval x) := by
  have h2 : (MvPolynomial.aeval x).comp (MvPolynomial.aeval f)
      = MvPolynomial.aeval (fun j => (f j).eval x) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  calc (MvPolynomial.aeval f P).eval x
      = MvPolynomial.aeval x (MvPolynomial.aeval f P) := rfl
    _ = ((MvPolynomial.aeval x).comp (MvPolynomial.aeval f)) P := rfl
    _ = MvPolynomial.aeval (fun j => (f j).eval x) P := by rw [h2]
    _ = P.eval (fun j => (f j).eval x) := rfl

/-- Substitution decreasing the `i`-th variable by one. -/
def shiftP (i : Fin n) (P : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun j => if j = i then MvPolynomial.X j - 1 else MvPolynomial.X j) P

theorem shiftP_eval {i : Fin n} (P : MvPolynomial (Fin n) ℚ) {d : Fin n →₀ ℕ} (hd : 1 ≤ d i) :
    (shiftP i P).eval (fun j => (d j : ℚ)) =
      P.eval (fun j => (((d - (Finsupp.single i 1 : Fin n →₀ ℕ)) j : ℕ) : ℚ)) := by
  have hassgn : (fun j => (MvPolynomial.eval (fun j => (d j : ℚ)))
        (if j = i then MvPolynomial.X j - 1 else MvPolynomial.X j))
      = (fun j => (((d - (Finsupp.single i 1 : Fin n →₀ ℕ)) j : ℕ) : ℚ)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl]
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, map_one]
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hd]
      norm_num
    · rw [if_neg hj]
      simp only [MvPolynomial.eval_X]
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, tsub_zero]
  rw [shiftP,
    eval_aeval_apply (f := fun j => if j = i then MvPolynomial.X j - 1 else MvPolynomial.X j)
      (x := fun j => (d j : ℚ)), hassgn]

/-- Substitution increasing the `i`-th variable by one. -/
def upP (i : Fin n) (P : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun j => if j = i then MvPolynomial.X j + 1 else MvPolynomial.X j) P

theorem upP_eval {i : Fin n} (P : MvPolynomial (Fin n) ℚ) (d : Fin n →₀ ℕ) :
    (upP i P).eval (fun j => (d j : ℚ)) =
      P.eval (fun j => (((d + (Finsupp.single i 1 : Fin n →₀ ℕ)) j : ℕ) : ℚ)) := by
  have hassgn : (fun j => (MvPolynomial.eval (fun j => (d j : ℚ)))
        (if j = i then MvPolynomial.X j + 1 else MvPolynomial.X j))
      = (fun j => (((d + (Finsupp.single i 1 : Fin n →₀ ℕ)) j : ℕ) : ℚ)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl]
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, map_one]
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    · rw [if_neg hj]
      simp only [MvPolynomial.eval_X]
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
  rw [upP,
    eval_aeval_apply (f := fun j => if j = i then MvPolynomial.X j + 1 else MvPolynomial.X j)
      (x := fun j => (d j : ℚ)), hassgn]

theorem tsub_single_add (q : Fin n →₀ ℕ) (i : Fin n) (h : 1 ≤ q i) :
    (q - (Finsupp.single i 1 : Fin n →₀ ℕ)) + Finsupp.single i 1 = q := by
  ext j
  rw [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hj : j = i
  · subst hj; simp only [Finsupp.single_eq_same]; omega
  · simp only [Finsupp.single_eq_of_ne hj, tsub_zero, add_zero]

/-! ## Renaming along an injection is graded

We give a self-contained proof (the standalone module `weight_mapDomain`/`isWHomog_comap_rename`
is not imported here because of a name clash between agent-authored files). -/

theorem rb_weight_mapDomain {α β M : Type*} [AddCommMonoid M] (w : β → M) (f : α → β)
    (x : α →₀ ℕ) : Finsupp.weight w (Finsupp.mapDomain f x) = Finsupp.weight (w ∘ f) x := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun b => by simp) (fun b m₁ m₂ => by simp [add_smul])

theorem rb_rename_whc {σ τ M R : Type*} [CommSemiring R] [AddCommMonoid M] [DecidableEq M]
    (f : σ → τ) (w : τ → M) (n : M) (p : MvPolynomial σ R) :
    MvPolynomial.rename f (MvPolynomial.weightedHomogeneousComponent (fun a => w (f a)) n p) =
      MvPolynomial.weightedHomogeneousComponent w n (MvPolynomial.rename f p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      by_cases h : Finsupp.weight (fun a => w (f a)) d = n
      · have e1 : MvPolynomial.weightedHomogeneousComponent (fun a => w (f a)) n
            (MvPolynomial.monomial d a) = MvPolynomial.monomial d a := by
          rw [weightedHomogeneousComponent_monomial, if_pos h]
        have h' : Finsupp.weight w (Finsupp.mapDomain f d) = n := by
          rw [rb_weight_mapDomain w f d]; exact h
        have e2 : MvPolynomial.weightedHomogeneousComponent w n
            (MvPolynomial.monomial (Finsupp.mapDomain f d) a)
              = MvPolynomial.monomial (Finsupp.mapDomain f d) a := by
          rw [weightedHomogeneousComponent_monomial, if_pos h']
        simp only [e1, MvPolynomial.rename_monomial, e2]
      · have e1 : MvPolynomial.weightedHomogeneousComponent (fun a => w (f a)) n
            (MvPolynomial.monomial d a) = 0 := by
          rw [weightedHomogeneousComponent_monomial, if_neg h]
        have h' : ¬ (Finsupp.weight w (Finsupp.mapDomain f d) = n) := by
          rw [rb_weight_mapDomain w f d]; exact h
        have e2 : MvPolynomial.weightedHomogeneousComponent w n
            (MvPolynomial.monomial (Finsupp.mapDomain f d) a) = 0 := by
          rw [weightedHomogeneousComponent_monomial, if_neg h']
        simp only [e1, MvPolynomial.rename_zero, MvPolynomial.rename_monomial, e2]
  | add p q hp hq =>
      simp only [map_add, hp, hq]

theorem rb_isWHomog_comap_rename {n : ℕ} {σ : Type*} [Fintype σ] (w : σ → Fin n →₀ ℕ) {v : σ}
    (J : Ideal (MvPolynomial σ ℂ)) (hJ : IsWHomog w J) :
    IsWHomog (fun x : {x : σ // x ≠ v} => w x.1)
      (Ideal.comap (MvPolynomial.rename (Subtype.val)) J) := by
  intro p hp d
  rw [Ideal.mem_comap] at hp ⊢
  rw [rb_rename_whc (Subtype.val) w d p]
  exact hJ _ hp d

/-! ## Degenerate graded pieces -/

theorem homPiece_eq_bot_of_weight_zero {σ : Type*} [Fintype σ] {w : σ → Fin n →₀ ℕ} {i : Fin n}
    (h : ∀ v : σ, (w v) i = 0) {d : Fin n →₀ ℕ} (hd : d i ≠ 0) : homPiece w d = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_homPiece] at hp
  refine MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hp (fun m hm => ?_)
  have hzero : (Finsupp.weight w m) i = 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [h v, mul_zero]
  rw [hm] at hzero
  exact hd hzero

theorem hilb_eq_zero_of_no_var {σ : Type*} [Fintype σ] {w : σ → Fin n →₀ ℕ} {i : Fin n}
    (h : ∀ v : σ, (w v) i = 0) (I : Ideal (MvPolynomial σ ℂ)) {d : Fin n →₀ ℕ}
    (hd : d i ≠ 0) : hilb w I d = 0 := by
  rw [hilb, homPiece_eq_bot_of_weight_zero h hd]
  have key := Submodule.finrank_quotient_add_finrank
    (N := Submodule.comap (⊥ : Submodule ℂ (MvPolynomial σ ℂ)).subtype (I.restrictScalars ℂ))
  rw [finrank_bot] at key
  omega

/-! ## The main theorem -/

/-- **Multigraded Hilbert–Samuel** (fixed: the weights must be basis vectors, else the Hilbert
function is only a *quasi*-polynomial; see the counterexamples in review).

For a `w`-homogeneous ideal `I` of `R = MvPolynomial σ ℂ`, where every variable has weight a basis
vector `eᵢ`, the dimension over `ℂ` of the multigraded piece of `R/I` of multidegree `d` is, for all
`d` whose coordinates are all large enough, given by a polynomial in `d`.

Proof route: induction on the (finite) variable set `σ`.  Pick a variable `x = X v` of multidegree
`e`, and use the exact sequence of graded `R`-modules
`0 → (I : x)/I → R/I → R/I → R/(I + (x)) → 0`
(the middle map is multiplication by `x`).  Both outer modules are killed by `x`, hence are graded
modules over `MvPolynomial (σ \ {v}) ℂ` (e.g. via `MvPolynomial.optionEquivLeft` /
`MvPolynomial.finSuccEquiv` after removing the variable), and they are finitely generated; the
induction hypothesis (or a generalisation of it to finitely generated graded modules over the
subring) applies to them.  It then gives eventual polynomiality of the difference
`d ↦ dim (R/I)_d` in the `v`-coordinate, and partial sums of an eventually polynomial function are
eventually polynomial (express a polynomial as a combination of the binomial functions
`n ↦ n.choose k`, whose partial sums are `n ↦ (n+1).choose (k+1)`). -/
theorem graded_hilbert {n : ℕ} {σ : Type} [Fintype σ] (w : σ → Fin n →₀ ℕ)
    (hw : ∀ v : σ, ∃ i : Fin n, w v = Finsupp.single i 1)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ p ∈ I, ∀ d, MvPolynomial.weightedHomogeneousComponent w d p ∈ I) :
    ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ), ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) →
      ((Module.finrank ℂ (MvPolynomial.weightedHomogeneousSubmodule ℂ w d ⧸
        Submodule.comap (MvPolynomial.weightedHomogeneousSubmodule ℂ w d).subtype
          (I.restrictScalars ℂ)) : ℕ) : ℚ) = P.eval (fun i => (d i : ℚ)) := by
  classical
  suffices H : ∀ m, ∀ (τ : Type) [Fintype τ], Fintype.card τ = m →
      ∀ (w : τ → Fin n →₀ ℕ), (∀ v, ∃ i, w v = Finsupp.single i 1) →
      ∀ (J : Ideal (MvPolynomial τ ℂ)), IsWHomog w J →
        ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ), ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) →
          ((hilb w J d : ℕ) : ℚ) = P.eval (fun i => (d i : ℚ)) by
    obtain ⟨P, N, hPN⟩ := H (Fintype.card σ) σ rfl w hw I hI
    exact ⟨P, N, hPN⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro τ _ hcard w hw J hJ
    have hw_ne : ∀ v : τ, w v ≠ 0 := fun v => by
      obtain ⟨i, hi⟩ := hw v
      rw [hi]
      exact Finsupp.single_ne_zero.mpr one_ne_zero
    have key : ∀ J : Ideal (MvPolynomial τ ℂ), IsWHomog w J →
        ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ), ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) →
          ((hilb w J d : ℕ) : ℚ) = P.eval (fun i => (d i : ℚ)) := by
      intro J
      let C : Ideal (MvPolynomial τ ℂ) → Prop := fun K => IsWHomog w K →
          ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ), ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) →
            ((hilb w K d : ℕ) : ℚ) = P.eval (fun i => (d i : ℚ))
      change C J
      refine WellFounded.induction (C := C) (r := (· > ·))
        (IsNoetherian.wf (inferInstance : IsNoetherian (MvPolynomial τ ℂ) (MvPolynomial τ ℂ))) J ?_
      intro J ihJ hJ
      -- eventual polynomiality of `J + (X v)` via the outer induction
      have hspan : ∀ v : τ, ∃ (P : MvPolynomial (Fin n) ℚ) (N : ℕ),
          ∀ d : Fin n →₀ ℕ, (∀ i, N ≤ d i) →
          ((hilb w (J ⊔ Ideal.span {MvPolynomial.X v}) d : ℕ) : ℚ)
            = P.eval (fun i => (d i : ℚ)) := by
        intro v
        have hX : MvPolynomial.X v ∈ J ⊔ Ideal.span {MvPolynomial.X v} :=
          Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
        have hJ' : IsWHomog w (J ⊔ Ideal.span {MvPolynomial.X v}) :=
          isWHomog_sup_span_X w hJ
        have hcard' : Fintype.card {x : τ // x ≠ v} < m := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (p := fun a => a ≠ v) (x := v) (by simp)
        obtain ⟨P₁, N₁, hP₁raw⟩ := ih (Fintype.card {x : τ // x ≠ v}) hcard'
          {x : τ // x ≠ v} rfl (fun x => w x.1) (fun x => hw x.1)
          (Ideal.comap (MvPolynomial.rename (Subtype.val)) (J ⊔ Ideal.span {MvPolynomial.X v}))
          (rb_isWHomog_comap_rename w (J ⊔ Ideal.span {MvPolynomial.X v}) hJ')
        refine ⟨P₁, N₁, fun d hd => ?_⟩
        rw [hilb_reduce w (J ⊔ Ideal.span {MvPolynomial.X v}) hX hJ' d]
        exact hP₁raw d hd
      by_cases hA : ∃ v : τ, ¬ (Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
          (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ))) ≤ J
      · -- Case A: some colon ideal strictly contains `J`
        obtain ⟨v, hv⟩ := hA
        obtain ⟨i, hi⟩ := hw v
        obtain ⟨P₁, N₁, hP₁⟩ := hspan v
        have hJ'' : IsWHomog w (Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
            (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ))) :=
          isWHomog_colon (v := v) (I := J) w hJ
        have hle : J ≤ Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
            (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ)) := by
          intro p hp
          rw [Submodule.mem_colon_singleton]
          exact Ideal.mul_mem_right (MvPolynomial.X v) J hp
        have hlt : J < Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
            (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ)) :=
          lt_of_le_of_ne hle (fun h => hv (le_of_eq h.symm))
        obtain ⟨P₂, N₂, hP₂⟩ := ihJ _ hlt hJ''
        refine ⟨P₁ + shiftP i P₂, max N₁ (N₂ + 1), fun q hq => ?_⟩
        have hqN₁ : ∀ j, N₁ ≤ q j := fun j => le_trans (le_max_left _ _) (hq j)
        have hqN₂ : ∀ j, N₂ + 1 ≤ q j := fun j => le_trans (le_max_right _ _) (hq j)
        have hqi : 1 ≤ q i := by have := hqN₂ i; omega
        have hrel := hilb_add_X w hw_ne (v := v) J hJ
          (q - (Finsupp.single i 1 : Fin n →₀ ℕ))
        rw [hi, tsub_single_add q i hqi] at hrel
        have hE : ∀ j, N₂ ≤ (q - (Finsupp.single i 1 : Fin n →₀ ℕ)) j := by
          intro j
          rw [Finsupp.tsub_apply]
          by_cases hj : j = i
          · subst hj; rw [Finsupp.single_eq_same]; have := hqN₂ j; omega
          · rw [Finsupp.single_eq_of_ne hj, tsub_zero]; have := hqN₂ j; omega
        rw [MvPolynomial.eval_add]
        rw [show ((hilb w J q : ℕ) : ℚ)
              = ((hilb w (J ⊔ Ideal.span {MvPolynomial.X v}) q : ℕ) : ℚ)
                + ((hilb w (Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
                    (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ)))
                    (q - (Finsupp.single i 1 : Fin n →₀ ℕ)) : ℕ) : ℚ) from by
            rw [hrel]; push_cast; ring]
        rw [hP₁ q hqN₁, hP₂ _ hE, ← shiftP_eval (i := i) P₂ hqi]
      · -- Case B: all colon ideals equal `J`; use the difference criterion
        have hcol : ∀ v : τ, Submodule.colon (J : Submodule (MvPolynomial τ ℂ)
            (MvPolynomial τ ℂ)) ({MvPolynomial.X v} : Set (MvPolynomial τ ℂ)) = J := by
          intro v
          exact le_antisymm (by by_contra h; exact hA ⟨v, h⟩) (by
            intro p hp
            rw [Submodule.mem_colon_singleton]
            exact Ideal.mul_mem_right (MvPolynomial.X v) J hp)
        have hdata : ∀ i : Fin n, ∃ M : ℕ, ∃ Q : MvPolynomial (Fin n) ℚ,
            ∀ d : Fin n →₀ ℕ, (∀ j, M ≤ d j) →
              (fun d => (hilb w J d : ℚ)) (d + Finsupp.single i 1)
                - (fun d => (hilb w J d : ℚ)) d = Q.eval (fun j => (d j : ℚ)) := by
          intro i
          by_cases hc : ∃ v : τ, w v = Finsupp.single i 1
          · obtain ⟨v, hv⟩ := hc
            obtain ⟨P₁, N₁, hP₁⟩ := hspan v
            refine ⟨N₁, upP i P₁, fun d hd => ?_⟩
            change ((hilb w J (d + (Finsupp.single i 1 : Fin n →₀ ℕ)) : ℕ) : ℚ) - ((hilb w J d : ℕ) : ℚ)
              = (upP i P₁).eval (fun j => (d j : ℚ))
            have hrel := hilb_add_X w hw_ne (v := v) J hJ d
            rw [hv, hcol v] at hrel
            have hcast : ((hilb w J (d + (Finsupp.single i 1 : Fin n →₀ ℕ)) : ℕ) : ℚ)
                - ((hilb w J d : ℕ) : ℚ)
                = ((hilb w (J ⊔ Ideal.span {MvPolynomial.X v})
                    (d + Finsupp.single i 1) : ℕ) : ℚ) := by
              rw [hrel]; push_cast; ring
            have hdN₁ : ∀ j, N₁ ≤ (d + (Finsupp.single i 1 : Fin n →₀ ℕ)) j := by
              intro j; rw [Finsupp.add_apply]
              exact le_trans (hd j) (Nat.le_add_right _ _)
            rw [hcast, hP₁ _ hdN₁, upP_eval]
          · have hvzero : ∀ v : τ, (w v) i = 0 := by
              intro v
              obtain ⟨j, hj⟩ := hw v
              rw [hj]
              by_cases hji : j = i
              · exact absurd ⟨v, by rw [hj, hji]⟩ hc
              · rw [Finsupp.single_eq_of_ne (Ne.symm hji)]
            refine ⟨1, 0, fun d hd => ?_⟩
            change ((hilb w J (d + (Finsupp.single i 1 : Fin n →₀ ℕ)) : ℕ) : ℚ) - ((hilb w J d : ℕ) : ℚ)
              = (0 : MvPolynomial (Fin n) ℚ).eval (fun j => (d j : ℚ))
            have h1 : hilb w J (d + (Finsupp.single i 1 : Fin n →₀ ℕ)) = 0 := by
              refine hilb_eq_zero_of_no_var hvzero J ?_
              rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            have h2 : hilb w J d = 0 :=
              hilb_eq_zero_of_no_var hvzero J (by have := hd i; omega)
            rw [h1, h2]; simp
        have hstep : ∃ M : ℕ, ∀ i : Fin n, ∃ Q : MvPolynomial (Fin n) ℚ,
            ∀ d : Fin n →₀ ℕ, (∀ j, M ≤ d j) →
              (fun d => (hilb w J d : ℚ)) (d + Finsupp.single i 1)
                - (fun d => (hilb w J d : ℚ)) d = Q.eval (fun j => (d j : ℚ)) := by
          choose Mf Qf hQf using hdata
          exact ⟨Finset.univ.sup Mf, fun i => ⟨Qf i, fun d hd =>
            hQf i d (fun j => le_trans (Finset.le_sup (Finset.mem_univ i)) (hd j))⟩⟩
        exact eventuallyPoly_of_diffs hstep
    exact key J hJ

end

end Work.RB

end

/- SOURCE: Submission.Work.BW.hset_zero_cosets_aux -/
section


/-! Auxiliary lemmas for `Submission.Work.BW.hset_zero_cosets`.

Content: the elementary group laws of `G = G_a × G_m^N` in the affine coordinates of
`DefsB`, the compatibility of `transl` with the group law, preservation of multihomogeneity
under the graded automorphisms `transl g`, and the routing of minimal primes through
associated primes.  -/

namespace Work.BW

section GroupLaws

variable {N : ℕ}

theorem hsc_gmul_assoc (a b c : Fin (N + 1) → ℂ) :
    gmul (gmul a b) c = gmul a (gmul b c) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, Fin.cons_zero, Fin.cons_succ, add_assoc]
  | succ j => simp [gmul, Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem hsc_gmul_comm (a b : Fin (N + 1) → ℂ) : gmul a b = gmul b a := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, Fin.cons_zero, Fin.cons_succ, add_comm]
  | succ j => simp [gmul, Fin.cons_zero, Fin.cons_succ, mul_comm]

theorem hsc_gmul_gone_left (b : Fin (N + 1) → ℂ) : gmul (gone N) b = b := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, gone, Fin.cons_zero, Fin.cons_succ]
  | succ j => simp [gmul, gone, Fin.cons_zero, Fin.cons_succ]

theorem hsc_gmul_gone_right (a : Fin (N + 1) → ℂ) : gmul a (gone N) = a := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, gone, Fin.cons_zero, Fin.cons_succ]
  | succ j => simp [gmul, gone, Fin.cons_zero, Fin.cons_succ]

theorem hsc_ginv_gone : ginv (gone N) = (gone N : Fin (N + 1) → ℂ) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [ginv, gone, Fin.cons_zero, Fin.cons_succ]
  | succ j => simp [ginv, gone, Fin.cons_zero, Fin.cons_succ]

theorem hsc_inG_gone : InG (gone N : Fin (N + 1) → ℂ) := by
  intro i
  simp [gone, Fin.cons_succ]

theorem hsc_inG_gmul {a b : Fin (N + 1) → ℂ} (ha : InG a) (hb : InG b) : InG (gmul a b) := by
  intro i
  simp only [gmul, Fin.cons_succ]
  exact mul_ne_zero (ha i) (hb i)

theorem hsc_inG_ginv {a : Fin (N + 1) → ℂ} (ha : InG a) : InG (ginv a) := by
  intro i
  simp only [ginv, Fin.cons_succ]
  exact inv_ne_zero (ha i)

theorem hsc_gmul_ginv_left (a : Fin (N + 1) → ℂ) (ha : InG a) : gmul (ginv a) a = gone N := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, ginv, gone, Fin.cons_zero, Fin.cons_succ]
  | succ j =>
      simp only [gmul, ginv, gone, Fin.cons_zero, Fin.cons_succ]
      rw [inv_mul_cancel₀]
      exact ha j

theorem hsc_gmul_ginv_right (a : Fin (N + 1) → ℂ) (ha : InG a) : gmul a (ginv a) = gone N := by
  funext i
  induction i using Fin.cases with
  | zero => simp [gmul, ginv, gone, Fin.cons_zero, Fin.cons_succ]
  | succ j =>
      simp only [gmul, ginv, gone, Fin.cons_zero, Fin.cons_succ]
      rw [mul_inv_cancel₀]
      exact ha j

/-- `a · (a⁻¹ · b) = b` for `a ∈ G`. -/
theorem hsc_gmul_inv_cancel {a b : Fin (N + 1) → ℂ} (ha : InG a) :
    gmul a (gmul (ginv a) b) = b := by
  rw [← hsc_gmul_assoc, hsc_gmul_ginv_right a ha, hsc_gmul_gone_left]

end GroupLaws

section Transl

variable {N : ℕ}

theorem hsc_eval_transl (g : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ) (F : MR N) :
    MvPolynomial.eval x (transl g F) = MvPolynomial.eval (coneAct g x) F :=
  (transl_basic g g).1 x F

theorem hsc_coneAct_conePt (g y : Fin (N + 1) → ℂ) :
    coneAct g (conePt N y) = conePt N (gmul g y) :=
  (transl_basic g g).2.1 y

theorem hsc_transl_transl (g h : Fin (N + 1) → ℂ) (F : MR N) :
    transl g (transl h F) = transl (gmul g h) F :=
  (transl_basic g h).2.2.1 F

theorem hsc_transl_homPiece (g : Fin (N + 1) → ℂ) (d : Fin (N + 1) →₀ ℕ) {F : MR N}
    (hF : F ∈ homPiece N d) : transl g F ∈ homPiece N d :=
  (transl_basic g g).2.2.2.1 d F hF

theorem hsc_transl_inv {g : Fin (N + 1) → ℂ} (hg : InG g) (F : MR N) :
    transl (ginv g) (transl g F) = F :=
  (transl_basic g g).2.2.2.2 hg F

theorem hsc_transl_gone (F : MR N) : transl (gone N) F = F := by
  have h1 : transl (gone N) (transl (gone N) F) = transl (gone N) F := by
    rw [hsc_transl_transl, hsc_gmul_gone_left]
  have h2 : transl (ginv (gone N)) (transl (gone N) F) = F :=
    hsc_transl_inv hsc_inG_gone F
  rw [hsc_ginv_gone] at h2
  rw [← h1]
  exact h2

/-- `transl (g⁻¹)` is a right inverse of `transl g` for `g ∈ G`. -/
theorem hsc_transl_right_inv {g : Fin (N + 1) → ℂ} (hg : InG g) (F : MR N) :
    transl g (transl (ginv g) F) = F := by
  rw [hsc_transl_transl, hsc_gmul_ginv_right g hg, hsc_transl_gone]

theorem hsc_transl_surj {g : Fin (N + 1) → ℂ} (hg : InG g) :
    Function.Surjective (transl g) := by
  intro F
  exact ⟨transl (ginv g) F, hsc_transl_right_inv hg F⟩

theorem hsc_transl_ginv_surj {g : Fin (N + 1) → ℂ} (hg : InG g) :
    Function.Surjective (transl (ginv g)) := by
  intro F
  exact ⟨transl g F, hsc_transl_inv hg F⟩

theorem hsc_transl_ginv_inj {g : Fin (N + 1) → ℂ} (hg : InG g) :
    Function.Injective (transl (ginv g)) := by
  intro F F' h
  have h1 : transl g (transl (ginv g) F) = transl g (transl (ginv g) F') := by rw [h]
  rwa [hsc_transl_right_inv hg F, hsc_transl_right_inv hg F'] at h1

/-- `transl (g⁻¹)` maps a prime to a prime (its kernel is trivial). -/
theorem hsc_map_ginv_isPrime {g : Fin (N + 1) → ℂ} (hg : InG g) {p : Ideal (MR N)}
    (hp : p.IsPrime) : (Ideal.map (transl (ginv g)) p).IsPrime := by
  haveI := hp
  refine Ideal.map_isPrime_of_surjective (f := (transl (ginv g) : MR N →+* MR N))
    (hsc_transl_ginv_surj hg) ?_
  intro x hx
  have hx' : transl (ginv g) x = 0 := by
    rw [← RingHom.coe_coe (transl (ginv g))]
    exact RingHom.mem_ker.mp hx
  have hx0 : x = 0 := by
    rw [← hsc_transl_right_inv hg x, hx', map_zero]
  rw [hx0]
  exact p.zero_mem

theorem hsc_map_transl_map_ginv {g : Fin (N + 1) → ℂ} (hg : InG g) (J : Ideal (MR N)) :
    Ideal.map (transl g) (Ideal.map (transl (ginv g)) J) = J := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Ideal.mem_map_iff_of_surjective (transl g) (hsc_transl_surj hg)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Ideal.mem_map_iff_of_surjective (transl (ginv g)) (hsc_transl_ginv_surj hg)] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rwa [hsc_transl_right_inv hg]
  · intro x hx
    have heq : transl g (transl (ginv g) x) = x := hsc_transl_right_inv hg x
    rw [← heq]
    exact Ideal.mem_map_of_mem (transl g) (Ideal.mem_map_of_mem (transl (ginv g)) hx)

theorem hsc_map_gmul_transl {g h : Fin (N + 1) → ℂ} (hg : InG g) (hh : InG h)
    (J : Ideal (MR N)) :
    Ideal.map (transl (gmul g h)) J = Ideal.map (transl g) (Ideal.map (transl h) J) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Ideal.mem_map_iff_of_surjective (transl (gmul g h)) (hsc_transl_surj (hsc_inG_gmul hg hh))]
      at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hsc_transl_transl g h y]
    exact Ideal.mem_map_of_mem (transl g) (Ideal.mem_map_of_mem (transl h) hy)
  · intro x hx
    rw [Ideal.mem_map_iff_of_surjective (transl g) (hsc_transl_surj hg)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Ideal.mem_map_iff_of_surjective (transl h) (hsc_transl_surj hh)] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hsc_transl_transl g h z]
    exact Ideal.mem_map_of_mem (transl (gmul g h)) hz

end Transl

section ConeAct

variable {N : ℕ}

/-- The action of `G` on cone points is an action: applying `a` then `b` is applying `a·b`. -/
theorem hsc_coneAct_comp (a b : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ) :
    coneAct b (coneAct a x) = coneAct (gmul a b) x := by
  funext v
  have h1 : MvPolynomial.eval (coneAct b (coneAct a x)) (MvPolynomial.X v)
      = MvPolynomial.eval (coneAct (gmul a b) x) (MvPolynomial.X v) := by
    rw [← hsc_eval_transl b (coneAct a x) (MvPolynomial.X v)]
    rw [← hsc_eval_transl a x (transl b (MvPolynomial.X v))]
    rw [hsc_transl_transl a b (MvPolynomial.X v)]
    exact hsc_eval_transl (gmul a b) x (MvPolynomial.X v)
  simpa using h1

theorem hsc_coneAct_gone (x : Fin (N + 1) × Fin 2 → ℂ) : coneAct (gone N) x = x := by
  funext v
  obtain ⟨i, j⟩ := v
  fin_cases j
  · simp [coneAct]
  · induction i using Fin.cases with
    | zero => simp [coneAct, gone, Fin.cons_zero, Fin.cons_succ]
    | succ k => simp [coneAct, gone, Fin.cons_zero, Fin.cons_succ]

theorem hsc_OnG_coneAct {g : Fin (N + 1) → ℂ} (hg : InG g) {x : Fin (N + 1) × Fin 2 → ℂ}
    (hx : OnG N x) : OnG N (coneAct g x) := by
  refine ⟨?_, ?_⟩
  · have h00 : coneAct g x (0, 0) = x (0, 0) := by simp [coneAct]
    rw [h00]; exact hx.1
  · intro i
    constructor
    · have hi0 : coneAct g x (i.succ, 0) = x (i.succ, 0) := by simp [coneAct]
      rw [hi0]; exact (hx.2 i).1
    · have hi1 : coneAct g x (i.succ, 1) = g (i.succ) * x (i.succ, 1) := by simp [coneAct]
      rw [hi1]
      exact mul_ne_zero (hg i) (hx.2 i).2

end ConeAct

section MultiHomMap

variable {N : ℕ}

/-- `transl g` preserves multihomogeneous ideals (it is a graded automorphism for `g ∈ G`). -/
theorem hsc_MultiHom_map_transl {p : Ideal (MR N)} (hp : MultiHom N p) {g : Fin (N + 1) → ℂ}
    (hg : InG g) : MultiHom N (Ideal.map (transl g) p) := by
  classical
  intro x hx d
  rw [Ideal.mem_map_iff_of_surjective (transl g) (hsc_transl_surj hg)] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨MvPolynomial.weightedHomogeneousComponent (mdeg N) d y, hp y hy d, ?_⟩
  -- the multihomogeneous components of `transl g y` are the images of those of `y`
  set s : Finset (Fin (N + 1) →₀ ℕ) :=
    (MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) (φ := y)).toFinset with hs
  have hdecomp : ∑ i ∈ s, MvPolynomial.weightedHomogeneousComponent (mdeg N) i y = y := by
    have h := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) y
    rw [finsum_eq_sum _ (MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) (φ := y))] at h
    exact h
  have hcomp : transl g y
      = ∑ i ∈ s, transl g (MvPolynomial.weightedHomogeneousComponent (mdeg N) i y) := by
    conv_lhs => rw [← hdecomp]
    exact map_sum (transl g) (fun i => MvPolynomial.weightedHomogeneousComponent (mdeg N) i y) s
  have h2 : MvPolynomial.weightedHomogeneousComponent (mdeg N) d (transl g y)
      = ∑ i ∈ s, MvPolynomial.weightedHomogeneousComponent (mdeg N) d
          (transl g (MvPolynomial.weightedHomogeneousComponent (mdeg N) i y)) := by
    conv_lhs => rw [hcomp]
    exact map_sum (MvPolynomial.weightedHomogeneousComponent (mdeg N) d)
      (fun i => transl g (MvPolynomial.weightedHomogeneousComponent (mdeg N) i y)) s
  rw [h2]
  have hterm : ∀ i ∈ s, MvPolynomial.weightedHomogeneousComponent (mdeg N) d
      (transl g (MvPolynomial.weightedHomogeneousComponent (mdeg N) i y))
      = if d = i then transl g (MvPolynomial.weightedHomogeneousComponent (mdeg N) i y)
        else 0 := by
    intro i _
    exact MvPolynomial.weightedHomogeneousComponent_of_mem
      (hsc_transl_homPiece g i (MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) y i))
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d ∈ s
  · rw [Finset.sum_eq_single d]
    · simp [hd]
    · intro i hi hid
      rw [if_neg]
      intro hcontra
      exact hid hcontra.symm
    · intro hdnot
      exact absurd hd hdnot
  · have hsfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) (φ := y)
    have hzero : MvPolynomial.weightedHomogeneousComponent (mdeg N) d y = 0 := by
      by_contra hne
      exact hd (by rw [hs]; exact hsfin.mem_toFinset.mpr hne)
    rw [Finset.sum_eq_zero]
    · rw [hzero, map_zero]
    · intro i hi
      rw [if_neg]
      intro hcontra
      exact hd (hcontra ▸ hi)

end MultiHomMap

section MinimalPrimes

variable {N : ℕ}

theorem hsc_minimalPrimes_subset_ass (I : Ideal (MR N)) :
    I.minimalPrimes ⊆ associatedPrimes (MR N) (MR N ⧸ I) := by
  have hann : Module.annihilator (MR N) (MR N ⧸ I) = I := Ideal.annihilator_quotient
  intro p hp
  rw [← hann] at hp
  exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    (MR N) (MR N ⧸ I) hp

theorem hsc_multiHom_minimalPrimes {I : Ideal (MR N)} (hI : MultiHom N I) {p : Ideal (MR N)}
    (hp : p ∈ I.minimalPrimes) : MultiHom N p :=
  multiHom_assPrime I hI p (hsc_minimalPrimes_subset_ass I hp)

end MinimalPrimes

section Hset

variable {N q : ℕ}

theorem hsc_Hset_transl_mem {w : Fin q → Fin (N + 1) → ℂ} {𝔓 I : Ideal (MR N)}
    {g : Fin (N + 1) → ℂ} (hg : g ∈ Hset w 𝔓 I 0) {F : MR N} (hF : F ∈ I) :
    transl g F ∈ 𝔓 := by
  have h := hg.2 F hF (0 : Fin q → ℕ) (by simp)
  simpa [applyH] using h

end Hset

section MeetsGCoset

variable {N : ℕ}

theorem hsc_meetsG_mono {p q : Ideal (MR N)} (hpq : p ≤ q) (hq : MeetsG N q) : MeetsG N p := by
  obtain ⟨x, hx, hxle⟩ := hq
  exact ⟨x, hx, le_trans hpq hxle⟩

/-- Translation by an element of `G` sends the cone points of a prime meeting `G` again to
cone points over `G`. -/
theorem hsc_meetsG_map_ginv {g : Fin (N + 1) → ℂ} (hg : InG g) {𝔓 : Ideal (MR N)}
    (hG : MeetsG N 𝔓) : MeetsG N (Ideal.map (transl (ginv g)) 𝔓) := by
  obtain ⟨x, hxG, hxle⟩ := hG
  refine ⟨coneAct g x, hsc_OnG_coneAct hg hxG, ?_⟩
  intro F hF
  rw [Ideal.mem_map_iff_of_surjective (transl (ginv g)) (hsc_transl_ginv_surj hg)] at hF
  obtain ⟨H, hH, rfl⟩ := hF
  rw [ptIdeal, RingHom.mem_ker, hsc_eval_transl, hsc_coneAct_comp, hsc_gmul_ginv_right g hg,
    hsc_coneAct_gone]
  exact hxle hH

/-- If `f, g ∈ G` give the same prime `τ_{f⁻¹}𝔓 = τ_{g⁻¹}𝔓`, then `g` lies in the coset
`f · stabG 𝔓`. -/
theorem hsc_mem_coset {𝔓 : Ideal (MR N)} {f g : Fin (N + 1) → ℂ} (hf : InG f) (hg : InG g)
    (h : Ideal.map (transl (ginv f)) 𝔓 = Ideal.map (transl (ginv g)) 𝔓) :
    g ∈ gmul f '' stabG 𝔓 := by
  have hfinv : InG (ginv f) := hsc_inG_ginv hf
  refine ⟨gmul (ginv f) g, ?_, ?_⟩
  · refine ⟨hsc_inG_gmul hfinv hg, ?_⟩
    have hcomm : gmul (ginv f) g = gmul g (ginv f) := hsc_gmul_comm _ _
    rw [hcomm, hsc_map_gmul_transl hg hfinv 𝔓, h]
    exact hsc_map_transl_map_ginv hg 𝔓
  · rw [hsc_gmul_inv_cancel hf]

end MeetsGCoset


section RayPolyExistence

/-! ### Ray Hilbert polynomials from the multigraded Hilbert–Samuel theorem of `Work.RB`

The multigraded Hilbert–Samuel theorem `Work.RB.graded_hilbert` gives, for a multihomogeneous
ideal in a polynomial ring whose weights are basis vectors, eventual polynomiality of the Hilbert
function in the multidegree.  Specialised to the ray `d = t • D` (`D ≥ 1`) this is exactly the
statement that the ray Hilbert function is eventually polynomial. -/

variable {N : ℕ}

/-- Substituting `X i ↦ a i * x` commutes with evaluating a multivariate polynomial at `x`. -/
private lemma bwLocal587_hsc_eval_eval₂Hom_ray (n : ℕ) (P : MvPolynomial (Fin n) ℚ) (a : Fin n → ℚ)
    (x : ℚ) :
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X) P).eval x
      = P.eval (fun i => a i * x) := by
  let φ : MvPolynomial (Fin n) ℚ →+* ℚ := (Polynomial.evalRingHom x).comp
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X))
  let ψ : MvPolynomial (Fin n) ℚ →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun i => a i * x)
  have hφψ : φ = ψ := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [φ, ψ]
    · intro i; simp [φ, ψ]
  exact congrFun (congrArg DFunLike.coe hφψ) P

/-- Existence of the ray Hilbert polynomial: for `D ≥ 1` and a multihomogeneous ideal `I` the
function `t ↦ dim (R/I)_{tD}` agrees with a polynomial in `t` for all large `t`. -/
theorem hsc_isRayPoly_of_multiHom (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) : ∃ P : Polynomial ℚ, IsRayPoly N D I P := by
  obtain ⟨P, M, hP⟩ := Work.RB.graded_hilbert (n := N + 1) (σ := Fin (N + 1) × Fin 2)
    (w := mdeg N) (fun v => ⟨v.1, rfl⟩) I (fun p hp d => hI p hp d)
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C ((D i : ℚ)) * Polynomial.X) P, ?_⟩
  rw [IsRayPoly]
  filter_upwards [Filter.eventually_ge_atTop M] with t ht
  have hdt : ∀ i : Fin (N + 1), M ≤ (t • D) i := by
    intro i
    rw [Finsupp.smul_apply, smul_eq_mul]
    calc M ≤ t := ht
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * D i := Nat.mul_le_mul_left t (hD i)
  have h1 := hP (t • D) hdt
  have h2 : (fun i : Fin (N + 1) => (((t • D) i : ℕ) : ℚ)) =
      fun i => (D i : ℚ) * (t : ℚ) := by
    funext i
    rw [Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  have h3 : ((rayHilb N D I t : ℕ) : ℚ) =
      ((Module.finrank ℂ (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (t • D) ⧸
        Submodule.comap (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (t • D)).subtype
          (I.restrictScalars ℂ)) : ℕ) : ℚ) := rfl
  rw [h3, h1, bwLocal587_hsc_eval_eval₂Hom_ray]

/-- The monomial `∏ᵢ X_{i0}^{dᵢ}` has multidegree `d`: it lies in the piece `homPiece N d`. -/
private lemma bwLocal587_hsc_prod_X_mem_homPiece {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    (∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (d i)) ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hprod : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (d i)) : MR N)
      (∑ i : Fin (N + 1), (d i) • mdeg N (i, 0)) := by
    apply MvPolynomial.IsWeightedHomogeneous.prod (R := ℂ) (σ := Fin (N + 1) × Fin 2)
      (ι := Fin (N + 1)) Finset.univ (fun i => MvPolynomial.X (i, 0) ^ (d i))
      (fun i => (d i) • mdeg N (i, 0))
    intro i _
    exact (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i, 0)).pow (d i)
  convert hprod using 2
  ext j
  simp [mdeg, Finsupp.smul_single]

/-- On a point where `X_{i0} ≠ 0` for every `i`, the monomial `∏ᵢ X_{i0}^{aᵢ}` does not vanish. -/
private lemma bwLocal587_hsc_eval_prod_X_ne_zero {N : ℕ} (x : Fin (N + 1) × Fin 2 → ℂ)
    (hx : ∀ i : Fin (N + 1), x (i, 0) ≠ 0) (a : Fin (N + 1) → ℕ) :
    MvPolynomial.eval x ((∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (a i)) : MR N) ≠ 0 := by
  rw [map_prod]
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_pow]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))

/-- An ideal meeting `G` has `rayHilb ≥ 1` in every degree `tD`: the monomial `∏ᵢ X_{i0}^{tDᵢ}`
lies in the piece `(R)_{tD}`, is nonzero at any point of `Z(I) ∩ G`, and therefore survives in
`(R/I)_{tD}`. -/
theorem hsc_rayHilb_pos_of_meetsG {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N))
    (hG : MeetsG N I) (t : ℕ) : 1 ≤ rayHilb N D I t := by
  obtain ⟨x, hx, hIx⟩ := hG
  have hx0 : ∀ i : Fin (N + 1), x (i, 0) ≠ 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact hx.1
    | succ j => exact (hx.2 j).1
  set m : MR N := ∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ ((t • D) i) with hm
  have hmmem : m ∈ homPiece N (t • D) := by
    rw [hm]; exact bwLocal587_hsc_prod_X_mem_homPiece (t • D)
  have hmnot : m ∉ I := by
    intro hmem
    have hze : MvPolynomial.eval x m = 0 := by
      have h1 : m ∈ ptIdeal N x := hIx hmem
      rw [ptIdeal, RingHom.mem_ker] at h1
      exact h1
    have hne : MvPolynomial.eval x m ≠ 0 := by
      rw [hm]; exact bwLocal587_hsc_eval_prod_X_ne_zero x hx0 (fun i => (t • D) i)
    exact hne hze
  have hfin : Module.Finite ℂ ↥(homPiece N (t • D)) := rayHilb_finite N (t • D)
  have hneq : (Submodule.Quotient.mk (p := Submodule.comap (homPiece N (t • D)).subtype
        (I.restrictScalars ℂ)) ⟨m, hmmem⟩ : ↥(homPiece N (t • D)) ⧸
        Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≠ 0 := by
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    exact hmnot (by simpa [Submodule.mem_comap] using hzero)
  have hnt : Nontrivial (↥(homPiece N (t • D)) ⧸
      Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) :=
    nontrivial_of_ne _ _ hneq
  have hpos : 0 < rayHilb N D I t := by
    rw [rayHilb]
    exact Module.finrank_pos
  omega


end RayPolyExistence
end Work.BW

end

/- SOURCE: Submission.Work.BW.chainIdeal_le_ptIdeal_gone -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-!
# `chainIdeal_le_ptIdeal_gone`

The neutral point `gone N = 0·γ` of `G = G_a × G_m^N` lies on `Z(I_r)` for every `r ≤ N+2`, hence
`I_r ≤ ptIdeal N (conePt N (gone N))`.

The mathematical content is the identity

`eval (conePt N y) (applyH w t (homog D P)) = eval y (applyW w t P)`

(dehomogenisation intertwines the homogeneous derivation `derH` with the affine one `derC`).  It is
proved here through the `ℂ`-algebra map

`dehom N : MR N →ₐ[ℂ] MvPolynomial (Fin (N+1)) ℂ`, `X_{i0} ↦ 1`, `X_{i1} ↦ Y_i`,

which satisfies `dehom N (pderiv (i,1) R) = pderiv i (dehom N R)`, `dehom N (derH v R) = derC v
(dehom N R)`, `dehom N (homog D S) = S` and `eval (conePt N y) R = eval y (dehom N R)`.
-/

open MvPolynomial

/-- Variable substitution dehomogenising the cone: `X_{i0} ↦ 1`, `X_{i1} ↦ Y_i`. -/
noncomputable def dehomVar {N : ℕ} : Fin (N + 1) × Fin 2 → MvPolynomial (Fin (N + 1)) ℂ :=
  fun v => if v.2 = 0 then 1 else MvPolynomial.X v.1

/-- The dehomogenisation map `MR N →ₐ[ℂ] MvPolynomial (Fin (N+1)) ℂ`, a left inverse of `homog`. -/
noncomputable def dehom (N : ℕ) : MR N →ₐ[ℂ] MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.aeval (dehomVar (N := N))

lemma dehom_X_zero (N : ℕ) (i : Fin (N + 1)) :
    dehom N (MvPolynomial.X (i, 0)) = 1 := by
  simp [dehom, dehomVar]

lemma dehom_X_one (N : ℕ) (i : Fin (N + 1)) :
    dehom N (MvPolynomial.X (i, 1)) = MvPolynomial.X i := by
  simp [dehom, dehomVar]

lemma dehom_C (N : ℕ) (c : ℂ) : dehom N (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [dehom]

/-- The dehomogenisation is compatible with the partial derivative in the `X_{i1}` direction. -/
lemma dehom_pderiv_X (N : ℕ) (n : Fin (N+1) × Fin 2) (k : Fin (N+1)) :
    dehom N (MvPolynomial.pderiv (k,1) (MvPolynomial.X n)) =
      MvPolynomial.pderiv k (dehom N (MvPolynomial.X n)) := by
  obtain ⟨i, b⟩ := n
  fin_cases b
  · change dehom N (MvPolynomial.pderiv (k,1) (MvPolynomial.X (i,0))) =
      MvPolynomial.pderiv k (dehom N (MvPolynomial.X (i,0)))
    rw [dehom_X_zero]
    rw [MvPolynomial.pderiv_X_of_ne (i := (k,1)) (j := (i,0)) (by simp)]
    simp
  · change dehom N (MvPolynomial.pderiv (k,1) (MvPolynomial.X (i,1))) =
      MvPolynomial.pderiv k (dehom N (MvPolynomial.X (i,1)))
    rw [dehom_X_one]
    by_cases h : i = k
    · subst h
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self]
      simp
    · rw [MvPolynomial.pderiv_X_of_ne (i := (k,1)) (j := (i,1)) (by simpa using h)]
      rw [MvPolynomial.pderiv_X_of_ne (i := k) (j := i) h]
      simp

/-- The dehomogenisation intertwines `pderiv (k,1)` on the cone with `pderiv k` downstairs. -/
lemma dehom_pderiv_one (N : ℕ) (R : MR N) (k : Fin (N + 1)) :
    dehom N (MvPolynomial.pderiv (k, 1) R) = MvPolynomial.pderiv k (dehom N R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
      have h1 : dehom N (MvPolynomial.pderiv (k,1) (p * MvPolynomial.X n))
          = MvPolynomial.pderiv k (dehom N p) * dehom N (MvPolynomial.X n)
            + dehom N p * dehom N (MvPolynomial.pderiv (k,1) (MvPolynomial.X n)) := by
        rw [pderiv_mul, map_add, map_mul, map_mul, hp]
      have h2 : MvPolynomial.pderiv k (dehom N (p * MvPolynomial.X n))
          = MvPolynomial.pderiv k (dehom N p * dehom N (MvPolynomial.X n)) := by rw [map_mul]
      rw [h1, h2, pderiv_mul, dehom_pderiv_X]

/-- Dehomogenisation carries the homogeneous derivation `derH v` to the affine one `derC v`. -/
lemma dehom_derH (N : ℕ) (v : Fin (N+1) → ℂ) (R : MR N) :
    dehom N (derH v R) = derC v (dehom N R) := by
  simp only [derH, derC, map_add, map_sum]
  congr 1
  · rw [map_mul, map_mul, dehom_pderiv_one, dehom_X_zero, dehom_C, mul_one]
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_mul, dehom_pderiv_one, dehom_X_one, dehom_C]

lemma dehom_derH_iterate (N : ℕ) (v : Fin (N+1) → ℂ) (n : ℕ) (R : MR N) :
    dehom N ((derH v)^[n] R) = (derC v)^[n] (dehom N R) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dehom_derH, ih]

lemma dehom_foldr {N q : ℕ} (w : Fin q → Fin (N+1) → ℂ) (t : Fin q → ℕ) :
    ∀ (L : List (Fin q)) (R : MR N),
      dehom N (L.foldr (fun m Q => (derH (w m))^[t m] Q) R)
        = L.foldr (fun m Q => (derC (w m))^[t m] Q) (dehom N R) := by
  intro L
  induction L with
  | nil => intro R; simp
  | cons m L ih =>
      intro R
      simp only [List.foldr_cons]
      rw [dehom_derH_iterate, ih]

/-- Dehomogenisation carries `applyH w t` (the `δ^t` of the cone) to `applyW w t`. -/
lemma dehom_applyH {N q : ℕ} (w : Fin q → Fin (N+1) → ℂ) (t : Fin q → ℕ) (R : MR N) :
    dehom N (applyH w t R) = applyW w t (dehom N R) := by
  unfold applyH applyW
  exact dehom_foldr w t (List.finRange q) R

lemma monomial_eq_prod {N : ℕ} (a : Fin (N+1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial a c = MvPolynomial.C c * ∏ i : Fin (N+1), MvPolynomial.X i ^ (a i) := by
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod]
  exact Finset.prod_subset (Finset.subset_univ _)
    (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

/-- Dehomogenisation inverts the homogenisation `homog D`. -/
lemma dehom_homog (N : ℕ) (D : Fin (N+1) → ℕ) (S : MvPolynomial (Fin (N+1)) ℂ) :
    dehom N (homog D S) = S := by
  conv_rhs => rw [MvPolynomial.as_sum S]
  rw [homog, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_mul, dehom_C, monomial_eq_prod]
  congr 1
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_mul, map_pow, map_pow, dehom_X_one, dehom_X_zero]
  simp

/-- Evaluating at the cone point over `y` is `dehom` followed by evaluating at `y`. -/
lemma eval_dehom (N : ℕ) (y : Fin (N+1) → ℂ) (R : MR N) :
    MvPolynomial.eval (conePt N y) R = MvPolynomial.eval y (dehom N R) := by
  rw [← MvPolynomial.aeval_eq_eval (conePt N y), ← MvPolynomial.aeval_eq_eval y]
  rw [show dehom N R = MvPolynomial.aeval (dehomVar (N:=N)) R from rfl]
  rw [MvPolynomial.comp_aeval_apply (dehomVar (N := N)) (MvPolynomial.aeval y) R]
  have hfun : (fun v => MvPolynomial.aeval y (dehomVar (N:=N) v)) = conePt N y := by
    funext v
    obtain ⟨i, b⟩ := v
    fin_cases b
    · change MvPolynomial.aeval y (dehomVar (N:=N) (i,0)) = conePt N y (i,0)
      simp [dehomVar, conePt]
    · change MvPolynomial.aeval y (dehomVar (N:=N) (i,1)) = conePt N y (i,1)
      simp [dehomVar, conePt]
  rw [hfun]

/-- The dehomogenised generators of `I_r` vanish at the cone point over `gone N`. -/
lemma eval_transl_applyH_homog_gone {N q : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ)
    (D : Fin (N + 1) → ℕ) (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (s : ℕ)
    (t : Fin q → ℕ) :
    MvPolynomial.eval (conePt N (gone N))
        (transl (ptTheta θ s) (applyH w t (homog D P))) =
      MvPolynomial.eval (ptTheta θ s) (applyW w t P) := by
  rw [(transl_basic (ptTheta θ s) (ptTheta θ s)).1 (conePt N (gone N))
        (applyH w t (homog D P))]
  rw [(transl_basic (ptTheta θ s) (ptTheta θ s)).2.1 (gone N)]
  rw [hsc_gmul_gone_right (ptTheta θ s)]
  rw [eval_dehom, dehom_applyH, dehom_homog]

/-- The neutral point `gone N = 0·γ` of `G` lies on `Z(I_r)` for every `r ≤ N+2`: every generator
`τ_{sγ} δ^t P^h` of `I_r` has `s ≤ ∑_{m<r-1} Sq m ≤ ∑_{m<N+1} Sq m` and `|t| ≤ ∑_{m<r-1} Tq m ≤
∑_{m<N+1} Tq m`, so the hypothesis `hvan` (plus `transl_basic`/`derH_basic` and
`gmul (ptTheta θ s) (gone N) = ptTheta θ s`) evaluates it to `0` at the cone point over `gone N`.
Consequently `I_r ≤ ptIdeal N (conePt N (gone N))`. -/
theorem chainIdeal_le_ptIdeal_gone {N q : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ)
    (D : Fin (N + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (Sq Tq : ℕ → ℕ) (r : ℕ) (hr : r ≤ N + 2)
    (hvan : ∀ s, s ≤ ∑ m ∈ Finset.range (N + 1), Sq m → ∀ t : Fin q → ℕ,
      ∑ k, t k ≤ ∑ m ∈ Finset.range (N + 1), Tq m →
      MvPolynomial.eval (ptTheta θ s) (applyW w t P) = 0) :
    chainIdeal w θ D P (∑ m ∈ Finset.range (r - 1), Sq m) (∑ m ∈ Finset.range (r - 1), Tq m) ≤
      ptIdeal N (conePt N (gone N)) := by
  have _hdeg : ∀ i, P.degreeOf i ≤ D i := hdeg
  have hsub : Finset.range (r - 1) ⊆ Finset.range (N + 1) := by
    rw [Finset.range_subset]
    intro x hx
    rw [Finset.mem_range]
    omega
  have hSq : ∑ m ∈ Finset.range (r - 1), Sq m ≤ ∑ m ∈ Finset.range (N + 1), Sq m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  have hTq : ∑ m ∈ Finset.range (r - 1), Tq m ≤ ∑ m ∈ Finset.range (N + 1), Tq m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  rw [chainIdeal, Ideal.span_le]
  rintro F ⟨s, t, hs, ht, rfl⟩
  simp only [SetLike.mem_coe, ptIdeal, RingHom.mem_ker]
  rw [eval_transl_applyH_homog_gone]
  exact hvan s (le_trans hs hSq) t (le_trans ht hTq)

end Work.BW

end

/- SOURCE: Submission.Work.BW.derH_basic -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `derH_basic`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

===== DESIGN_B.md (excerpt) =====
| **B3** `derH_basic` | derH_basic, subIdeal_isPrime | 2.5–4k |
`derH_basic` (Philippon 4.6–4.7, Wüstholz). If `I(G')` is a minimal prime of `J` and
`δ^t J ⊆ I(G')` for all `|t| ≤ T`, then the primary component of `J` at `I(G')` has length
`≥ C(T + ℓ, ℓ)`, `ℓ = dim W − dim (W ∩ Lie G')`. Proof: pick `u_j ∈ I(G')` (homogenised
`χ^{M_j} − 1`, and `X₀₁` if `ε = false`) and `ℓ` derivations in `W` with `δ_i u_j ≡ δ_{ij}`
mod `I(G')` (4.6: the matrix `(δ_{w_k} u_j)` is constant on `G'` of rank `ℓ`); for each `τ ≤ T`
the monomials `u^α`, `|α| = τ`, are independent over the residue field modulo
`J + I(G')^{τ+1}` (apply `δ^{α}`); sum the graded pieces of `(R/J)_{I(G')}`.
-/

namespace Work.BW

open MvPolynomial


private lemma bwLocal589_weight_single_add_sub_single {N : ℕ} {u v : Fin (N+1) × Fin 2}
    (huv : mdeg N u = mdeg N v) (m : (Fin (N+1) × Fin 2) →₀ ℕ) (hmv : m v ≠ 0) :
    Finsupp.weight (mdeg N) (Finsupp.single u 1 + (m - Finsupp.single v 1))
      = Finsupp.weight (mdeg N) m := by
  have h1 := Finsupp.weight_sub_single_add (w := mdeg N) hmv
  calc Finsupp.weight (mdeg N) (Finsupp.single u 1 + (m - Finsupp.single v 1))
      = Finsupp.weight (mdeg N) (Finsupp.single u 1) + Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := map_add _ _ _
    _ = mdeg N u + Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := by rw [Finsupp.weight_single, one_smul]
    _ = mdeg N v + Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := by rw [huv]
    _ = Finsupp.weight (mdeg N) (m - Finsupp.single v 1) + mdeg N v := add_comm _ _
    _ = Finsupp.weight (mdeg N) m := h1

private lemma bwLocal589_X_mul_pderiv_monomial {N : ℕ} (u v : Fin (N+1) × Fin 2)
    (m : (Fin (N+1) × Fin 2) →₀ ℕ) (a : ℂ) :
    (MvPolynomial.X u : MR N) * MvPolynomial.pderiv v (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (Finsupp.single u 1 + (m - Finsupp.single v 1)) (a * (m v : ℂ)) := by
  rw [MvPolynomial.pderiv_monomial, ← pow_one (MvPolynomial.X u), MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul]
  simp

private lemma bwLocal589_X_mul_pderiv_mem {N : ℕ} {u v : Fin (N+1) × Fin 2} (huv : mdeg N u = mdeg N v)
    {d : Fin (N+1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    MvPolynomial.X u * MvPolynomial.pderiv v F ∈ homPiece N d := by
  have hF' : F ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d := hF
  show MvPolynomial.X u * MvPolynomial.pderiv v F ∈
    MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
      AddMonoidAlgebra.supported_eq_span_single] at hF'
  refine Submodule.span_induction (p := fun x _ => MvPolynomial.X u * MvPolynomial.pderiv v x ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d) ?_ ?_ ?_ ?_ hF'
  · rintro x ⟨m, hm, rfl⟩
    change MvPolynomial.X u * MvPolynomial.pderiv v (MvPolynomial.monomial m 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d
    rw [bwLocal589_X_mul_pderiv_monomial]
    by_cases h : m v = 0
    · rw [h]; simp
    · rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      refine MvPolynomial.isWeightedHomogeneous_monomial (mdeg N) _ _ ?_
      rw [bwLocal589_weight_single_add_sub_single huv m h, hm]
  · simp
  · intro x y hx hy hp hq
    rw [map_add, mul_add]
    exact add_mem hp hq
  · intro a x hx hp
    rw [Derivation.map_smul, mul_smul_comm]
    exact Submodule.smul_mem _ _ hp

private lemma bwLocal589_C_mul_mem_homPiece {N : ℕ} {c : ℂ} {d : Fin (N+1) →₀ ℕ} {G : MR N}
    (hG : G ∈ homPiece N d) : MvPolynomial.C c * G ∈ homPiece N d := by
  rw [MvPolynomial.C_mul']
  exact Submodule.smul_mem _ _ hG

private lemma bwLocal589_derH_mem_homPiece {N : ℕ} (w : Fin (N+1) → ℂ) {d : Fin (N+1) →₀ ℕ} {F : MR N}
    (hF : F ∈ homPiece N d) : derH w F ∈ homPiece N d := by
  rw [derH]
  refine add_mem ?_ ?_
  · rw [mul_assoc]
    exact bwLocal589_C_mul_mem_homPiece (bwLocal589_X_mul_pderiv_mem (by rfl : mdeg N (0,0) = mdeg N (0,1)) hF)
  · refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact bwLocal589_C_mul_mem_homPiece (bwLocal589_X_mul_pderiv_mem (by rfl : mdeg N (i.succ,1) = mdeg N (i.succ,1)) hF)

private lemma bwLocal589_iterate_mem {α : Type*} {S : Set α} {f : α → α} (hf : ∀ x ∈ S, f x ∈ S) :
    ∀ (n : ℕ) (x : α), x ∈ S → (f^[n]) x ∈ S := by
  intro n
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf _ (ih x hx)

private lemma bwLocal589_foldr_mem {ι α : Type*} (L : List ι) (f : ι → α → α) (S : Set α)
    (hf : ∀ i ∈ L, ∀ x ∈ S, f i x ∈ S) (x : α) (hx : x ∈ S) :
    L.foldr (fun i Q => f i Q) x ∈ S := by
  induction L with
  | nil => simpa using hx
  | cons a L ih =>
    simp only [List.foldr_cons]
    exact hf a List.mem_cons_self _ (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private lemma bwLocal589_applyH_mem {N q : ℕ} (w : Fin q → Fin (N+1) → ℂ) (t : Fin q → ℕ)
    {d : Fin (N+1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    applyH w t F ∈ homPiece N d := by
  rw [applyH]
  refine bwLocal589_foldr_mem (List.finRange q) (fun m Q => (derH (w m))^[t m] Q) (homPiece N d) ?_ F hF
  intro m _ x hx
  exact bwLocal589_iterate_mem (f := derH (w m)) (fun y hy => bwLocal589_derH_mem_homPiece (w m) hy) (t m) x hx

private lemma bwLocal589_iterate_transl {N : ℕ} (g w : Fin (N+1) → ℂ) (n : ℕ) (F : MR N) :
    transl g (((derH w)^[n]) F) = ((derH w)^[n]) (transl g F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derH_transl, ih]

private lemma bwLocal589_foldr_transl {N : ℕ} {ι : Type*} (L : List ι) (f : ι → MR N → MR N)
    (g : Fin (N+1) → ℂ)
    (hf : ∀ i ∈ L, ∀ Q, transl g (f i Q) = f i (transl g Q)) (F : MR N) :
    transl g (L.foldr (fun i Q => f i Q) F) = L.foldr (fun i Q => f i Q) (transl g F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldr_cons]
    rw [hf a List.mem_cons_self]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

private lemma bwLocal589_applyH_transl {N q : ℕ} (w : Fin q → Fin (N+1) → ℂ) (g : Fin (N+1) → ℂ)
    (t : Fin q → ℕ) (F : MR N) :
    transl g (applyH w t F) = applyH w t (transl g F) := by
  rw [applyH, applyH]
  exact bwLocal589_foldr_transl (List.finRange q) (fun m Q => (derH (w m))^[t m] Q) g
    (fun m _ Q => bwLocal589_iterate_transl g (w m) (t m) Q) F

private lemma bwLocal589_iterate_comm_right {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) :
    ∀ (n : ℕ) (x : α), f ((g^[n]) x) = (g^[n]) (f x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', h, ih, Function.iterate_succ_apply']

private lemma bwLocal589_iterate_comm {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) (m n : ℕ) (x : α) :
    (f^[m]) ((g^[n]) x) = (g^[n]) ((f^[m]) x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, bwLocal589_iterate_comm_right h n]

private lemma bwLocal589_applyH_add {N q : ℕ} (w : Fin q → Fin (N+1) → ℂ) (t t' : Fin q → ℕ) (F : MR N) :
    applyH w t (applyH w t' F) = applyH w (t + t') F := by
  rw [applyH, applyH, applyH]
  exact foldr_two (List.finRange q) (fun i n => (derH (w i))^[n])
    (fun i n n' => Function.iterate_add (derH (w i)) n n')
    (fun i j n n' x => bwLocal589_iterate_comm (fun y => derH_comm (w i) (w j) y) n n' x)
    t t' F

/-- B1b (Philippon 4.1–4.3 for `G_a × G_m^N`). The homogeneous invariant derivations preserve
multidegree, commute (so `δ^t δ^{t'} = δ^{t+t'}`) and commute with translations; homogenisation
to multidegree `D` intertwines `derH` with the affine `derC`, so `δ^t P^h` dehomogenises to
`applyW w t P`. Proof: `derH w (homog D Q) = homog D (derC w Q)` on the monomial basis, then
induction along `List.finRange`. Size 1.5–2.5k. -/
theorem derH_basic {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) :
    (∀ (t : Fin q → ℕ) (d : Fin (N + 1) →₀ ℕ) (F : MR N),
      F ∈ homPiece N d → applyH w t F ∈ homPiece N d) ∧
    (∀ (t t' : Fin q → ℕ) (F : MR N), applyH w t (applyH w t' F) = applyH w (t + t') F) ∧
    (∀ (g : Fin (N + 1) → ℂ) (t : Fin q → ℕ) (F : MR N),
      transl g (applyH w t F) = applyH w t (transl g F)) ∧
    (∀ (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ), (∀ i, P.degreeOf i ≤ D i) →
      homog D P ∈ homPiece N (fsD D) ∧ (P ≠ 0 → homog D P ≠ 0) ∧
      ∀ (t : Fin q → ℕ) (y : Fin (N + 1) → ℂ),
        MvPolynomial.eval (conePt N y) (applyH w t (homog D P)) =
          MvPolynomial.eval y (applyW w t P)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t d F hF
    exact bwLocal589_applyH_mem w t hF
  · intro t t' F
    exact bwLocal589_applyH_add w t t' F
  · intro g t F
    exact bwLocal589_applyH_transl w g t F
  · intro D P h
    refine ⟨(homog_basic D P h).1, (homog_basic D P h).2.1, ?_⟩
    intro t y
    rw [eval_dehom, dehom_applyH, dehom_homog]

end Work.BW

end

/- SOURCE: Submission.Work.BW.moduleFinite_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The multihomogeneous piece `homPiece N d` is finite-dimensional: it is contained in the
(total-)homogeneous piece of degree `∑ i, d i`, which is spanned by finitely many monomials. -/
theorem moduleFinite_homPiece (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    Module.Finite ℂ ↥(Work.BW.homPiece N d) := by
  rw [Module.Finite.iff_fg]
  refine Submodule.FG.of_le
    (MvPolynomial.homogeneousSubmodule_fg (Fin (N + 1) × Fin 2) ℂ (∑ i, d i)) ?_
  intro p hp
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous]
  intro a ha
  have hkey : (Finsupp.degree a : ℕ) = ∑ i, Finsupp.weight (mdeg N) a i := by
    have h : (Finsupp.degree (Finsupp.weight (mdeg N) a) : ℕ) = ∑ v, a v := by
      rw [Finsupp.weight_eq_sum, map_sum]
      simp [mdeg, Finsupp.degree_single]
    rw [Finsupp.degree_eq_sum (f := a),
      (Finsupp.degree_eq_sum (f := Finsupp.weight (mdeg N) a)).symm, h]
  have hwa : Finsupp.weight (mdeg N) a = d := hp ha
  have h1 : Finsupp.weight (1 : Fin (N + 1) × Fin 2 → ℕ) a = Finsupp.degree a := by
    simp only [Finsupp.weight, Finsupp.degree_eq_weight_one]; rfl
  rw [h1, hkey, hwa]

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_cut_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-! ## Auxiliary material for `Work.BW.rayHilb_cut`

Multiplication by a multihomogeneous element `Q` of multidegree `k • D` and the multigraded
component computation that underlies the exact sequence
`0 → (R/I)_{tD} →·Q (R/I)_{(t+k)D} → (R/(I,Q))_{(t+k)D} → 0`.
-/

/-- For `Q` multihomogeneous of multidegree `q`, the multidegree-`(e + q)` component of a product
`r * Q` is the multidegree-`e` component of `r`, times `Q`. (The relevant weight is `mdeg N`: both
variables of the `i`-th factor of `(P¹)^{N+1}` have weight `eᵢ`.) -/
theorem mul_whc_cut {N : ℕ} (Q : MR N) {q : Fin (N + 1) →₀ ℕ} (hQ : Q ∈ homPiece N q)
    (r : MR N) (e : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.weightedHomogeneousComponent (mdeg N) (e + q) (r * Q) =
      MvPolynomial.weightedHomogeneousComponent (mdeg N) e r * Q := by
  have hQh : MvPolynomial.IsWeightedHomogeneous (mdeg N) Q q := by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hQ; exact hQ
  have hfin : (Function.support
      (fun m => MvPolynomial.weightedHomogeneousComponent (mdeg N) m r)).Finite :=
    MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) r
  have hsum : (∑ m ∈ Set.Finite.toFinset hfin,
      MvPolynomial.weightedHomogeneousComponent (mdeg N) m r) = r := by
    rw [← finsum_eq_sum _ hfin]
    exact MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) r
  have hW : ∀ m, MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) m r) m :=
    fun m => (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ (mdeg N) m _).mp
      (MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) r m)
  conv_lhs => rw [← hsum]
  rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single e]
  · exact MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same ((hW e).mul hQh)
  · intro b _ hne
    apply MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne (e + q)
    · exact (hW b).mul hQh
    · intro h; exact hne (add_right_cancel h).symm
  · intro he
    have he' : e ∉ Function.support
        (fun m => MvPolynomial.weightedHomogeneousComponent (mdeg N) m r) := by
      simpa [Set.Finite.mem_toFinset] using he
    simp only [Function.mem_support, not_not] at he'
    rw [he', zero_mul, map_zero]

/-- Multiplication by `Q ∈ homPiece N (k • D)` as a `ℂ`-linear map
`(R)_{tD} → (R)_{(t+k)D}` (multiplication by a multihomogeneous element raises the multidegree by
`k • D`). -/
noncomputable def mulQ {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (k : ℕ) (Q : MR N)
    (hQ : Q ∈ homPiece N (k • D)) (t : ℕ) :
    ↥(homPiece N (t • D)) →ₗ[ℂ] ↥(homPiece N ((t + k) • D)) where
  toFun x := ⟨Q * x.1, by
    have hQ' : Q ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (k • D) := hQ
    have hx : x.1 ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (t • D) := x.2
    have hmem := (MvPolynomial.weightedHomogeneousSubmodule_mul (mdeg N) (k • D) (t • D))
      (Submodule.mul_mem_mul hQ' hx)
    rwa [add_comm (k • D) (t • D), ← add_smul] at hmem⟩
  map_add' x y := by
    ext
    simp [mul_add]
  map_smul' c x := by
    ext
    simp

@[simp]
theorem mulQ_apply {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (k : ℕ) (Q : MR N)
    (hQ : Q ∈ homPiece N (k • D)) (t : ℕ) (x : ↥(homPiece N (t • D))) :
    ((mulQ D k Q hQ t x : ↥(homPiece N ((t + k) • D))) : MR N) = Q * x.1 := rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_cut -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MvPolynomial

/-- Dimension count for the "cut" sequence. If `K ≤ B` is the preimage under `f : B →ₗ A` of a
subspace `S ≤ A`, then cutting `A` by `S` and then by the image of `f` accounts for the whole of
`A ⧸ S`, the loss being exactly the quotient `B ⧸ K`:

`dim (A ⧸ S) = dim (A ⧸ (S ⊔ f.range)) + dim (B ⧸ K)`.

(Equivalently, `f` induces an isomorphism `B ⧸ K ≅ (S ⊔ f.range) ⧸ S`, and the third isomorphism
theorem identifies `(A ⧸ S) ⧸ ((S ⊔ f.range) ⧸ S)` with `A ⧸ (S ⊔ f.range)`.) -/
private theorem bwLocal592_finrank_quot_comap {𝕜 : Type*} [Field 𝕜] {A : Type*} [AddCommGroup A]
    [Module 𝕜 A] [FiniteDimensional 𝕜 A] {B : Type*} [AddCommGroup B] [Module 𝕜 B]
    [FiniteDimensional 𝕜 B] (f : B →ₗ[𝕜] A) (S : Submodule 𝕜 A) (K : Submodule 𝕜 B)
    (hK : Submodule.comap f S = K) :
    Module.finrank 𝕜 (A ⧸ S) =
      Module.finrank 𝕜 (A ⧸ (S ⊔ LinearMap.range f)) + Module.finrank 𝕜 (B ⧸ K) := by
  have hker : (S.mkQ.comp f).ker = K := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hK]
  have hrange : (S.mkQ.comp f).range = Submodule.map S.mkQ (LinearMap.range f) :=
    LinearMap.range_comp f S.mkQ
  have h1 : Module.finrank 𝕜 ((S.mkQ.comp f).range) + Module.finrank 𝕜 K
      = Module.finrank 𝕜 B := by
    rw [← hker]; exact LinearMap.finrank_range_add_finrank_ker _
  have h2 : Module.finrank 𝕜 (B ⧸ K) + Module.finrank 𝕜 K = Module.finrank 𝕜 B :=
    Submodule.finrank_quotient_add_finrank K
  have hm : Module.finrank 𝕜 (Submodule.map S.mkQ (LinearMap.range f))
      = Module.finrank 𝕜 (B ⧸ K) := by
    rw [← hrange]; omega
  have h4 : Module.finrank 𝕜 ((A ⧸ S) ⧸ Submodule.map S.mkQ (LinearMap.range f))
      + Module.finrank 𝕜 (Submodule.map S.mkQ (LinearMap.range f))
      = Module.finrank 𝕜 (A ⧸ S) := Submodule.finrank_quotient_add_finrank _
  have h5 : Module.finrank 𝕜 ((A ⧸ S) ⧸ Submodule.map S.mkQ (LinearMap.range f))
      = Module.finrank 𝕜 (A ⧸ (S ⊔ LinearMap.range f)) :=
    (Submodule.quotientQuotientEquivQuotientSup S (LinearMap.range f)).finrank_eq
  rw [h5, hm] at h4
  omega

/-- Philippon 3.1 along the ray `D`. If `I` is multihomogeneous and `Q` is a multihomogeneous
element of multidegree `k • D` (`k ≥ 1`) which is a non-zerodivisor modulo `I`, then
`(R/I)_{tD} →·Q (R/I)_{(t+k)D} → (R/(I,Q))_{(t+k)D} → 0` is exact, so the ray Hilbert functions
satisfy `rayHilb I (t+k) = rayHilb (I ⊔ (Q)) (t+k) + rayHilb I t` for every `t`.

Notes for the prover.
* You will need `Module.Finite ℂ ↥(homPiece N m)` for the `finrank` lemmas
  (`Submodule.finrank_quotient_add_finrank`, `Submodule.finrank_sup_add_finrank_inf_eq`); this is
  provable locally (as a `haveI`) e.g. by reducing to total degree: `homPiece N m ≤` the total-degree
  piece of degree `∑ i, (m • D) i`, which is finitely generated
  (`MvPolynomial.homogeneousSubmodule_fg`), or from
  `MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported`, `MvPolynomial.basisRestrictSupport`
  and the finiteness of `{m | Finsupp.weight (mdeg N) m = d}` (the constraint forces `m v ≤ d v.1`).
* Suggested module-theoretic identity to prove first, for `m := t + k`:
  `(I ⊔ Ideal.span {Q}) ⊓ homPiece N (m • D) = (I ⊓ homPiece N (m • D)) ⊔ (homPiece N ((m - k) • D)).map (LinearMap.mulLeft ℂ Q)`.
  The `⊆` inclusion uses `MultiHom N I` together with `weightedHomogeneousComponent` (write
  `y = i + q * Q` and project to multidegree `m • D`; the component of `q * Q` at `m • D` is the
  component of `q` at `(m-k) • D` times `Q`, all other components vanishing because `Q` is
  homogeneous of multidegree `k • D`).
* The `finrank` count then follows since `x ↦ Q * x` is injective (from `hreg`) and maps
  `I ⊓ homPiece N ((m-k) • D)` onto `(I ⊓ homPiece N (m • D)) ⊓ (homPiece N ((m-k) • D)).map (mulLeft Q)`.
  (`(m - k) • D = t • D` because `hk : 1 ≤ k`.) -/
theorem rayHilb_cut {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (k : ℕ) (hk : 1 ≤ k) (I : Ideal (MR N))
    (hI : MultiHom N I) (Q : MR N) (hQ : Q ∈ homPiece N (k • D))
    (hreg : ∀ f, Q * f ∈ I → f ∈ I) (t : ℕ) :
    rayHilb N D I (t + k) = rayHilb N D (I ⊔ Ideal.span {Q}) (t + k) + rayHilb N D I t := by
  -- `A` and `B` are the two graded pieces meeting in the "cut" exact sequence;
  -- `S`, `K` are the degree-`(t+k)D` and degree-`tD` parts of `I`.
  let A := homPiece N ((t + k) • D)
  let B := homPiece N (t • D)
  let S : Submodule ℂ A := Submodule.comap A.subtype (I.restrictScalars ℂ)
  let K : Submodule ℂ B := Submodule.comap B.subtype (I.restrictScalars ℂ)
  haveI hAfin : FiniteDimensional ℂ A := moduleFinite_homPiece N ((t + k) • D)
  haveI hBfin : FiniteDimensional ℂ B := moduleFinite_homPiece N (t • D)
  have memS : ∀ x : A, x ∈ S ↔ (x : MR N) ∈ I := by
    intro x; simp only [S, Submodule.mem_comap]; exact Iff.rfl
  have memK : ∀ x : B, x ∈ K ↔ (x : MR N) ∈ I := by
    intro x; simp only [K, Submodule.mem_comap]; exact Iff.rfl
  -- Multiplication by `Q` is injective modulo `I`: its kernel is `K`.
  have hcomap : Submodule.comap (mulQ D k Q hQ t) S = K := by
    ext x
    rw [Submodule.mem_comap, memS (mulQ D k Q hQ t x), memK x, mulQ_apply]
    exact ⟨fun h => hreg x.1 h, fun h => Ideal.mul_mem_left I Q h⟩
  -- The degree-`(t+k)D` part of `(I, Q)` is the part of `I` together with `Q · (tD)`.
  have hcut : S ⊔ (mulQ D k Q hQ t).range
      = Submodule.comap A.subtype ((I ⊔ Ideal.span {Q}).restrictScalars ℂ) := by
    apply le_antisymm
    · rw [sup_le_iff]
      constructor
      · intro y hy
        rw [Submodule.mem_comap] at hy ⊢
        exact Ideal.mem_sup_left hy
      · rintro y ⟨x, rfl⟩
        rw [Submodule.mem_comap]
        show (mulQ D k Q hQ t x : MR N) ∈ I ⊔ Ideal.span {Q}
        rw [mulQ_apply]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩)
    · intro y hy
      rw [Submodule.mem_comap] at hy
      have hy' : (y : MR N) ∈ I ⊔ Ideal.span {Q} := hy
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy'
      rw [Ideal.mem_span_singleton, dvd_def] at hb
      obtain ⟨c, hc⟩ := hb
      have hy2 : (y : MR N) = a + Q * c := by rw [← hab, hc]
      have hycomp : weightedHomogeneousComponent (mdeg N) ((t + k) • D) (y : MR N)
          = (y : MR N) := by
        have := (mem_weightedHomogeneousSubmodule ℂ (mdeg N) ((t + k) • D) (y : MR N)).mp y.2
        exact IsWeightedHomogeneous.weightedHomogeneousComponent_same this
      have hcomp : weightedHomogeneousComponent (mdeg N) ((t + k) • D) (a + Q * c)
          = weightedHomogeneousComponent (mdeg N) ((t + k) • D) a
            + weightedHomogeneousComponent (mdeg N) (t • D) c * Q := by
        rw [map_add]
        congr 1
        rw [add_smul, mul_comm Q c, mul_whc_cut Q hQ c (t • D)]
      have key : (y : MR N) = weightedHomogeneousComponent (mdeg N) ((t + k) • D) a
          + weightedHomogeneousComponent (mdeg N) (t • D) c * Q := by
        rw [← hycomp, hy2, hcomp]
      have ha_mem : weightedHomogeneousComponent (mdeg N) ((t + k) • D) a ∈ I :=
        hI a ha ((t + k) • D)
      have hc_mem : weightedHomogeneousComponent (mdeg N) (t • D) c ∈ homPiece N (t • D) :=
        weightedHomogeneousComponent_mem (mdeg N) c (t • D)
      have hca_mem : weightedHomogeneousComponent (mdeg N) ((t + k) • D) a ∈ A :=
        weightedHomogeneousComponent_mem (mdeg N) a ((t + k) • D)
      refine Submodule.mem_sup.mpr
        ⟨⟨weightedHomogeneousComponent (mdeg N) ((t + k) • D) a, hca_mem⟩, (memS _).mpr ha_mem,
         mulQ D k Q hQ t ⟨weightedHomogeneousComponent (mdeg N) (t • D) c, hc_mem⟩,
         ⟨⟨_, hc_mem⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      rw [key]
      simp only [Submodule.coe_add, mulQ_apply]
      rw [mul_comm Q]
  -- The dimension count: `dim (A/S) = dim (A/(S + Q·B)) + dim (B/K)`.
  have hkey := bwLocal592_finrank_quot_comap (mulQ D k Q hQ t) S K hcomap
  rw [hcut] at hkey
  exact hkey

end Work.BW

end

/- SOURCE: Submission.Work.BW.poly_shift_natDegree -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- The first difference of a polynomial over `ℚ` along the shift `X ↦ X - k` (`k ≥ 1`): for
`P = ∑ aᵢ X^i` the leading terms cancel, `P - P(X-k) = aᵣ (Xʳ - (X-k)ʳ) + (lower) = aᵣ r k X^{r-1} + …`,
so the `natDegree` drops by exactly one (with the convention `0 - 1 = 0` in `ℕ`, which is correct
here because `natDegree P = 0` makes `P` a constant and `P - P(X-k) = 0`).

Equivalently: `(P - P.comp (X - C k)).natDegree = P.natDegree - 1`. Suggested proof: from
`Polynomial.eq_C_of_natDegree_eq_zero` in the degree-`0` case, and for `r = P.natDegree ≥ 1`
write `P = C a * X^r + R` with `natDegree R < r`, then use `coeff` computations /
`Polynomial.natDegree_sub_lt_of_natDegree_eq`, together with
`(X - C k)^r = ∑_{i ≤ r} C(r,i) (-k)^{r-i} X^i` (`add_pow`) to see that the coefficient of
`X^{r-1}` in `P - P(X-k)` is `a r k ≠ 0`. -/
theorem poly_shift_natDegree (P : Polynomial ℚ) (k : ℕ) (hk : 1 ≤ k) :
    (P - P.comp (Polynomial.X - Polynomial.C (k : ℚ))).natDegree = P.natDegree - 1 := by
  set q : Polynomial ℚ := Polynomial.X - Polynomial.C (k : ℚ) with hqdef
  have hq : q = Polynomial.X + Polynomial.C (-(k : ℚ)) := by
    rw [hqdef, sub_eq_add_neg, map_neg]
  -- `P.comp q` is the Taylor shift of `P` by `-(k : ℚ)`, so `taylor_coeff` computes its
  -- coefficients as evaluations of Hasse derivatives.
  have hcomp : P.comp q = taylor (-(k : ℚ)) P := by rw [hq, taylor_apply]
  have hcoeff : ∀ m, (P.comp q).coeff m = (hasseDeriv m P).eval (-(k : ℚ)) := by
    intro m; rw [hcomp, taylor_coeff]
  rcases Nat.eq_zero_or_pos P.natDegree with hr | hr
  · -- degree `0`: `P` is constant, so the difference is `0`.
    have hP : P = Polynomial.C (P.coeff 0) := eq_C_of_natDegree_eq_zero hr
    rw [hP]
    simp
  · have hr1 : 1 ≤ P.natDegree := hr
    -- Upper bound: all coefficients of degree `≥ P.natDegree` vanish in the difference.
    have hle : (P - P.comp q).natDegree ≤ P.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hNd : P.natDegree ≤ N := by omega
      rw [coeff_sub, hcoeff N]
      rcases lt_or_eq_of_le hNd with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt, hasseDeriv_eq_zero_of_lt_natDegree P N hlt]
        simp
      · subst heq
        rw [hasseDeriv_natDegree_eq_C, coeff_natDegree, eval_C, sub_self]
    refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
    -- The Hasse derivative of order `P.natDegree - 1` has degree `≤ 1`, so its evaluation
    -- is controlled by its two lowest coefficients.
    have heval : (hasseDeriv (P.natDegree - 1) P).eval (-(k:ℚ))
        = P.coeff (P.natDegree - 1) + (P.natDegree : ℚ) * P.coeff P.natDegree * (-(k:ℚ)) := by
      have hnd : (hasseDeriv (P.natDegree - 1) P).natDegree < 2 := by
        have := natDegree_hasseDeriv_le P (P.natDegree - 1); omega
      rw [eval_eq_sum_range' hnd]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [show (hasseDeriv (P.natDegree - 1) P).coeff 0 = P.coeff (P.natDegree - 1) from by
            rw [hasseDeriv_coeff]; simp,
          show (hasseDeriv (P.natDegree - 1) P).coeff 1 = (P.natDegree : ℚ) * P.coeff P.natDegree from by
            rw [hasseDeriv_coeff]
            have h1 : 1 + (P.natDegree - 1) = P.natDegree := by omega
            rw [h1]
            have h2 : Nat.choose P.natDegree (P.natDegree - 1) = P.natDegree := by
              have := Nat.choose_succ_self_right (P.natDegree - 1)
              rwa [Nat.sub_add_cancel hr1] at this
            rw [h2]]
      ring
    -- The coefficient of `X^{P.natDegree - 1}` is exactly `P.natDegree * k * (leading coeff)`.
    have hval : (P - P.comp q).coeff (P.natDegree - 1)
        = (P.natDegree : ℚ) * (k:ℚ) * P.coeff P.natDegree := by
      rw [coeff_sub, hcoeff (P.natDegree - 1), heval]
      ring
    rw [hval]
    have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hr0 : (P.natDegree : ℚ) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
    have hlk : P.coeff P.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hr)
    exact mul_ne_zero (mul_ne_zero hr0 hk0) hlk

end Work.BW

end
