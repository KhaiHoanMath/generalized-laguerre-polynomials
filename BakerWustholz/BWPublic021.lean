/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic020
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.circuit_hmin_subfamily -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 16000000 in
theorem circuit_hmin_subfamily {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V] (x : V)
    (g : Fin n → V)
    (hg : LinearIndependent ℚ g)
    (hx : ∀ b : Fin n, x ∉ Submodule.span ℚ (Set.range (fun b' : {b' : Fin n // (b' : Fin n) ≠ b} => g b'))) :
    ∀ a : Fin (n + 1),
      LinearIndependent ℚ (fun j : {j : Fin (n + 1) // j ≠ a} =>
        (@Fin.cons n (fun _ => V) x g) (j : Fin (n + 1))) := by
  intro a
  induction a using Fin.cases with
  | zero =>
      have hf : Function.Injective (fun j : {j : Fin (n + 1) // j ≠ 0} => Fin.pred j.1 j.2) := by
        intro j j' h
        have h2 : (Fin.pred j.1 j.2).succ = (Fin.pred j'.1 j'.2).succ := congrArg Fin.succ h
        rw [Fin.succ_pred j.1 j.2, Fin.succ_pred j'.1 j'.2] at h2
        exact Subtype.ext h2
      have hcomp : LinearIndependent ℚ (fun j : {j : Fin (n + 1) // j ≠ 0} => g (Fin.pred j.1 j.2)) :=
        hg.comp (fun j : {j : Fin (n + 1) // j ≠ 0} => Fin.pred j.1 j.2) hf
      have hfun : (fun j : {j : Fin (n + 1) // j ≠ 0} => g (Fin.pred j.1 j.2)) =
          (fun j : {j : Fin (n + 1) // j ≠ 0} => (@Fin.cons n (fun _ => V) x g) j.1) := by
        funext j
        conv_rhs => rw [← Fin.succ_pred j.1 j.2]
        rw [Fin.cons_succ]
      rw [← hfun]
      exact hcomp
  | succ k =>
      have hk : LinearIndependent ℚ (fun i : {i : Fin n // i ≠ k} => g i.1) :=
        hg.comp Subtype.val Subtype.val_injective
      have hx' : x ∉ Submodule.span ℚ (Set.range (fun i : {i : Fin n // i ≠ k} => g i.1)) := hx k
      have hp : LinearIndependent ℚ (fun o : Option {i : Fin n // i ≠ k} =>
          Option.casesOn' o x (fun i => g i.1)) :=
        linearIndependent_option'.2 ⟨hk, hx'⟩
      let f : {j : Fin (n + 1) // j ≠ k.succ} → Option {i : Fin n // i ≠ k} := fun j =>
        if h : j.1 = 0 then none
        else some ⟨Fin.pred j.1 h, fun hh => j.2 (by rw [← Fin.succ_pred j.1 h, hh])⟩
      have hf : Function.Injective f := by
        intro j j' hjj
        by_cases hj : j.1 = 0
        · by_cases hj' : j'.1 = 0
          · exact Subtype.ext (by rw [hj, hj'])
          · exfalso
            have h2 : f j = f j' := hjj
            simp only [f, dif_pos hj, dif_neg hj'] at h2
            exact nomatch h2
        · by_cases hj' : j'.1 = 0
          · exfalso
            have h2 : f j = f j' := hjj
            simp only [f, dif_neg hj, dif_pos hj'] at h2
            exact nomatch h2
          · have hval : Fin.pred j.1 hj = Fin.pred j'.1 hj' := by
              have h2 : f j = f j' := hjj
              simp only [f, dif_neg hj, dif_neg hj'] at h2
              exact congrArg Subtype.val (Option.some.inj h2)
            exact Subtype.ext (by
              have h3 := congrArg Fin.succ hval
              rwa [Fin.succ_pred j.1 hj, Fin.succ_pred j'.1 hj'] at h3)
      have hcomp : LinearIndependent ℚ (fun j : {j : Fin (n + 1) // j ≠ k.succ} =>
          Option.casesOn' (f j) x (fun i => g i.1)) :=
        hp.comp f hf
      have hfun : (fun j : {j : Fin (n + 1) // j ≠ k.succ} =>
            Option.casesOn' (f j) x (fun i => g i.1)) =
          (fun j : {j : Fin (n + 1) // j ≠ k.succ} => (@Fin.cons n (fun _ => V) x g) j.1) := by
        funext j
        by_cases hj : j.1 = 0
        · simp only [f, dif_pos hj, Option.casesOn'_none]
          rw [hj, Fin.cons_zero]
        · simp only [f, dif_neg hj, Option.casesOn'_some]
          conv_rhs => rw [← Fin.succ_pred j.1 hj]
          rw [Fin.cons_succ]
      rw [← hfun]
      exact hcomp

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_short_second_element_fixed -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `exists_short_second_element_fixed` (Baker--Wüstholz, second short element)

Given a minimal ℚ-dependence `ℓ : Fin m → ℂ` of the logarithms of the `α i` (`hdep`, `hmin`),
a generator `r` of the kernel of `θ` on the relation lattice `Γ = GammaSub α hα` (`hr`), a
Waldschmidt-size bound on `r` (`hrb`), and the existence of some `y ∈ Γ` with `θ y ≠ 0`
(`hrank2`, so `Γ / ℤr` is nontrivial), the theorem produces a *second* element `u ∈ Γ`,
`θ u ≠ 0`, whose weighted norm together with that of `r` is below the full Waldschmidt bound
`(9 m d³)^m ∏ᵢ hmod (α i) (ℓ i) / 2`.

Proof architecture (see the body for details):

* `hrank2` gives `y₀` with `θ y₀ ≠ 0`, hence `2πi ∈ span_ℚ (range ℓ)` after dividing by the
  rational coordinate `q₀` of `y₀` (`muRelC_iff_exists_rat`).
* Take a `card`-minimal `κ ⊆ Fin m` with `2πi ∈ span_ℚ (ℓ '' κ)`.  Minimality gives that
  `(ℓ i)_{i ∈ κ}` is ℚ-linearly independent and that `2πi` is not in the span of the
  `ℓ i`, `i ∈ κ \ {j}`; `κ ≠ univ` gives `κ.card ≤ m - 1`.
* Apply Waldschmidt's relation bound to the family `(1, α i)_{i ∈ κ}` with logarithms
  `(2πi, ℓ i)`: `hdepf` (the `2πi` is dependent) and `hminf`
  (`circuit_hmin_subfamily`) are exactly its hypotheses.
* The resulting integer relation `t'` has `t' 0 ≠ 0` (`ht'0`), and after transporting it to
  `Fin m` (supported on `κ`) it becomes `u ∈ Γ` with `θ u = -(t' 0) · 2πi ≠ 0`; the
  coordinate bound of Waldschmidt gives the weighted-norm bound, and
  `F_bound_of_waldschmidt_sub_fixed` turns it into the pair bound, using the given bound on
  `r` (`hrb`) and `hker`/`hr` only through the final `linarith`.

The Kronecker/Waldschmidt input is taken from the self-contained copies in namespace
`Work.BW.es2` (modules `Submission/Work/BW/es2/*`).  These are frozen, verbatim copies of the
corresponding results in `Submission/Work/BW/` with identical statements, kept under the
`Work.BW.es2` namespace so that this file does not depend on the concurrently edited originals
(the axioms used are unchanged: `propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Work.BW

open Complex

private lemma bwLocal982_twoPiI_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero

private lemma bwLocal982_hmod_nonneg_aux {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) :
    0 ≤ hmod β ℓ := by
  have hd : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) := by positivity
  rw [hmod]
  exact le_trans hd (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma bwLocal982_hmod_one_twoPiI {K : Type*} [Field K] [NumberField K] :
    hmod (1 : K) (2 * (Real.pi : ℂ) * Complex.I) ≤ 2 * Real.pi / (Module.finrank ℚ K : ℝ) := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  rw [hmod, Height.logHeight₁_one, zero_div, hnorm]
  refine max_le (by positivity) (max_le le_rfl ?_)
  rw [div_le_div_iff_of_pos_right hd]
  linarith [Real.pi_gt_three]

private lemma bwLocal982_cons_not_linearIndependent {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : V) (g : Fin n → V) (hx : x ∈ Submodule.span ℚ (Set.range g)) (hx0 : x ≠ 0) :
    ¬ LinearIndependent ℚ (@Fin.cons n (fun _ => V) x g) := by
  intro h
  exact (linearIndependent_finCons.mp h).2 hx

theorem exists_short_second_element_fixed {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    (r : Fin m → ℤ) (hker : r ∈ GammaSub α hα)
    (hr : ∀ y : Fin m → ℤ, y ∈ GammaSub α hα → thetaC ℓ y = 0 → ∃ a : ℤ, y = a • r)
    (hrb : wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m *
        (∏ i, hmod (α i) (ℓ i)) / (9 * (Module.finrank ℚ K : ℝ) ^ 2))
    (hrank2 : ∃ y : Fin m → ℤ, y ∈ GammaSub α hα ∧ thetaC ℓ y ≠ 0) :
    ∃ u : Fin m → ℤ, u ∈ GammaSub α hα ∧ thetaC ℓ u ≠ 0 ∧
      wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) u +
      wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
        (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m *
          (∏ i, hmod (α i) (ℓ i)) / 2 := by
  classical
  set twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I with htwoPiI
  have h2ne : twoPiI ≠ 0 := by rw [htwoPiI]; exact bwLocal982_twoPiI_ne_zero
  have hexp2 : Complex.exp twoPiI = 1 := by rw [htwoPiI]; exact Complex.exp_two_pi_mul_I
  by_cases hm : 2 ≤ m
  · obtain ⟨y₀, hy₀Γ, hy₀θ⟩ := hrank2
    obtain ⟨q₀, hq₀⟩ := (muRelC_iff_exists_rat φ α ℓ hℓ y₀).mp hy₀Γ
    have hq₀ne : q₀ ≠ 0 := by
      rintro rfl
      simp only [Rat.cast_zero, zero_mul] at hq₀
      exact hy₀θ hq₀
    have hq₀C : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq₀ne
    have hspan2 : twoPiI ∈ Submodule.span ℚ (Set.range ℓ) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => (y₀ i : ℚ) / q₀, ?_⟩
      have hsum : ∑ i, ((y₀ i : ℚ) / q₀) • ℓ i
          = ((q₀ : ℂ))⁻¹ * ∑ i, (y₀ i : ℂ) * ℓ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]
        change (((y₀ i : ℚ) / q₀ : ℚ) : ℂ) * ℓ i = (q₀ : ℂ)⁻¹ * ((y₀ i : ℂ) * ℓ i)
        rw [Rat.cast_div, Rat.cast_intCast]
        ring
      rw [hsum, ← thetaC, hq₀]
      rw [htwoPiI]
      field_simp
    set S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powerset.filter
      (fun s => twoPiI ∈ Submodule.span ℚ (ℓ '' (↑s : Set (Fin m)))) with hS
    have hSne : S.Nonempty := by
      refine ⟨Finset.univ, ?_⟩
      rw [hS, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.Subset.refl _, ?_⟩
      rw [show (ℓ '' (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))) = Set.range ℓ from by
        ext x; simp]
      exact hspan2
    obtain ⟨κ, hκS, hκmin⟩ := Finset.exists_min_image S Finset.card hSne
    rw [hS, Finset.mem_filter, Finset.mem_powerset] at hκS
    obtain ⟨hκsub, hκspan⟩ := hκS
    have hκne : κ.Nonempty := by
      rcases Finset.eq_empty_or_nonempty κ with h | h
      · exfalso
        rw [h] at hκspan
        have hz : twoPiI = 0 := by simpa using hκspan
        exact h2ne hz
      · exact h
    have hκLI : LinearIndependent ℚ (fun i : {i // i ∈ κ} => ℓ i) := by
      rw [linearIndependent_iff']
      intro s g hg i₀ hi₀
      by_contra hne
      have hslack : ℓ (i₀ : Fin m) ∈
          Submodule.span ℚ (ℓ '' (↑(κ.erase (i₀ : Fin m)) : Set (Fin m))) := by
        have hsp : g i₀ • ℓ (i₀ : Fin m) = -∑ i ∈ s.erase i₀, g i • ℓ (i : Fin m) := by
          have h1 := Finset.sum_erase_add s (fun i => g i • ℓ ((i : {i // i ∈ κ}) : Fin m)) hi₀
          rw [hg] at h1
          exact eq_neg_of_add_eq_zero_right h1
        have hmem : g i₀ • ℓ (i₀ : Fin m) ∈
            Submodule.span ℚ (ℓ '' (↑(κ.erase (i₀ : Fin m)) : Set (Fin m))) := by
          rw [hsp]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
          have hne' : (i : Fin m) ≠ (i₀ : Fin m) :=
            fun hc => (Finset.mem_erase.mp hi).1 (Subtype.ext hc)
          exact Submodule.subset_span ⟨(i : Fin m), Finset.mem_erase.mpr ⟨hne', i.property⟩, rfl⟩
        have h2 := Submodule.smul_mem _ ((g i₀)⁻¹) hmem
        rwa [inv_smul_smul₀ hne (ℓ (i₀ : Fin m))] at h2
      have hle : Submodule.span ℚ (ℓ '' (↑κ : Set (Fin m)))
          ≤ Submodule.span ℚ (ℓ '' (↑(κ.erase (i₀ : Fin m)) : Set (Fin m))) := by
        rw [Submodule.span_le]
        rintro y ⟨i, hi, rfl⟩
        by_cases h : i = (i₀ : Fin m)
        · subst h; exact hslack
        · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨h, hi⟩, rfl⟩
      have h2span := hle hκspan
      have hmem : κ.erase (i₀ : Fin m) ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, h2span⟩
      have hlt := hκmin (κ.erase (i₀ : Fin m)) hmem
      rw [Finset.card_erase_of_mem i₀.property] at hlt
      have hpos : 0 < κ.card := Finset.card_pos.mpr ⟨i₀, i₀.property⟩
      omega
    have hκne_univ : κ ≠ Finset.univ := by
      intro h
      apply hdep
      rw [h] at hκLI
      rw [Fintype.linearIndependent_iff] at hκLI ⊢
      intro g hg i
      have h1 := hκLI (fun j : {j : Fin m // (j : Fin m) ∈ Finset.univ} => g (j : Fin m))
      have hsum : ∑ j : {j : Fin m // (j : Fin m) ∈ Finset.univ},
            g (j : Fin m) • ℓ (j : Fin m) = ∑ j, g j • ℓ j :=
        (Finset.sum_subtype (Finset.univ) (fun x => Iff.rfl) (fun j => g j • ℓ j)).symm
      have hz : ∑ j : {j : Fin m // (j : Fin m) ∈ Finset.univ},
            g (j : Fin m) • ℓ (j : Fin m) = 0 := by rw [hsum]; exact hg
      exact h1 hz ⟨i, Finset.mem_univ i⟩
    have hκcard : κ.card ≤ m - 1 := by
      have hlt : κ.card < (Finset.univ : Finset (Fin m)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hκsub, hκne_univ⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    set n : ℕ := κ.card with hn
    let e : Fin n ≃ {i // i ∈ κ} := (Finset.equivFin κ).symm
    let gg : Fin n → ℂ := fun b => ℓ ((e b : {i // i ∈ κ}) : Fin m)
    have hLI_g : LinearIndependent ℚ gg := (linearIndependent_equiv e).mpr hκLI
    have hx_min : ∀ b : Fin n, twoPiI ∉ Submodule.span ℚ
        (Set.range (fun b' : {b' : Fin n // (b' : Fin n) ≠ b} => gg b')) := by
      intro b hmem
      have hrange : Set.range (fun b' : {b' : Fin n // (b' : Fin n) ≠ b} => gg b')
          = ℓ '' (↑(κ.erase ((e b).val)) : Set (Fin m)) := by
        ext x
        constructor
        · rintro ⟨b', rfl⟩
          refine ⟨(e b').val, Finset.mem_erase.mpr ⟨?_, (e b').property⟩, rfl⟩
          intro hc
          exact b'.property (e.injective (Subtype.ext hc))
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨hij, hiκ⟩ := Finset.mem_erase.mp hi
          refine ⟨⟨e.symm ⟨i, hiκ⟩, ?_⟩, ?_⟩
          · intro hc
            refine hij ?_
            have h1 : e (e.symm ⟨i, hiκ⟩) = e b := by rw [hc]
            rw [Equiv.apply_symm_apply] at h1
            exact congrArg Subtype.val h1
          · show gg (e.symm ⟨i, hiκ⟩) = ℓ i
            dsimp only [gg]
            rw [Equiv.apply_symm_apply e ⟨i, hiκ⟩]
      rw [hrange] at hmem
      have hmemS : κ.erase ((e b).val) ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, hmem⟩
      have hlt := hκmin (κ.erase ((e b).val)) hmemS
      rw [Finset.card_erase_of_mem (e b).property] at hlt
      have hpos : 0 < κ.card := Finset.card_pos.mpr ⟨(e b).val, (e b).property⟩
      omega
    let ℓf : Fin (n + 1) → ℂ := @Fin.cons n (fun _ => ℂ) twoPiI gg
    let αf : Fin (n + 1) → K := @Fin.cons n (fun _ => K) (1 : K)
      (fun b => α ((e b : {i // i ∈ κ}) : Fin m))
    have hαf0 : αf 0 = 1 := by
      rw [show αf = (@Fin.cons n (fun _ => K) (1 : K)
        (fun b => α ((e b : {i // i ∈ κ}) : Fin m))) from rfl]
      exact Fin.cons_zero _ _
    have hαfs : ∀ b, αf b.succ = α ((e b : {i // i ∈ κ}) : Fin m) := by
      intro b
      rw [show αf = (@Fin.cons n (fun _ => K) (1 : K)
        (fun b => α ((e b : {i // i ∈ κ}) : Fin m))) from rfl]
      exact Fin.cons_succ _ _ _
    have hαf : ∀ a, αf a ≠ 0 := by
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [hαf0]; exact one_ne_zero
      · rw [hαfs b]; exact hα _
    have hℓf0 : ℓf 0 = twoPiI := by
      rw [show ℓf = (@Fin.cons n (fun _ => ℂ) twoPiI gg) from rfl]
      exact Fin.cons_zero _ _
    have hℓfs : ∀ b, ℓf b.succ = gg b := by
      intro b
      rw [show ℓf = (@Fin.cons n (fun _ => ℂ) twoPiI gg) from rfl]
      exact Fin.cons_succ _ _ _
    have hℓf : ∀ a, Complex.exp (ℓf a) = φ (αf a) := by
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [hℓf0, hexp2, hαf0, map_one]
      · rw [hℓfs b, hαfs b]
        exact hℓ _
    have hdepf : ¬ LinearIndependent ℚ ℓf := by
      have hx : twoPiI ∈ Submodule.span ℚ (Set.range gg) := by
        have hr : Set.range gg = ℓ '' (↑κ : Set (Fin m)) := by
          ext x
          constructor
          · rintro ⟨b, rfl⟩
            exact ⟨(e b).val, (e b).property, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            refine ⟨e.symm ⟨i, hi⟩, ?_⟩
            show gg (e.symm ⟨i, hi⟩) = ℓ i
            dsimp only [gg]
            rw [Equiv.apply_symm_apply]
        rw [hr]; exact hκspan
      exact bwLocal982_cons_not_linearIndependent twoPiI gg hx h2ne
    have hminf : ∀ a : Fin (n + 1),
        LinearIndependent ℚ (fun j : {j : Fin (n + 1) // j ≠ a} => ℓf j) :=
      circuit_hmin_subfamily twoPiI gg hLI_g hx_min
    obtain ⟨t', ht'ne, ht'rel, ht'bnd⟩ :=
      es2.waldschmidt_relation_bound φ αf hαf ℓf hℓf hdepf hminf
    have ht'0 : t' 0 ≠ 0 := by
      intro h0
      apply ht'ne
      funext a
      have hzero : ∑ b : Fin n, (t' b.succ : ℂ) * gg b = 0 := by
        have hsplit := Fin.sum_univ_succ (fun a => (t' a : ℂ) * ℓf a)
        rw [ht'rel] at hsplit
        rw [hℓf0] at hsplit
        rw [h0] at hsplit
        simp only [Int.cast_zero, zero_mul, zero_add] at hsplit
        rw [show (∑ b : Fin n, (t' b.succ : ℂ) * ℓf b.succ)
              = ∑ b : Fin n, (t' b.succ : ℂ) * gg b from
            Finset.sum_congr rfl fun b _ => by
              rw [hℓfs b]] at hsplit
        exact hsplit.symm
      have hz : ∑ b : Fin n, (t' b.succ : ℚ) • gg b = 0 := by
        rw [← hzero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Algebra.smul_def]
        change (((t' b.succ : ℤ) : ℚ) : ℂ) * gg b = ((t' b.succ : ℤ) : ℂ) * gg b
        rw [Rat.cast_intCast]
      refine Fin.cases h0 (fun b => ?_) a
      exact_mod_cast (Fintype.linearIndependent_iff.mp hLI_g) (fun b => (t' b.succ : ℚ)) hz b
    let u : Fin m → ℤ := fun i => if h : i ∈ κ then t' (Fin.succ (e.symm ⟨i, h⟩)) else 0
    have hsupp : ∀ i, i ∉ κ → u i = 0 := by
      intro i hi; simp only [u, dif_neg hi]
    have hu_eq : ∀ b : Fin n, u ((e b).val) = t' b.succ := by
      intro b
      simp only [u, dif_pos (e b).property]
      rw [show (⟨(e b).val, (e b).property⟩ : {i // i ∈ κ}) = e b from rfl,
        Equiv.symm_apply_apply]
    have htheta_u : thetaC ℓ u = -((t' 0 : ℤ) : ℂ) * twoPiI := by
      have h1 : thetaC ℓ u = ∑ b : Fin n, (t' b.succ : ℂ) * gg b := by
        rw [thetaC]
        rw [show (∑ i, (u i : ℂ) * ℓ i) = ∑ i ∈ κ, (u i : ℂ) * ℓ i from
          (Finset.sum_subset (Finset.subset_univ κ) (fun i _ hi => by simp [u, hi])).symm]
        rw [← Finset.sum_coe_sort]
        exact (Fintype.sum_equiv e (fun b : Fin n => (t' b.succ : ℂ) * gg b)
          (fun i : {i // i ∈ κ} => (u (i : Fin m) : ℂ) * ℓ (i : Fin m))
          (fun b => by rw [hu_eq b])).symm
      rw [h1]
      have h2 := Fin.sum_univ_succ (fun a : Fin (n + 1) => (t' a : ℂ) * ℓf a)
      rw [ht'rel] at h2
      rw [hℓf0, show (∑ b : Fin n, (t' b.succ : ℂ) * ℓf b.succ)
            = ∑ b : Fin n, (t' b.succ : ℂ) * gg b from
          Finset.sum_congr rfl fun b _ => by rw [hℓfs b]] at h2
      have h3 := eq_neg_of_add_eq_zero_right (h2.symm)
      rw [h3]
      ring
    have huΓ : u ∈ GammaSub α hα := by
      rw [mem_GammaSub, muRelC_iff_exists_rat φ α ℓ hℓ]
      refine ⟨-((t' 0 : ℤ) : ℚ), ?_⟩
      rw [htheta_u]; push_cast; ring
    have huθ : thetaC ℓ u ≠ 0 := by
      rw [htheta_u]
      exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr ht'0)) h2ne
    have ht : ∀ j ∈ κ, |((u j : ℤ) : ℝ)| ≤
        (9 * ((κ.card : ℝ)) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (κ.card) *
          (2 * Real.pi / (Module.finrank ℚ K : ℝ)) *
            ∏ i ∈ κ.erase j, hmod (α i) (ℓ i) := by
      intro j hj
      have huj : u j = t' (Fin.succ (e.symm ⟨j, hj⟩)) := by simp only [u, dif_pos hj]
      have hk0 : Fin.succ (e.symm ⟨j, hj⟩) ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
      have hb : |((t' (Fin.succ (e.symm ⟨j, hj⟩)) : ℤ) : ℝ)| ≤
          (9 * (↑(n + 1) - 1) * ↑(Module.finrank ℚ K) ^ 3) ^ (n + 1 - 1) *
            ∏ a ∈ Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩)), hmod (αf a) (ℓf a) :=
        ht'bnd _
      rw [show n + 1 - 1 = n from by omega] at hb
      have h0 : hmod (αf 0) (ℓf 0) ≤ 2 * Real.pi / (Module.finrank ℚ K : ℝ) := by
        rw [hαf0, hℓf0]; exact bwLocal982_hmod_one_twoPiI
      have hXnn : 0 ≤ ∏ i ∈ κ.erase j, hmod (α i) (ℓ i) :=
        Finset.prod_nonneg fun i _ => bwLocal982_hmod_nonneg_aux _ _
      have hsplit : ∏ a ∈ Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩)),
            hmod (αf a) (ℓf a)
          = hmod (αf 0) (ℓf 0) *
            ∏ a ∈ (Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩))).erase 0,
              hmod (αf a) (ℓf a) := by
        rw [mul_comm]
        exact (Finset.prod_erase_mul (Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩)))
          (fun a => hmod (αf a) (ℓf a))
          (Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ _⟩)).symm
      have key : ∏ i ∈ κ.erase j, hmod (α i) (ℓ i)
          = ∏ a ∈ (Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩))).erase 0,
              hmod (αf a) (ℓf a) := by
        refine Finset.prod_bij (fun (i : Fin m) (hi : i ∈ κ.erase j) =>
          Fin.succ (e.symm ⟨i, (Finset.mem_erase.mp hi).2⟩)) ?_ ?_ ?_ ?_
        · intro i hi
          obtain ⟨hij, hiκ⟩ := Finset.mem_erase.mp hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.succ_ne_zero _, fun hc =>
            hij (Subtype.ext_iff.mp (e.symm.injective (Fin.succ_injective n hc)))⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          exact Subtype.ext_iff.mp (e.symm.injective (Fin.succ_injective n heq))
        · intro b hb
          obtain ⟨hb0, hbk⟩ := Finset.mem_erase.mp hb
          obtain ⟨hbk', -⟩ := Finset.mem_erase.mp hbk
          obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero hb0
          have hb' : b' ≠ e.symm ⟨j, hj⟩ := fun hc => hbk' (by rw [hc])
          refine ⟨(e b').val, Finset.mem_erase.mpr ⟨?_, (e b').property⟩, ?_⟩
          · intro hc
            have h2 : e b' = (⟨j, hj⟩ : {i // i ∈ κ}) := Subtype.ext hc
            exact hb' (by rw [← h2, Equiv.symm_apply_apply])
          · show Fin.succ (e.symm ⟨(e b').val, (e b').property⟩) = Fin.succ b'
            rw [show (⟨(e b').val, (e b').property⟩ : {i // i ∈ κ}) = e b' from rfl,
              Equiv.symm_apply_apply]
        · intro i hi
          obtain ⟨hij, hiκ⟩ := Finset.mem_erase.mp hi
          rw [hαfs, hℓfs]
          dsimp only [gg]
          rw [Equiv.apply_symm_apply e ⟨i, hiκ⟩]
      have hbase : (9 : ℝ) * (↑(n + 1) - 1) * ↑(Module.finrank ℚ K) ^ 3
          = 9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3 := by rw [hn]; push_cast; ring
      have hpow : (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ n
          = (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) := by rw [hn]
      have hAnn : 0 ≤ (9 * (κ.card : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ (κ.card) := by
        positivity
      calc |((u j : ℤ) : ℝ)|
          = |((t' (Fin.succ (e.symm ⟨j, hj⟩)) : ℤ) : ℝ)| := by rw [huj]
        _ ≤ (9 * (↑(n + 1) - 1) * ↑(Module.finrank ℚ K) ^ 3) ^ n *
              ∏ a ∈ Finset.univ.erase (Fin.succ (e.symm ⟨j, hj⟩)), hmod (αf a) (ℓf a) := hb
        _ = (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) *
              (hmod (αf 0) (ℓf 0) * ∏ i ∈ κ.erase j, hmod (α i) (ℓ i)) := by
              rw [hbase, hpow, hsplit, key.symm]
        _ ≤ (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) *
              (2 * Real.pi / ↑(Module.finrank ℚ K)) *
                ∏ i ∈ κ.erase j, hmod (α i) (ℓ i) := by
              have hstep := mul_le_mul_of_nonneg_right h0 hXnn
              have h2 := mul_le_mul_of_nonneg_left hstep hAnn
              calc (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) *
                      (hmod (αf 0) (ℓf 0) * ∏ i ∈ κ.erase j, hmod (α i) (ℓ i))
                  ≤ (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) *
                      ((2 * Real.pi / ↑(Module.finrank ℚ K)) *
                        ∏ i ∈ κ.erase j, hmod (α i) (ℓ i)) := h2
                _ = (9 * (κ.card : ℝ) * ↑(Module.finrank ℚ K) ^ 3) ^ (κ.card) *
                      (2 * Real.pi / ↑(Module.finrank ℚ K)) *
                        ∏ i ∈ κ.erase j, hmod (α i) (ℓ i) := by ring

    have hFB := F_bound_of_waldschmidt_sub_fixed α ℓ κ hκne hκcard u hsupp ht r hrb
    refine ⟨u, huΓ, huθ, ?_⟩
    have hhalf := hFB
    linarith [hhalf]
  · push_neg at hm
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · exact absurd (Fintype.linearIndependent_iff.mpr (fun g _ i => i.elim0)) hdep
    · have hℓ0 : ℓ 0 = 0 := by
        rw [Fintype.linearIndependent_iff] at hdep
        push_neg at hdep
        obtain ⟨g, hg, i, hgi⟩ := hdep
        have hg0 : g 0 ≠ 0 := by rwa [Subsingleton.elim i 0] at hgi
        have h1 : g 0 • ℓ 0 = 0 := by simpa using hg
        rcases smul_eq_zero.mp h1 with h | h
        · exact absurd h hg0
        · exact h
      exfalso
      obtain ⟨y₀, _, hy₀θ⟩ := hrank2
      apply hy₀θ
      rw [thetaC]
      simp [hℓ0]

end Work.BW

end

/- SOURCE: Submission.Work.BW.relation_lattice_aligned_basis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The aligned basis of the torsion-relation lattice (BW §6, ranks one and two)

Let `K` be a number field, `φ : K →+* ℂ`, `α : Fin m → K` with all `α i ≠ 0`, and
`ℓ : Fin m → ℂ` a family of logarithms, `Complex.exp (ℓ i) = φ (α i)`.  Assume the `ℓ i` are
`ℚ`-linearly dependent but every `m - 1` of them are independent, and put

`Γ = {y : Fin m → ℤ | IsOfFinOrder (∏ i, α i ^ (y i))}`  (`= Work.BW.GammaSub α hα`),

the *torsion-relation lattice*, of `ℤ`-rank at most two, together with the weighted `ℓ¹`-length
`F y = ∑ i, |y i| · (d · h′(αᵢ, ℓᵢ))` (`= Work.BW.wn`).

The theorem below produces two generators `e 0`, `e 1` of `Γ` which are *aligned*
(`θ (e 0) + θ (e 1) = 0`, i.e. `e 0 + e 1 ∈ ker θ = {y | ∑ yᵢℓᵢ = 0}`) whenever `e 1 ≠ 0`, and
*small*: the weighted `ℓ¹`-lengths are bounded by `(9 m d³)^m · ∏ i, h′(αᵢ, ℓᵢ)`.

## Proof architecture

Write `d = [K : ℚ]`, `θ y = ∑ i, (y i : ℂ) * ℓ i`, `F y = ∑ i, |y i| · d · h′(αᵢ, ℓᵢ)` and
`T = (9 m d³)^m ∏ i, h′(αᵢ, ℓᵢ)`.

* `Work.BW.waldschmidt_relation_bound` (Waldschmidt, Acta Arith. 37 (1980), Lemma 4.1, as quoted
  in BW §6; the per-coordinate form with the Mignotte refinement) supplies a nonzero kernel
  relation `t` with `|t k| ≤ (9 (m-1) d³)^{m-1} ∏_{j ≠ k} h′(αⱼ, ℓⱼ)`.
* `Work.BW.exists_primitive_kernel` divides `t` by its content, giving a *primitive* kernel
  element `r` with `F r ≤ F t`; `Work.BW.F_bound_of_waldschmidt_sharp_explicit` turns the
  coordinatewise bound on `t` into `F t ≤ T / (9 d²)`, so `F r ≤ T / (9 d²) ≤ T / 2`.  Since
  `ker θ = ℤ r` (`exists_int_smul_of_rat_prop` below, from the `ℚ`-generator of the relation
  space `Work.BW.exists_relation_span` plus primitivity), `r` is the kernel direction of `Γ`.
* If additionally some `y ∈ Γ` has `θ y ≠ 0` (rank two), then
  `Work.BW.exists_short_second_element_fixed` produces `u ∈ Γ` with `θ u ≠ 0` and
  `F u + F r ≤ T / 2`, and the lattice reduction `Work.BW.aligned_basis_of_short_element`
  turns the pair `(r, u)` into an *aligned* generating pair with `F e 0 + F e 1 ≤ T`.
* If `θ` vanishes on `Γ` (rank one), then `Γ = ℤ r` and `e 0 = r`, `e 1 = 0` works, the length
  bound being `F r ≤ T` by the arithmetic lemma `div_nine_sq_le_self`.

Finally `aligned_lattice_form_implies` converts the lattice-theoretic form (with `GammaSub` and
`wn`) into the exact statement of the theorem.

Beware of one formalisation trap: in Lean a trailing `* ∏ i, f i / c` parses as `* ∏ i, (f i / c)`.
The statements above carry explicit parentheses around such products.
-/

namespace Work.BW
open Complex

variable {K : Type*} [Field K] [NumberField K]

lemma mem_GammaSub_of_thetaC_eq_zero {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K)
    (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    {y : Fin m → ℤ} (hy : thetaC ℓ y = 0) : y ∈ GammaSub α hα := by
  rw [mem_GammaSub, MuRelC]
  have h := exp_thetaC φ α ℓ hℓ y
  rw [hy, Complex.exp_zero] at h
  have h1 : (∏ i, α i ^ (y i : ℤ)) = 1 := φ.injective (by rw [← h, map_one])
  rw [h1]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩

lemma coords_ne_zero_of_ker {m : ℕ} {ℓ : Fin m → ℂ}
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    {r : Fin m → ℤ} (hr : thetaC ℓ r = 0) (hr0 : r ≠ 0) : ∀ i, r i ≠ 0 := by
  intro i hi
  apply hr0
  funext j
  have hsum0 : ∑ x : {x : Fin m // x ≠ i}, (r x : ℚ) • ℓ x = 0 := by
    have h1 : ∀ x : {x : Fin m // x ≠ i}, (r x : ℚ) • ℓ x = (r x : ℂ) * ℓ x := by
      intro x
      have h : (r x : ℚ) • ℓ x = ((r x : ℚ) : ℂ) * ℓ x := Algebra.smul_def _ _
      simpa only [Rat.cast_intCast] using h
    have h2 : ∑ x : {x : Fin m // x ≠ i}, (r x : ℂ) * ℓ x
        = ∑ x ∈ Finset.univ.erase i, (r x : ℂ) * ℓ x :=
      (Finset.sum_subtype (Finset.univ.erase i) (p := fun x => x ≠ i)
        (fun x => by simp [Finset.mem_erase]) (fun x => (r x : ℂ) * ℓ x)).symm
    have h3 : ∑ x ∈ Finset.univ.erase i, (r x : ℂ) * ℓ x = thetaC ℓ r := by
      rw [thetaC, Finset.sum_erase Finset.univ (f := fun x => (r x : ℂ) * ℓ x) (a := i)
        (by simp [hi])]
    calc ∑ x : {x : Fin m // x ≠ i}, (r x : ℚ) • ℓ x
        = ∑ x : {x : Fin m // x ≠ i}, (r x : ℂ) * ℓ x := Finset.sum_congr rfl (fun x _ => h1 x)
      _ = ∑ x ∈ Finset.univ.erase i, (r x : ℂ) * ℓ x := h2
      _ = thetaC ℓ r := h3
      _ = 0 := hr
  have hall := Fintype.linearIndependent_iff.mp (hmin i) (fun x => (r x : ℚ)) hsum0
  by_cases hj : j = i
  · subst hj; exact hi
  · have := hall ⟨j, hj⟩
    simpa using this

lemma exists_int_smul_of_rat_prop {m : ℕ} {ℓ : Fin m → ℂ} {r y : Fin m → ℤ}
    (hr : thetaC ℓ r = 0) (hy : thetaC ℓ y = 0) (hr0 : r ≠ 0)
    (hprim : ∀ (k : ℤ) (z : Fin m → ℤ), thetaC ℓ z = 0 → 2 ≤ |k| → k • z ≠ r)
    (hprop : ∃ c : ℚ, ∀ i, (y i : ℚ) = c * (r i : ℚ)) :
    ∃ a : ℤ, y = a • r := by
  obtain ⟨c, hc⟩ := hprop
  have hex : ∃ i, r i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hr0 (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hcross : ∀ i, r i₀ * y i = y i₀ * r i := by
    intro i
    have h1 := hc i
    have h2 := hc i₀
    have h3 : (y i : ℚ) * (r i₀ : ℚ) = (y i₀ : ℚ) * (r i : ℚ) := by
      rw [h1, h2]; ring
    have h4 : ((r i₀ : ℤ) : ℚ) * ((y i : ℤ) : ℚ) = ((y i₀ : ℤ) : ℚ) * ((r i : ℤ) : ℚ) := by
      rw [mul_comm ((r i₀ : ℤ) : ℚ) ((y i : ℤ) : ℚ)]
      exact h3
    exact_mod_cast h4
  by_cases hB0 : y i₀ = 0
  · refine ⟨0, ?_⟩
    funext i
    have h := hcross i
    rw [hB0, zero_mul] at h
    have : y i = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hi₀
      · exact h'
    simp [this]
  · have hpos : 0 < (r i₀).gcd (y i₀) := Int.gcd_pos_of_ne_zero_left (y i₀) hi₀
    have hgne : ((r i₀).gcd (y i₀) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    set s : ℤ := (r i₀).gcdA (y i₀) with hs
    set t : ℤ := (r i₀).gcdB (y i₀) with ht
    set A' : ℤ := r i₀ / ((r i₀).gcd (y i₀) : ℤ) with hA'
    set B' : ℤ := y i₀ / ((r i₀).gcd (y i₀) : ℤ) with hB'
    have hbez' : ((r i₀).gcd (y i₀) : ℤ) = r i₀ * s + y i₀ * t := by
      rw [hs, ht]; exact Int.gcd_eq_gcd_ab _ _
    have hApp' : ((r i₀).gcd (y i₀) : ℤ) * A' = r i₀ := by
      rw [hA']; exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hBpp' : ((r i₀).gcd (y i₀) : ℤ) * B' = y i₀ := by
      rw [hB']; exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hcanc : A' * s + B' * t = 1 := by
      refine mul_left_cancel₀ hgne ?_
      calc ((r i₀).gcd (y i₀) : ℤ) * (A' * s + B' * t)
          = ((r i₀).gcd (y i₀) : ℤ) * A' * s + ((r i₀).gcd (y i₀) : ℤ) * B' * t := by ring
        _ = r i₀ * s + y i₀ * t := by rw [hApp', hBpp']
        _ = ((r i₀).gcd (y i₀) : ℤ) * 1 := by rw [← hbez']; ring
    have hAy : A' • y = B' • r := by
      have h1 : ((r i₀).gcd (y i₀) : ℤ) • (A' • y) = ((r i₀).gcd (y i₀) : ℤ) • (B' • r) := by
        rw [smul_smul, smul_smul, hApp', hBpp']
        exact funext fun i => by simpa [Pi.smul_apply, smul_eq_mul] using hcross i
      exact smul_right_injective (Fin m → ℤ) hgne h1
    set z : Fin m → ℤ := s • r + t • y with hz
    have hzθ : thetaC ℓ z = 0 := by
      rw [hz, thetaC_add, thetaC_smul, thetaC_smul, hr, hy, mul_zero, mul_zero, add_zero]
    have hyz : y = B' • z := by
      funext i
      have hAyi : A' * y i = B' * r i := by
        have := congrFun hAy i
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hkey : B' * (s * r i + t * y i) = y i := by
        calc B' * (s * r i + t * y i) = s * (B' * r i) + (B' * t) * y i := by ring
          _ = s * (A' * y i) + (B' * t) * y i := by rw [← hAyi]
          _ = (A' * s + B' * t) * y i := by ring
          _ = y i := by rw [hcanc]; ring
      simpa [hz, Pi.smul_apply, smul_eq_mul] using hkey.symm
    have hrz : r = A' • z := by
      funext i
      have hAyi : A' * y i = B' * r i := by
        have := congrFun hAy i
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hkey : A' * (s * r i + t * y i) = r i := by
        calc A' * (s * r i + t * y i) = (A' * s) * r i + t * (A' * y i) := by ring
          _ = (A' * s) * r i + t * (B' * r i) := by rw [hAyi]
          _ = (A' * s + B' * t) * r i := by ring
          _ = r i := by rw [hcanc]; ring
      simpa [hz, Pi.smul_apply, smul_eq_mul] using hkey.symm
    have hAle : ¬ (2 ≤ |A'|) := fun h2 => hprim A' z hzθ h2 hrz.symm
    have hAabs : |A'| ≤ 1 := by omega
    have hAne : A' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hApp'
      exact hi₀ hApp'.symm
    have hA1 : A' = 1 ∨ A' = -1 := by
      rcases Int.abs_le_one_iff.mp hAabs with h | h | h
      · exact absurd h hAne
      · exact Or.inl h
      · exact Or.inr h
    rcases hA1 with h1 | h1
    · have hzr : z = r := by
        have hh := hrz.symm
        rw [h1, one_smul] at hh
        exact hh
      exact ⟨B', by rw [hyz, hzr]⟩
    · have hzr : z = -r := by
        have hh := hrz.symm
        rw [h1, neg_smul, one_smul] at hh
        have hh2 := congrArg Neg.neg hh
        simpa using hh2
      refine ⟨-B', ?_⟩
      rw [hyz, hzr, smul_neg, neg_smul]

/-- Auxiliary arithmetic: `A / (9 d²) ≤ A / 2` for `A ≥ 0`, `d ≥ 1`. -/
lemma div_nine_sq_le_half {A d : ℝ} (hA : 0 ≤ A) (hd : 1 ≤ d) : A / (9 * d ^ 2) ≤ A / 2 := by
  have h9 : (2 : ℝ) ≤ 9 * d ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Auxiliary arithmetic: `A / (9 d²) ≤ A` for `A ≥ 0`, `d ≥ 1`. -/
lemma div_nine_sq_le_self {A d : ℝ} (hA : 0 ≤ A) (hd : 1 ≤ d) : A / (9 * d ^ 2) ≤ A := by
  have h9 : (1 : ℝ) ≤ 9 * d ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The modified height is positive. -/
lemma hmod_pos_aux {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) : 0 < hmod β ℓ := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have h1 : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by positivity
  refine lt_of_lt_of_le h1 ?_
  unfold hmod
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The lattice-theoretic form of the conclusion (phrased with `GammaSub` and the weighted
`ℓ¹`-norm `wn`) implies the exact form required by `relation_lattice_aligned_basis`. -/
lemma aligned_lattice_form_implies {m : ℕ} (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (e : Fin 2 → Fin m → ℤ)
    (h1 : ∀ y : Fin m → ℤ, y ∈ GammaSub α hα ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1)
    (h2 : e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0))
    (h3 : e 1 = 0 →
      wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e 0) ≤
        (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i))
    (h4 : e 1 ≠ 0 →
      (∑ i, (e 0 i : ℂ) * ℓ i) + (∑ i, (e 1 i : ℂ) * ℓ i) = 0 ∧
      wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e 0) +
        wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e 1) ≤
          (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) :
    (∀ y : Fin m → ℤ, IsOfFinOrder (∏ i, α i ^ (y i : ℤ)) ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1) ∧
    (e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0)) ∧
    (e 1 = 0 →
      (∑ i, |(((e 0 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) ≤
        (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) ∧
    (e 1 ≠ 0 →
      (∑ i, (e 0 i : ℂ) * ℓ i) + (∑ i, (e 1 i : ℂ) * ℓ i) = 0 ∧
      (∑ i, |(((e 0 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) +
        (∑ i, |(((e 1 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) ≤
          (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) := by
  refine ⟨?_, h2, ?_, ?_⟩
  · intro y
    exact (h1 y).trans Iff.rfl
  · intro h
    simpa [wn] using h3 h
  · intro h
    exact ⟨(h4 h).1, by simpa [wn] using (h4 h).2⟩

theorem relation_lattice_aligned_basis {K : Type*} [Field K] [NumberField K] {m : ℕ} (φ : K →+* ℂ)
    (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j)) :
    ∃ e : Fin 2 → Fin m → ℤ,
      (∀ y : Fin m → ℤ, IsOfFinOrder (∏ i, α i ^ (y i : ℤ)) ↔ ∃ a b : ℤ, y = a • e 0 + b • e 1) ∧
      (e 0 ≠ 0 → (e 1 = 0 ∨ ∀ a b : ℤ, a • e 0 + b • e 1 = 0 → a = 0 ∧ b = 0)) ∧
      (e 1 = 0 →
        (∑ i, |(((e 0 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) ≤
          (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) ∧
      (e 1 ≠ 0 →
        (∑ i, (e 0 i : ℂ) * ℓ i) + (∑ i, (e 1 i : ℂ) * ℓ i) = 0 ∧
        (∑ i, |(((e 0 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) +
          (∑ i, |(((e 1 i : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i))) ≤
            (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) := by
  classical
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have hmodnn : ∀ i, 0 ≤ (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i) :=
    fun i => mul_nonneg (by linarith) (hmod_pos_aux (α i) (ℓ i)).le
  -- the quantitative input
  obtain ⟨t, ht0, htθ, htbd⟩ := waldschmidt_relation_bound φ α hα ℓ hℓ hdep hmin
  -- the primitive kernel element
  obtain ⟨r, hrθ, hr0, hprim, hrwn⟩ :=
    exists_primitive_kernel ℓ t htθ ht0
      (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) hmodnn
  have hrc : wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * (∏ i, hmod (α i) (ℓ i)) /
        (9 * (Module.finrank ℚ K : ℝ) ^ 2) :=
    le_trans hrwn (F_bound_of_waldschmidt_sharp_explicit α ℓ t htbd)
  -- the arithmetic consequences
  have hTnn : 0 ≤ (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * (∏ i, hmod (α i) (ℓ i)) :=
    mul_nonneg (pow_nonneg (by positivity) m)
      (Finset.prod_nonneg fun i _ => (hmod_pos_aux (α i) (ℓ i)).le)
  have hrc2 : wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) r ≤
      (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * (∏ i, hmod (α i) (ℓ i)) / 2 :=
    le_trans hrc (div_nine_sq_le_half hTnn hd1)
  -- kernel structure
  have hker : ∀ y : Fin m → ℤ, thetaC ℓ y = 0 → ∃ a : ℤ, y = a • r := by
    intro y hy
    obtain ⟨r₀, hr₀, hr₀θ, hspan⟩ := exists_relation_span ℓ hdep hmin
    obtain ⟨c₁, hc₁⟩ := hspan (fun i => (r i : ℚ)) (by simpa [thetaC] using hrθ)
    obtain ⟨c₂, hc₂⟩ := hspan (fun i => (y i : ℚ)) (by simpa [thetaC] using hy)
    have hc₁0 : c₁ ≠ 0 := by
      intro h0
      apply hr0
      funext i
      have hri : (r i : ℚ) = c₁ * r₀ i := by
        have := congrFun hc₁ i
        simpa [Pi.smul_apply, smul_eq_mul] using this
      rw [h0, zero_mul] at hri
      exact_mod_cast hri
    refine exists_int_smul_of_rat_prop hrθ hy hr0 hprim ⟨c₂ / c₁, ?_⟩
    intro i
    have hri : (r i : ℚ) = c₁ * r₀ i := by
      have := congrFun hc₁ i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have hyi : (y i : ℚ) = c₂ * r₀ i := by
      have := congrFun hc₂ i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    rw [hyi, hri]
    field_simp
  have hrmem : r ∈ GammaSub α hα := mem_GammaSub_of_thetaC_eq_zero φ α hα ℓ hℓ hrθ
  have hkerG : ∀ y : Fin m → ℤ, y ∈ GammaSub α hα → thetaC ℓ y = 0 → ∃ a : ℤ, y = a • r :=
    fun y _ hy => hker y hy
  have hlin : ∀ (a b : ℤ) (y z : Fin m → ℤ),
      thetaC ℓ (a • y + b • z) = (a : ℂ) * thetaC ℓ y + (b : ℂ) * thetaC ℓ z := by
    intro a b y z
    rw [thetaC_add, thetaC_smul, thetaC_smul]
  have hprimG : ∀ (k : ℤ) (y : Fin m → ℤ), y ∈ GammaSub α hα → 2 ≤ |k| → k • y ≠ r := by
    intro k y _ hk hky
    have hk0 : (k : ℂ) ≠ 0 := by
      have hk0' : k ≠ 0 := by
        intro h; rw [h] at hk; simp at hk
      exact_mod_cast hk0'
    have h1 : thetaC ℓ (k • y) = (k : ℂ) * thetaC ℓ y := thetaC_smul ℓ k y
    rw [hky, hrθ] at h1
    exact hprim k y ((mul_eq_zero.mp h1.symm).resolve_left hk0) hk hky
  obtain ⟨e₀, hgen₀, hind₀⟩ := relation_lattice_generating_pair φ α hα ℓ hℓ hdep hmin
  by_cases hrank : ∃ y : Fin m → ℤ, y ∈ GammaSub α hα ∧ thetaC ℓ y ≠ 0
  · obtain ⟨u, hu, huθ, hub⟩ :=
      exists_short_second_element_fixed φ α hα ℓ hℓ hdep hmin r hrmem hkerG hrc hrank
    obtain ⟨e', hgen', hind', h3', h4'⟩ :=
      aligned_basis_of_short_element (GammaSub α hα) e₀ hgen₀ hind₀ (thetaC ℓ) hlin
        (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) hmodnn
        ((9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i)) hTnn
        r u hrmem hrθ hprimG hu huθ hub hrc2
    exact ⟨e', aligned_lattice_form_implies α hα ℓ e' hgen' hind' h3' h4'⟩
  · simp only [not_exists, not_and, not_not] at hrank
    let e' : Fin 2 → Fin m → ℤ := fun j => if j = (0 : Fin 2) then r else 0
    have he'0 : e' 0 = r := by simp [e']
    have he'1 : e' 1 = 0 := by simp [e']
    have hgen' : ∀ y : Fin m → ℤ, y ∈ GammaSub α hα ↔ ∃ a b : ℤ, y = a • e' 0 + b • e' 1 := by
      intro y
      constructor
      · intro hy
        obtain ⟨a, ha⟩ := hker y (hrank y hy)
        exact ⟨a, 0, by rw [ha, he'0, he'1]; simp⟩
      · rintro ⟨a, b, rfl⟩
        rw [he'0, he'1]
        simp only [smul_zero, add_zero]
        exact (GammaSub α hα).smul_mem a hrmem
    have h3' : e' 1 = 0 → wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e' 0) ≤
        (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i) := by
      intro _
      rw [he'0]
      exact le_trans hrc (div_nine_sq_le_self hTnn hd1)
    have h4' : e' 1 ≠ 0 → (∑ i, (e' 0 i : ℂ) * ℓ i) + (∑ i, (e' 1 i : ℂ) * ℓ i) = 0 ∧
        wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e' 0) +
          wn (fun i => (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)) (e' 1) ≤
            (9 * (m : ℝ) * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ i, hmod (α i) (ℓ i) :=
      fun h => (h he'1).elim
    exact ⟨e', aligned_lattice_form_implies α hα ℓ e'
      hgen' (fun _ => Or.inl he'1) h3' h4'⟩

end Work.BW


end

/- SOURCE: Submission.Work.BW.small_relation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# small_relation — Waldschmidt 1980 (Acta Arith. 37), 4.1, via BW §6; 3–6k lines, medium-high risk

**Claim.** Let `ℓ₁..ℓ_m` be logarithms of the `φαᵢ`. Suppose they are ℚ-dependent but every
`m-1` of them are independent, so the relation lattice has rank 1. Then there is an integer
relation with all `yᵢ ≠ 0` and `max|yᵢ| ≤ (9md³)^m ∏ h'(αᵢ)`.

This file formalises the reduction of the claim to the *structural* input
`Work.BW.relation_lattice_basis` (imported below), which is the geometric-of-numbers /
S-unit-lattice part of Waldschmidt's proof (Minkowski's second theorem applied to the body
`∑ |yᵢ| d h'(αᵢ) ≤ T`, together with the Lehmer lower bound for non-torsion elements).

## State of this file

This file is **sorry-free**.  It proves `small_relation` from the single covolume/regulator input
`Work.BW.relation_lattice_aligned_basis` (and the Lehmer bound `Work.BW.lehmer_bound`).

Proved here (no `sorry`):

* `muRel_of_theta_eq_zero` -- `theta y = 0` forces the product to be a root of unity;
* `gap` -- the *gap*: every `y` with non-torsion product has `sum |y_i| d h'_i > 1/(60 d log 6d)`
  (from the sibling `lehmer_bound` with subadditivity of heights and `|l_i|/d <= h'_i`);
* `exists_relation` -- `Q`-dependence of the `l_i` gives a nonzero *integer* relation;
* `coords_ne_zero_of_relation` -- such a relation has all coordinates nonzero (`hmin`);
* `rel_proportional` -- any two relations are proportional, so the relation lattice has rank 1;
* `theta_mem_two_pi_I_rat` -- for `y` in the torsion-relation lattice, `theta y = (n/q) 2 pi i`;
* `small_relation_one` -- the case `m = 1`;
* linearity of `theta`, the coordinate bound `|y_i| <= sum_j |y_j| d h'_j`, and the triangle
  inequality for the weighted `l^1` length;
* the main theorem, for `m = 0` (vacuous), `m = 1`, and for `m >= 2` both rank one (`e 1 = 0`,
  where `Gamma = Z . e 0` and `theta (e 0) = 0`) and rank two (`e 1 <> 0`, where the anti-aligned
  combination `e 0 + e 1` is a nonzero relation of weighted length `<= F (e 0) + F (e 1) <= T`).

## The single input

All the difficulty sits in the covolume/regulator statement
`Work.BW.relation_lattice_aligned_basis`: the `S`-unit transference between the relation lattice
`Gamma` and the log image (see `Submission/Work/BW/relation_covolume.lean` and
`Work.BW.transference_covolume`).  Writing `theta (e j) = c_j lambda_0` for a `Z`-basis of
`Gamma`, separate bounds `F (e j) <= B` give only `F y* <= max |c| * B <= B^2` -- the *quadratic*
bound of `Work.BW.rank_two_relation`.  The linear bound needs the basis *adapted to* `ker theta`
(`theta (e 0) + theta (e 1) = 0`), and the existence of such a basis with
`F (e 0) + F (e 1) <= T` is exactly the covolume bound.
-/

namespace Work.BW

open Complex

/-- The log-form `θ(y) = ∑ yᵢ ℓᵢ`. -/
noncomputable def theta {m : ℕ} (ℓ : Fin m → ℂ) (y : Fin m → ℤ) : ℂ := ∑ i, (y i : ℂ) * ℓ i

/-- `∏ᵢ αᵢ^{yᵢ}` is a root of unity. -/
def MuRel {K : Type*} [Field K] {m : ℕ} (α : Fin m → K) (y : Fin m → ℤ) : Prop :=
  IsOfFinOrder (∏ i, α i ^ (y i : ℤ))

/-- The weights `cᵢ = d · h'(αᵢ, ℓᵢ)` of the weighted `ℓ¹` body of BW §6. -/
noncomputable def bwLocal984_wgt {K : Type*} [Field K] [NumberField K] {m : ℕ} (α : Fin m → K)
    (ℓ : Fin m → ℂ) (i : Fin m) : ℝ := (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i)

/-- The weighted `ℓ¹`-norm `∑ᵢ |yᵢ| cᵢ`. -/
noncomputable def wnorm {m : ℕ} (c : Fin m → ℝ) (y : Fin m → ℤ) : ℝ :=
  ∑ i, |(y i : ℝ)| * c i

lemma wnorm_nonneg {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (y : Fin m → ℤ) :
    0 ≤ wnorm c y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hc i)

@[simp] lemma wnorm_zero {m : ℕ} (c : Fin m → ℝ) : wnorm c (0 : Fin m → ℤ) = 0 := by
  simp [wnorm]

lemma wnorm_smul {m : ℕ} (c : Fin m → ℝ) (k : ℤ) (y : Fin m → ℤ) :
    wnorm c (k • y) = |(k : ℝ)| * wnorm c y := by
  simp only [wnorm, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Int.cast_mul, abs_mul]; ring


section Helpers

variable {K : Type*} [Field K] [NumberField K]

lemma hmod_pos (β : K) (ℓ : ℂ) : 0 < hmod β ℓ := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact lt_of_lt_of_le (div_pos one_pos hd) (le_max_right _ _)

lemma hmod_nonneg (β : K) (ℓ : ℂ) : 0 ≤ hmod β ℓ := (hmod_pos β ℓ).le

lemma div_d_le_hmod (β : K) (ℓ : ℂ) :
    Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) ≤ hmod β ℓ := le_max_left _ _

lemma norm_le_d_mul_hmod (β : K) (ℓ : ℂ) :
    ‖ℓ‖ ≤ (Module.finrank ℚ K : ℝ) * hmod β ℓ := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h : ‖ℓ‖ / (Module.finrank ℚ K : ℝ) ≤ hmod β ℓ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  rw [div_le_iff₀ hd] at h
  linarith

end Helpers

section LogHeight

variable {K : Type*} [Field K] [NumberField K]

lemma logHeight₁_prod_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    Height.logHeight₁ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, Height.logHeight₁ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (Height.logHeight₁_mul_le (f a) (∏ i ∈ s, f i)) (add_le_add le_rfl ih)

lemma logHeight₁_prod_zpow_le {m : ℕ} (α : Fin m → K) (y : Fin m → ℤ) :
    Height.logHeight₁ (∏ i, α i ^ (y i : ℤ)) ≤
      ∑ i, ((y i).natAbs : ℝ) * Height.logHeight₁ (α i) := by
  refine le_trans (logHeight₁_prod_le Finset.univ (fun i => α i ^ (y i : ℤ))) ?_
  exact le_of_eq (Finset.sum_congr rfl fun i _ => Height.logHeight₁_zpow (α i) (y i))

end LogHeight


section ThetaBound

variable {K : Type*} [Field K] [NumberField K]

/-- `θ(y) = 0` implies the product `∏ αᵢ^{yᵢ}` is a root of unity. -/
lemma muRel_of_theta_eq_zero {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) {y : Fin m → ℤ} (hy : theta ℓ y = 0) :
    MuRel α y := by
  rw [MuRel]
  have hexp : Complex.exp (theta ℓ y) = φ (∏ i, α i ^ (y i : ℤ)) := by
    rw [theta, Complex.exp_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
  have h1 : (∏ i, α i ^ (y i : ℤ)) = 1 := by
    apply φ.injective
    rw [map_one, ← hexp, hy, Complex.exp_zero]
  rw [h1]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩

lemma theta_le_wnorm {m : ℕ} (α : Fin m → K) (ℓ : Fin m → ℂ) (y : Fin m → ℤ) :
    ‖theta ℓ y‖ ≤ wnorm (bwLocal984_wgt α ℓ) y := by
  simp only [theta, wnorm]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [bwLocal984_wgt]
  exact norm_le_d_mul_hmod (α i) (ℓ i)

/-- **The gap.**  Every exponent vector whose product is *not* a root of unity has weighted
length `> 1/(60 d log 6d)`; this is BW L5 (`lehmer_bound`) together with subadditivity of heights
and `|ℓᵢ|/d ≤ h′(αᵢ, ℓᵢ)`. -/
theorem gap {m : ℕ} (φ : K →+* ℂ) (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) {y : Fin m → ℤ} (hy : ¬ MuRel α y) :
    1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) *
      wnorm (bwLocal984_wgt α ℓ) y := by
  classical
  set β : K := ∏ i, α i ^ (y i : ℤ) with hβdef
  have hβ0 : β ≠ 0 := by
    rw [hβdef, Finset.prod_ne_zero_iff]
    exact fun i _ => zpow_ne_zero _ (hα i)
  have hexp : Complex.exp (theta ℓ y) = φ β := by
    rw [hβdef, theta, Complex.exp_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, hℓ i, map_zpow₀]
  have hθ : theta ℓ y ≠ 0 := by
    intro h0
    exact hy (muRel_of_theta_eq_zero φ α ℓ hℓ h0)
  have hL := lehmer_bound φ β hβ0 (theta ℓ y) hexp hθ
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hc : (0 : ℝ) ≤ 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) := by
    have : 0 < Real.log (6 * (Module.finrank ℚ K : ℝ)) := Real.log_pos (by linarith)
    positivity
  refine lt_of_lt_of_le hL (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hc)
  · refine le_trans (logHeight₁_prod_zpow_le α y) ?_
    simp only [wnorm, bwLocal984_wgt]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have h1 : Height.logHeight₁ (α i) ≤ (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i) := by
      have h2 := div_d_le_hmod (α i) (ℓ i)
      rw [div_le_iff₀ hd] at h2
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · exact theta_le_wnorm α ℓ y

end ThetaBound


section Structure

variable {K : Type*} [Field K]

/-- A `ℚ`-dependent family of complex numbers admits a nonzero *integer* relation. -/
lemma exists_relation {m : ℕ} (ℓ : Fin m → ℂ) (hdep : ¬ LinearIndependent ℚ ℓ) :
    ∃ y : Fin m → ℤ, y ≠ 0 ∧ theta ℓ y = 0 := by
  classical
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, g, hs, i, hi, hgi⟩ := hdep
  set M : ℚ := ∏ j ∈ s, ((g j).den : ℚ) with hM
  have hM0 : M ≠ 0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast Rat.den_nz (g j)
  have hden : ∀ j ∈ s, (M * g j).den = 1 := by
    intro j hj
    have hnum : ((g j).num : ℚ) = g j * ((g j).den : ℚ) := by
      have h := Rat.num_div_den (g j)
      field_simp at h
      linarith
    have h1 : M * g j = (((∏ k ∈ s.erase j, (g k).den) * (g j).num : ℤ) : ℚ) := by
      rw [hM, ← Finset.prod_erase_mul s (fun k => ((g k).den : ℚ)) hj]
      push_cast
      rw [hnum]
      ring
    rw [h1, Rat.den_intCast]
  set y : Fin m → ℤ := fun j => if j ∈ s then (M * g j).num else 0 with hy
  have hys : ∀ j ∈ s, (y j : ℚ) = M * g j := by
    intro j hj
    simp only [hy, hj]
    exact (Rat.den_eq_one_iff (M * g j)).mp (hden j hj)
  have hyne : y ≠ 0 := by
    intro h
    have hi0 : y i = 0 := by rw [h]; rfl
    have hzero : M * g i = 0 := by
      rw [← hys i hi, hi0]; simp
    exact hgi ((mul_eq_zero.mp hzero).resolve_left hM0)
  refine ⟨y, hyne, ?_⟩
  have hsum : ∑ j : Fin m, (y j : ℂ) * ℓ j = (M : ℂ) * ∑ j ∈ s, (g j : ℂ) * ℓ j := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun x _ hx => by simp [hy, hx])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc : (y j : ℂ) = (M : ℂ) * (g j : ℂ) := by
      rw [← Rat.cast_intCast (y j), hys j hj, Rat.cast_mul]
    rw [hc]; ring
  rw [theta, hsum]
  have hsm : ∑ j ∈ s, (g j : ℂ) * ℓ j = ∑ j ∈ s, g j • ℓ j :=
    Finset.sum_congr rfl fun j _ => by rw [Rat.smul_def]
  rw [hsm, hs, mul_zero]

end Structure

section Coords

variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero integer relation among `ℓ` has all coordinates nonzero (`hmin`). -/
lemma coords_ne_zero_of_relation {m : ℕ} {ℓ : Fin m → ℂ}
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    {y : Fin m → ℤ} (hne : y ≠ 0) (hy : theta ℓ y = 0) (i : Fin m) : y i ≠ 0 := by
  intro hi
  have hfull : ∑ j : Fin m, (y j : ℂ) * ℓ j = 0 := hy
  have hsplit : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (y j : ℂ) * ℓ j = 0 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
      (fun j => (y j : ℂ) * ℓ j) (Finset.mem_univ i)
    have h2 : ∑ j : Fin m, (y j : ℂ) * ℓ j = 0 := hfull
    have hi' : (y i : ℂ) * ℓ i = 0 := by rw [hi]; simp
    rw [h2, hi'] at h1
    simpa using h1
  have hsub : ∑ j : {j : Fin m // j ≠ i}, ((y j.1 : ℚ) • ℓ j.1) = 0 := by
    have h := hsplit
    rw [Finset.sum_subtype (s := (Finset.univ : Finset (Fin m)).erase i)
      (p := fun j => j ≠ i) (h := fun j => by simp [Finset.mem_erase])
      (f := fun j => (y j : ℂ) * ℓ j)] at h
    simpa only [Rat.smul_def, Rat.cast_intCast] using h
  have hall := (linearIndependent_iff'.mp (hmin i)) Finset.univ
    (fun j => (y j.1 : ℚ)) hsub
  apply hne
  funext j
  by_cases hj : j = i
  · rw [hj]; exact hi
  · have := hall ⟨j, hj⟩ (Finset.mem_univ _)
    exact_mod_cast this

end Coords


section ThetaAlg

variable {K : Type*} [Field K]

lemma theta_zero : theta (fun _ : Fin 0 => (0:ℂ)) (fun _ => (0:ℤ)) = 0 := by simp [theta]

lemma theta_smul {m : ℕ} (ℓ : Fin m → ℂ) (a : ℤ) (y : Fin m → ℤ) :
    theta ℓ (a • y) = (a : ℂ) * theta ℓ y := by
  simp only [theta, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma theta_add {m : ℕ} (ℓ : Fin m → ℂ) (y z : Fin m → ℤ) :
    theta ℓ (y + z) = theta ℓ y + theta ℓ z := by
  simp only [theta, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma theta_neg {m : ℕ} (ℓ : Fin m → ℂ) (y : Fin m → ℤ) : theta ℓ (-y) = -(theta ℓ y) := by
  simp only [theta, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

end ThetaAlg

section Assembly

variable {K : Type*} [Field K] [NumberField K]

/-- Any nonzero integer relation has all coordinates nonzero (hmin + nonzero relation). -/
lemma relation_all_ne_zero {m : ℕ} {ℓ : Fin m → ℂ}
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j))
    {y : Fin m → ℤ} (hne : y ≠ 0) (hy : theta ℓ y = 0) : ∀ i, y i ≠ 0 :=
  fun i => coords_ne_zero_of_relation hmin hne hy i

end Assembly


section Main

variable {K : Type*} [Field K] [NumberField K]

/-- The `m = 1` case: a single dependent logarithm vanishes. -/
lemma small_relation_one (φ : K →+* ℂ) (α : Fin 1 → K) (hα : ∀ i, α i ≠ 0)
    (ℓ : Fin 1 → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin 1 // j ≠ i} => ℓ j)) :
    ∃ y : Fin 1 → ℤ, (∀ i, y i ≠ 0) ∧ ∑ i, (y i : ℂ) * ℓ i = 0 ∧
      ∀ i, ((y i).natAbs : ℝ) ≤
        (9 * 1 * (Module.finrank ℚ K : ℝ) ^ 3) ^ 1 * ∏ j, hmod (α j) (ℓ j) := by
  have hℓ0 : ℓ 0 = 0 := by
    by_contra hne
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_unique] at hg
    have hg0 : g 0 = 0 := by
      rcases smul_eq_zero.mp hg with h | h
      · exact h
      · exact absurd h hne
    intro i
    rw [Subsingleton.elim i 0]
    exact hg0
  refine ⟨fun _ => 1, fun i => one_ne_zero, ?_, ?_⟩
  · have hdef : (default : Fin 1) = 0 := Subsingleton.elim _ _
    rw [Fintype.sum_unique, hdef, hℓ0]
    simp
  · intro i
    have hprod : ∏ j : Fin 1, hmod (α j) (ℓ j) = hmod (α 0) (ℓ 0) := Fintype.prod_unique _
    have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have h1 : (1:ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod (α 0) (ℓ 0) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h9 : (0:ℝ) < 9 * 1 * (Module.finrank ℚ K : ℝ) ^ 3 := by positivity
    have hbig : (1:ℝ) ≤ (9 * 1 * (Module.finrank ℚ K : ℝ) ^ 3) * hmod (α 0) (ℓ 0) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt h9)
      have heq : (9 * 1 * (Module.finrank ℚ K : ℝ) ^ 3) * ((1:ℝ) / (Module.finrank ℚ K : ℝ)) =
          9 * (Module.finrank ℚ K : ℝ) ^ 2 := by
        field_simp
      rw [heq] at hmul
      have hd1 : (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
      nlinarith [sq_nonneg ((Module.finrank ℚ K : ℝ) - 1)]
    rw [hprod]
    have hbound : (1:ℝ) ≤ (9 * 1 * (Module.finrank ℚ K : ℝ) ^ 3) ^ 1 * hmod (α 0) (ℓ 0) := by
      simpa using hbig
    have hone : ((((fun _ : Fin 1 => (1:ℤ)) i).natAbs : ℝ)) = 1 := by simp
    rw [hone]
    exact hbound

end Main

/-- Waldschmidt (Acta Arith. 37 (1980), L4.1), as quoted in BW §6: if `ℓ₁,…,ℓ_m`
(logarithms of `φ αᵢ`) are `ℚ`-dependent but every `m-1` of them are independent, there is a
relation `∑ yᵢ ℓᵢ = 0` with all `yᵢ ≠ 0` and `max|yᵢ| ≤ (9md³)^m h'(α₁)⋯h'(α_m)`. -/
theorem small_relation {K : Type*} [Field K] [NumberField K] {m : ℕ} (φ : K →+* ℂ)
    (α : Fin m → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin m → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (hdep : ¬ LinearIndependent ℚ ℓ)
    (hmin : ∀ i, LinearIndependent ℚ (fun j : {j : Fin m // j ≠ i} => ℓ j)) :
    ∃ y : Fin m → ℤ, (∀ i, y i ≠ 0) ∧ ∑ i, (y i : ℂ) * ℓ i = 0 ∧
      ∀ i, ((y i).natAbs : ℝ) ≤
        (9 * m * (Module.finrank ℚ K : ℝ) ^ 3) ^ m * ∏ j, hmod (α j) (ℓ j) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    exact absurd linearIndependent_empty_type hdep
  obtain ⟨z, hz0, hzθ⟩ := exists_relation ℓ hdep
  have hzΓ : IsOfFinOrder (∏ i, α i ^ (z i : ℤ)) := muRel_of_theta_eq_zero φ α ℓ hℓ hzθ
  obtain ⟨e, hspan, hind, hdeg, htwo⟩ :=
    relation_lattice_aligned_basis φ α hα ℓ hℓ hdep hmin
  have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hweight : ∀ i, (0:ℝ) < (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i) :=
    fun i => mul_pos hd (hmod_pos (α i) (ℓ i))
  have hone_le_w : ∀ i, (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) * hmod (α i) (ℓ i) := by
    intro i
    have h1 : (1:ℝ) / (Module.finrank ℚ K : ℝ) ≤ hmod (α i) (ℓ i) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rw [div_le_iff₀ hd] at h1
    linarith
  -- the weighted length of `y` dominates every coordinate
  have hcoord : ∀ (y : Fin m → ℤ) (i : Fin m),
      ((y i).natAbs : ℝ) ≤ ∑ j, |((y j : ℤ) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j)) := by
    intro y i
    have h1 : (((y i).natAbs : ℝ)) = |((y i : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    refine le_trans (le_mul_of_one_le_right (abs_nonneg _) (hone_le_w i)) ?_
    exact Finset.single_le_sum
      (f := fun j => |((y j : ℤ) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j)))
      (fun j _ => mul_nonneg (abs_nonneg _) (le_of_lt (hweight j))) (Finset.mem_univ i)
  by_cases he1 : e 1 = 0
  · -- rank one: `Γ = ℤ • e 0`, and `e 0` is a relation
    have hspan' : ∀ y : Fin m → ℤ, IsOfFinOrder (∏ i, α i ^ (y i : ℤ)) ↔ ∃ a : ℤ, y = a • e 0 := by
      intro y
      rw [hspan y]
      constructor
      · rintro ⟨a, b, h⟩
        exact ⟨a, by rw [h, he1]; simp⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, 0, by simp⟩
    obtain ⟨a, ha⟩ := (hspan' z).mp hzΓ
    have ha0 : a ≠ 0 := fun h0 => hz0 (by rw [ha, h0, zero_smul])
    have hθe0 : theta ℓ (e 0) = 0 := by
      have h1 : theta ℓ z = 0 := hzθ
      rw [ha, theta_smul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast ha0)
    have he0 : e 0 ≠ 0 := fun h => hz0 (by rw [ha, h, smul_zero])
    exact ⟨e 0, fun i => coords_ne_zero_of_relation hmin he0 hθe0 i, hθe0,
      fun i => le_trans (hcoord (e 0) i) (hdeg he1)⟩
  · -- rank two: `e 0 + e 1` (or `e 1` when `e 0 = 0`) is a relation
    obtain ⟨hθsum, hFsum⟩ := htwo he1
    have hF0 : (0:ℝ) ≤ ∑ j, |(((e 0 j : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (le_of_lt (hweight j))
    by_cases he0 : e 0 = 0
    · -- `e 0 = 0`: then `θ e 1 = 0`, so `e 1` is a relation
      have hθe1 : theta ℓ (e 1) = 0 := by
        have h := hθsum
        rw [he0] at h
        simpa [theta] using h
      refine ⟨e 1, fun i => coords_ne_zero_of_relation hmin he1 hθe1 i, hθe1, fun i => ?_⟩
      exact le_trans (hcoord (e 1) i) (le_trans (le_add_of_nonneg_left hF0) hFsum)
    · -- `e 0 ≠ 0`: the anti-aligned combination `e 0 + e 1` is a nonzero relation
      have hindep := (hind he0).resolve_left he1
      have hrel : theta ℓ (e 0 + e 1) = 0 := by
        rw [theta_add]
        simpa only [theta] using hθsum
      have hy0 : e 0 + e 1 ≠ 0 := by
        intro h
        have hlin : (1 : ℤ) • e 0 + (1 : ℤ) • e 1 = 0 := by simpa using h
        exact absurd (hindep 1 1 hlin).1 (by norm_num)
      have hFsplit : (∑ j, |(((e 0 + e 1) j : ℤ) : ℝ)| *
          ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j))) ≤
          (∑ j, |(((e 0 j : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j))) +
          (∑ j, |(((e 1 j : ℤ)) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h3 : |(((e 0 + e 1) j : ℤ) : ℝ)| ≤ |((e 0 j : ℤ) : ℝ)| + |((e 1 j : ℤ) : ℝ)| := by
          rw [Pi.add_apply, Int.cast_add]
          exact abs_add_le _ _
        have h4 : (0:ℝ) < (Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j) := hweight j
        calc |(((e 0 + e 1) j : ℤ) : ℝ)| * ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j))
            ≤ (|((e 0 j : ℤ) : ℝ)| + |((e 1 j : ℤ) : ℝ)|) *
                ((Module.finrank ℚ K : ℝ) * hmod (α j) (ℓ j)) :=
              mul_le_mul_of_nonneg_right h3 (le_of_lt h4)
          _ = _ := by ring
      exact ⟨e 0 + e 1, fun i => coords_ne_zero_of_relation hmin hy0 hrel i, hrel,
        fun i => le_trans (hcoord (e 0 + e 1) i) (le_trans hFsplit hFsum)⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_drop_bounds -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem prod_drop_bounds {n m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h : Fin n → ℝ) (hh : ∀ i, 1 / (d : ℝ) ≤ h i)
    (e : Fin m → Fin n) (he : Function.Injective e) (j0 : Fin m)
    (hmax : ∀ j : Fin m, h (e j) ≤ h (e j0)) :
    (1 / (d : ℝ)) ^ m ≤ ∏ j : Fin m, h (e j) ∧
    (∏ j : Fin m, h (e j)) ≤ (h (e j0)) ^ m ∧
    1 / (d : ℝ) ≤ h (e j0) ∧
    (∏ j : Fin m, h (e j)) / h (e j0) / (d : ℝ) ^ (n - m) ≤
      ∏ i ∈ Finset.univ.erase (e j0), h i := by
  have _hm : 1 ≤ m := hm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  have hcpos : 0 < 1 / (d : ℝ) := one_div_pos.mpr hdpos
  have hcnonneg : (0 : ℝ) ≤ 1 / (d : ℝ) := le_of_lt hcpos
  have hpos : ∀ i, 0 < h i := fun i => lt_of_lt_of_le hcpos (hh i)
  have hnonneg : ∀ i, 0 ≤ h i := fun i => le_of_lt (hpos i)
  -- (1) each factor is at least `1 / d`
  have h1 : (1 / (d : ℝ)) ^ m ≤ ∏ j : Fin m, h (e j) := by
    have := Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : Fin m => 1 / (d : ℝ)) (g := fun j => h (e j))
      (fun _ _ => hcnonneg) (fun j _ => hh (e j))
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  -- (2) each factor is at most the maximum
  have h2 : (∏ j : Fin m, h (e j)) ≤ (h (e j0)) ^ m := by
    have := Finset.prod_le_prod (s := Finset.univ)
      (f := fun j : Fin m => h (e j)) (g := fun _ => h (e j0))
      (fun j _ => hnonneg (e j)) (fun j _ => hmax j)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have h3 : 1 / (d : ℝ) ≤ h (e j0) := hh (e j0)
  -- The product over the index set of `e` is the product over `Fin m`.
  have hprod_image : (∏ i ∈ Finset.univ.image e, h i) = ∏ j : Fin m, h (e j) :=
    Finset.prod_image (s := Finset.univ) (g := e) (f := h) he.injOn
  -- The complement of the image of `e` inside `univ` has `n - m` elements.
  have hcard : (Finset.univ \ Finset.univ.image e).card = n - m := by
    have h1 : (Finset.univ \ Finset.univ.image e).card =
        (Finset.univ : Finset (Fin n)).card - (Finset.univ.image e).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    rw [h1, Finset.card_image_of_injective (Finset.univ : Finset (Fin m)) he,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  -- Hence the product over the complement is at least `(1 / d) ^ (n - m)`.
  have hprod_ge : (1 / (d : ℝ)) ^ (n - m) ≤ ∏ i ∈ Finset.univ \ Finset.univ.image e, h i := by
    rw [← hcard]
    have := Finset.prod_le_prod (s := Finset.univ \ Finset.univ.image e)
      (f := fun _ => 1 / (d : ℝ)) (g := h) (fun _ _ => hcnonneg) (fun i _ => hh i)
    simpa [Finset.prod_const] using this
  -- Splitting the total product off the image of `e`.
  have hmain : (∏ i ∈ Finset.univ.image e, h i) * (1 / (d : ℝ)) ^ (n - m) ≤
      ∏ i ∈ Finset.univ, h i := by
    have hsd := Finset.prod_sdiff (s₁ := Finset.univ.image e) (s₂ := Finset.univ) (f := h)
      (Finset.subset_univ _)
    rw [← hsd]
    have hnn : 0 ≤ ∏ i ∈ Finset.univ.image e, h i := Finset.prod_nonneg (fun i _ => hnonneg i)
    calc (∏ i ∈ Finset.univ.image e, h i) * (1 / (d : ℝ)) ^ (n - m)
        ≤ (∏ i ∈ Finset.univ.image e, h i) *
            (∏ i ∈ Finset.univ \ Finset.univ.image e, h i) :=
          mul_le_mul_of_nonneg_left hprod_ge hnn
      _ = (∏ i ∈ Finset.univ \ Finset.univ.image e, h i) *
            (∏ i ∈ Finset.univ.image e, h i) := by ring
  -- Erasing the maximising index divides by its value.
  have herase : ∏ i ∈ Finset.univ.erase (e j0), h i = (∏ i ∈ Finset.univ, h i) / h (e j0) := by
    rw [eq_div_iff (ne_of_gt (hpos (e j0)))]
    exact Finset.prod_erase_mul Finset.univ h (Finset.mem_univ (e j0))
  have key : (∏ i ∈ Finset.univ.image e, h i) * (1 / (d : ℝ)) ^ (n - m) / h (e j0) ≤
      (∏ i ∈ Finset.univ, h i) / h (e j0) :=
    div_le_div_of_nonneg_right hmain (le_of_lt (hpos (e j0)))
  -- (4) the drop bound
  have h4 : (∏ j : Fin m, h (e j)) / h (e j0) / (d : ℝ) ^ (n - m) ≤
      ∏ i ∈ Finset.univ.erase (e j0), h i := by
    rw [← hprod_image]
    have hLHS : (∏ i ∈ Finset.univ.image e, h i) / h (e j0) / (d : ℝ) ^ (n - m) =
        (∏ i ∈ Finset.univ.image e, h i) * (1 / (d : ℝ)) ^ (n - m) / h (e j0) := by
      rw [one_div_pow]
      ring
    rw [hLHS, herase]
    exact key
  exact ⟨h1, h2, h3, h4⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.elim_Cdom -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Dominance of the Baker–Wüstholz constant over the `d^{n-1}` factor in the elimination
step: for `n ≥ 2` and `d ≥ 1` the constant `C (n-1) d` dominates `(d)^{n-1}`.

Written out, `C (n-1) d = 18 · n! · (n-1)^n · (32d)^{n+1} · log(2(n-1)d)`. Splitting
`(32d)^{n+1} = 32^{n+1} · d^2 · (32d)^{n-1}`... more precisely
`(32d)^{n+1} = 32^{n+1} · d^{n+1}` and `d^{n+1} = d^{n-1} · d^2`, so
`C (n-1) d = (d^{n-1}) · K` with
`K = 18 · n! · (n-1)^n · 32^{n+1} · d^2 · log(2(n-1)d) ≥ 18·2·1·32^3·1·(1/2) = 589824 ≥ 1`,
using `n! ≥ 2`, `(n-1)^n ≥ 1`, `32^{n+1} ≥ 32^3`, `d^2 ≥ 1` and `log(2(n-1)d) ≥ log 2 ≥ 1/2`. -/
theorem elim_Cdom {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (d : ℝ) ^ (n - 1) ≤ BakerWustholz.C (n - 1) d := by
  have hn1 : 1 ≤ n := by omega
  have hN1 : 1 ≤ n - 1 := by omega
  have e1 : n - 1 + 1 = n := by omega
  have e2 : n - 1 + 2 = n + 1 := by omega
  rw [BakerWustholz.C, e1, e2]
  -- `n! ≥ 2`
  have hfac : (2 : ℝ) ≤ (n.factorial : ℝ) := by
    have : 2 ≤ n.factorial := by
      have h := Nat.self_le_factorial n
      omega
    exact_mod_cast this
  -- `n - 1 ≥ 1`
  have hNm : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  -- `(n - 1)^n ≥ 1`
  have hNn : (1 : ℝ) ≤ (((n - 1 : ℕ) : ℝ)) ^ n := one_le_pow₀ hNm
  -- `32^(n+1) ≥ 32^3`
  have h32 : (32 : ℝ) ^ 3 ≤ (32 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  -- `d ≥ 1`
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- `d^2 ≥ 1`
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  -- `log 2 ≥ 1/2`
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- the log argument is `≥ 2`
  have harg2 : (2 : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ) := by
    have h3 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (d : ℝ) := by
      simpa using mul_le_mul hNm hd1 (by norm_num) (by linarith)
    linarith
  have hlogL : (1 / 2 : ℝ) ≤ Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) :=
    le_trans hlog2 (Real.log_le_log (by norm_num) harg2)
  -- the cofactor `K` is `≥ 1`
  have key : (1 : ℝ) ≤ 18 * (n.factorial : ℝ) * (((n - 1 : ℕ) : ℝ) ^ n) * (32 : ℝ) ^ (n + 1) *
      (d : ℝ) ^ 2 * Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) := by
    calc (1 : ℝ) ≤ 18 * 2 * 1 * 32 ^ 3 * 1 * (1 / 2) := by norm_num
      _ ≤ 18 * (n.factorial : ℝ) * (((n - 1 : ℕ) : ℝ) ^ n) * (32 : ℝ) ^ (n + 1) * (d : ℝ) ^ 2 *
          Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) := by
          gcongr
  have hA : (0 : ℝ) ≤ (d : ℝ) ^ (n - 1) := by positivity
  have hpow : (d : ℝ) ^ (n + 1) = (d : ℝ) ^ (n - 1) * (d : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  calc (d : ℝ) ^ (n - 1) = (d : ℝ) ^ (n - 1) * 1 := by ring
    _ ≤ (d : ℝ) ^ (n - 1) * (18 * (n.factorial : ℝ) * (((n - 1 : ℕ) : ℝ) ^ n) *
          (32 : ℝ) ^ (n + 1) * (d : ℝ) ^ 2 *
          Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ))) := mul_le_mul_of_nonneg_left key hA
    _ = 18 * (n.factorial : ℝ) * (((n - 1 : ℕ) : ℝ) ^ n) * (32 * (d : ℝ)) ^ (n + 1) *
          Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) := by
        rw [mul_pow, hpow]; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.elim_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem elim_core {n m d : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d)
    {ψ M : ℝ} (hψ : 1 ≤ ψ) (hM : (n : ℝ) * Real.log n + Real.log d ≤ M)
    (hM2 : Real.log 2 ≤ M) :
    2 * (M + Real.log 2 + (m : ℝ) * Real.log (9 * (m : ℝ) * (d : ℝ) ^ 2) + (m : ℝ) * Real.log ψ)
      ≤ 64 * (n : ℝ) * ((n : ℝ) + 1) * ψ * M := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hmnR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
  have hn1R : (1:ℝ) ≤ (n:ℝ) := by linarith
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hψpos : (0:ℝ) < ψ := by linarith
  have hψnn : (0:ℝ) ≤ ψ := le_of_lt hψpos
  have hMnn : (0:ℝ) ≤ M := by linarith [Real.log_two_gt_d9]
  have hMlb : (1:ℝ)/2 ≤ M := by linarith [Real.log_two_gt_d9]
  have hlogn_nn : (0:ℝ) ≤ Real.log (n:ℝ) := Real.log_nonneg hn1R
  have hlogd_nn : (0:ℝ) ≤ Real.log (d:ℝ) := Real.log_nonneg hdR
  have hlogm_nn : (0:ℝ) ≤ Real.log (m:ℝ) := Real.log_nonneg hmR
  have hlog9_nn : (0:ℝ) ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hnlogn_nn : (0:ℝ) ≤ (n:ℝ) * Real.log (n:ℝ) := mul_nonneg (le_of_lt hnpos) hlogn_nn
  have hMlogd : Real.log (d:ℝ) ≤ M := by linarith
  -- bound m log m
  have hmlogm : (m:ℝ) * Real.log (m:ℝ) ≤ M := by
    have h1 : Real.log (m:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log hmpos hmnR
    have h2 : (m:ℝ) * Real.log (m:ℝ) ≤ (m:ℝ) * Real.log (n:ℝ) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
    have h3 : (m:ℝ) * Real.log (n:ℝ) ≤ (n:ℝ) * Real.log (n:ℝ) :=
      mul_le_mul_of_nonneg_right hmnR hlogn_nn
    linarith
  -- log 9 ≤ 4 M
  have hlog9_4M : Real.log 9 ≤ 4 * M := by
    have h : Real.log 9 ≤ Real.log ((2:ℝ)^4) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h9 : (m:ℝ) * Real.log 9 ≤ 4 * (n:ℝ) * M := by
    have h1 : (m:ℝ) * Real.log 9 ≤ (n:ℝ) * Real.log 9 :=
      mul_le_mul_of_nonneg_right hmnR hlog9_nn
    have h2 : (n:ℝ) * Real.log 9 ≤ (n:ℝ) * (4 * M) :=
      mul_le_mul_of_nonneg_left hlog9_4M (le_of_lt hnpos)
    linarith
  have hdlog : (m:ℝ) * Real.log (d:ℝ) ≤ (n:ℝ) * M := by
    have h1 : (m:ℝ) * Real.log (d:ℝ) ≤ (n:ℝ) * Real.log (d:ℝ) :=
      mul_le_mul_of_nonneg_right hmnR hlogd_nn
    have h2 : (n:ℝ) * Real.log (d:ℝ) ≤ (n:ℝ) * M :=
      mul_le_mul_of_nonneg_left hMlogd (le_of_lt hnpos)
    linarith
  have hlogψ_le : Real.log ψ ≤ ψ := Real.log_le_self hψnn
  have hψb : (m:ℝ) * Real.log ψ ≤ (n:ℝ) * ψ := by
    have h1 : (m:ℝ) * Real.log ψ ≤ (m:ℝ) * ψ :=
      mul_le_mul_of_nonneg_left hlogψ_le (le_of_lt hmpos)
    have h2 : (m:ℝ) * ψ ≤ (n:ℝ) * ψ := mul_le_mul_of_nonneg_right hmnR hψnn
    linarith
  -- decompose the logarithm of the product
  have hlog : Real.log (9 * (m:ℝ) * (d:ℝ)^2)
      = Real.log 9 + Real.log (m:ℝ) + 2 * Real.log (d:ℝ) := by
    have hm0 : (m:ℝ) ≠ 0 := ne_of_gt hmpos
    have hd0 : ((d:ℝ)^2) ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) hd0, Real.log_mul (by norm_num) hm0, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  -- reduce the quadratic tail
  have key : 6*M + 12*(n:ℝ)*M + 2*(n:ℝ)*ψ ≤ 22 * (n:ℝ) * ψ * M := by
    have hnψ : (1:ℝ) ≤ (n:ℝ) * ψ := by nlinarith
    have h1 : 6*M ≤ 6*(n:ℝ)*ψ*M := by
      have h : 6*M*1 ≤ 6*M*((n:ℝ)*ψ) := mul_le_mul_of_nonneg_left hnψ (by linarith)
      have he : 6*M*((n:ℝ)*ψ) = 6*(n:ℝ)*ψ*M := by ring
      linarith
    have h2 : 12*(n:ℝ)*M ≤ 12*(n:ℝ)*ψ*M := by
      have h : M*1 ≤ M*ψ := mul_le_mul_of_nonneg_left hψ hMnn
      nlinarith [h]
    have h3 : 2*(n:ℝ)*ψ ≤ 4*(n:ℝ)*ψ*M := by
      have h : (2:ℝ) ≤ 4*M := by linarith
      have h4 : (n:ℝ)*ψ*2 ≤ (n:ℝ)*ψ*(4*M) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (le_of_lt hnpos) hψnn)
      nlinarith [h4]
    linarith
  have key2 : 22 * (n:ℝ) * ψ * M ≤ 64 * (n:ℝ) * ((n:ℝ)+1) * ψ * M := by
    have h : (22:ℝ) ≤ 64 * ((n:ℝ)+1) := by linarith
    have h0 : (0:ℝ) ≤ (n:ℝ) * ψ * M := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h h0]
  nlinarith [hM2, h9, hmlogm, hdlog, hψb, key, key2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.elim_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic elimination step of BW §6 (BW p. 27): the `(n-1)`-variable bound
`C(n-1,d)·M'·P + log Y` is absorbed by the `n`-variable bound `C(n,d)·M·H0·P`,
using `M' ≤ M + log 2 + log Y`, `H0 ≥ 1/d`, `A ≤ H0^m`, `A ≥ d^{-m}`,
`P ≥ A/(H0 d^{n-m})`, `Y ≤ (9md^3)^m A` and `M ≥ max(Xbw n d, log 2)`. -/
theorem elim_arith {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) {d : ℕ} (hd : 1 ≤ d)
    {A H0 P Y M M' : ℝ} (hA : 0 < A) (hH0 : 0 < H0) (hP : 0 < P)
    (hH0d : 1 / (d : ℝ) ≤ H0)
    (hAlo : 1 / (d : ℝ) ^ m ≤ A)
    (hAhi : A ≤ H0 ^ m)
    (hPlow : A / H0 / (d : ℝ) ^ (n - m) ≤ P)
    (hY1 : 1 ≤ Y) (hY : Y ≤ (9 * m * (d : ℝ) ^ 3) ^ m * A)
    (hM : Work.BW.Xbw n d ≤ M) (hM2 : Real.log 2 ≤ M)
    (hM' : M' ≤ M + Real.log 2 + Real.log Y) :
    BakerWustholz.C (n - 1) d * M' * P + Real.log Y ≤ BakerWustholz.C n d * M * H0 * P := by
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmnat : m ≠ 0 := by omega
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMnn : 0 ≤ M := le_trans (le_of_lt hlog2pos) hM2
  -- ## The parameter `ψ := d·A^{1/m}` and its basic properties
  set a : ℝ := Real.log A with ha
  set s : ℝ := a / (m:ℝ) with hs
  set ψ : ℝ := Real.exp s * (d:ℝ) with hψdef
  have hψpos : 0 < ψ := by rw [hψdef]; positivity
  have hexps : Real.exp s = ψ / (d:ℝ) := by rw [hψdef]; field_simp
  have hms : (m:ℝ) * s = a := by rw [hs]; field_simp
  have hAeq : A = ψ^m / (d:ℝ)^m := by
    calc A = Real.exp a := (Real.exp_log hA).symm
      _ = Real.exp ((m:ℝ)*s) := by rw [hms]
      _ = (Real.exp s)^m := Real.exp_nat_mul s m
      _ = (ψ/(d:ℝ))^m := by rw [hexps]
      _ = ψ^m/(d:ℝ)^m := by rw [div_pow]
  have hAeq2 : A = (Real.exp s)^m := by
    rw [hAeq, hψdef, mul_pow]; field_simp
  have hlogA : -((m:ℝ) * Real.log (d:ℝ)) ≤ a := by
    have h1 : Real.log (1 / (d:ℝ)^m) ≤ a := by
      rw [ha]; exact Real.log_le_log (by positivity) hAlo
    have h2 : Real.log (1 / (d:ℝ)^m) = -((m:ℝ) * Real.log (d:ℝ)) := by
      rw [one_div, Real.log_inv, Real.log_pow]
    linarith [h1, h2]
  have hs_ge : -(Real.log (d:ℝ)) ≤ s := by
    rw [hs, le_div_iff₀ hmR]; nlinarith [hlogA]
  have hψ1 : 1 ≤ ψ := by
    have h1 : Real.exp (-(Real.log (d:ℝ))) ≤ Real.exp s := Real.exp_le_exp.mpr hs_ge
    rw [hψdef]
    have h2 : (Real.exp (-(Real.log (d:ℝ)))) * (d:ℝ) ≤ Real.exp s * (d:ℝ) :=
      mul_le_mul h1 le_rfl (le_of_lt hd0) (le_of_lt (Real.exp_pos s))
    rw [Real.exp_neg, Real.exp_log hd0, inv_mul_cancel₀ (ne_of_gt hd0)] at h2
    simpa using h2
  have hexps_le : Real.exp s ≤ H0 := by
    have h1 : (Real.exp s)^m ≤ H0^m := by rw [← hAeq2]; exact hAhi
    exact (pow_le_pow_iff_left₀ (le_of_lt (Real.exp_pos s)) (le_of_lt hH0) hmnat).mp h1
  have hψH0 : ψ ≤ (d:ℝ)*H0 := by
    rw [hψdef]
    calc Real.exp s * (d:ℝ) ≤ H0 * (d:ℝ) := mul_le_mul_of_nonneg_right hexps_le (le_of_lt hd0)
      _ = (d:ℝ) * H0 := by ring
  have hlogψ : Real.log ψ = s + Real.log (d:ℝ) := by
    rw [hψdef, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  -- ## The bound on `log Y`, in the form of `W`
  have hlogY : Real.log Y ≤ (m:ℝ) * Real.log (9 * (m:ℝ) * (d:ℝ)^2) + (m:ℝ) * Real.log ψ := by
    have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
    have h1 : Real.log Y ≤ (m:ℝ) * Real.log (9 * (m:ℝ) * (d:ℝ)^3) + a := by
      have h2 : Real.log Y ≤ Real.log ((9*(m:ℝ)*(d:ℝ)^3)^m * A) := Real.log_le_log hY0 hY
      rw [Real.log_mul (by positivity) (ne_of_gt hA), Real.log_pow] at h2
      rw [← ha] at h2; exact h2
    have h3 : Real.log (9*(m:ℝ)*(d:ℝ)^3) = Real.log (9*(m:ℝ)*(d:ℝ)^2) + Real.log (d:ℝ) := by
      have h4 : (9*(m:ℝ)*(d:ℝ)^3) = (9*(m:ℝ)*(d:ℝ)^2) * (d:ℝ) := by ring
      rw [h4, Real.log_mul (by positivity) (by positivity)]
    have h5 : (m:ℝ) * Real.log ψ = a + (m:ℝ) * Real.log (d:ℝ) := by
      rw [hlogψ, mul_add, hms]
    rw [h3] at h1
    have h6 : (m:ℝ) * (Real.log (9*(m:ℝ)*(d:ℝ)^2) + Real.log (d:ℝ)) + a
        = (m:ℝ) * Real.log (9*(m:ℝ)*(d:ℝ)^2) + (m:ℝ) * Real.log ψ := by
      rw [h5]; ring
    linarith [h1, h6]
  set W : ℝ := M + Real.log 2 + (m:ℝ) * Real.log (9 * (m:ℝ) * (d:ℝ)^2) + (m:ℝ) * Real.log ψ with hW
  have hY_W : Real.log Y ≤ W := by rw [hW]; linarith [hlogY]
  have hM'W : M' ≤ W := by rw [hW]; linarith [hM', hlogY]
  have hWnn : 0 ≤ W := by
    have h1 : (1:ℝ) ≤ 9*(m:ℝ)*(d:ℝ)^2 := by
      have hd2 : (1:ℝ) ≤ (d:ℝ)^2 := one_le_pow₀ hd1
      nlinarith [hm1, hd2]
    have hl : 0 ≤ Real.log (9*(m:ℝ)*(d:ℝ)^2) := Real.log_nonneg h1
    have hlψ : 0 ≤ Real.log ψ := Real.log_nonneg hψ1
    rw [hW]
    linarith [hl, hlψ, hMnn, le_of_lt hlog2pos,
      mul_nonneg (le_of_lt hmR) hl, mul_nonneg (le_of_lt hmR) hlψ]
  -- ## The core numeric estimate `2W ≤ 64 n (n+1) ψ M`
  have hcore : 2*W ≤ 64*(n:ℝ)*((n:ℝ)+1)*ψ*M := by
    have h1 : (n:ℝ)*Real.log n + Real.log d ≤ M := le_trans (elim_Xbw hn hd) hM
    rw [hW]
    exact elim_core hn hm hmn hd hψ1 h1 hM2
  have hMψ : 0 ≤ 64*(n:ℝ)*((n:ℝ)+1)*M := by positivity
  have hcoef : W ≤ 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 := by
    have h1 : 64*(n:ℝ)*((n:ℝ)+1)*ψ*M ≤ 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 := by
      calc 64*(n:ℝ)*((n:ℝ)+1)*ψ*M = (64*(n:ℝ)*((n:ℝ)+1)*M)*ψ := by ring
        _ ≤ (64*(n:ℝ)*((n:ℝ)+1)*M)*((d:ℝ)*H0) := mul_le_mul_of_nonneg_left hψH0 hMψ
        _ = 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 := by ring
    linarith [hcore, h1]
  -- ## The constant `C`
  set Cn : ℝ := BakerWustholz.C n d with hCn
  set Cn1 : ℝ := BakerWustholz.C (n-1) d with hCn1
  have hCstep : 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*Cn1 ≤ Cn := by
    rw [hCn, hCn1]; exact elim_Cstep hn hd
  have hCdom : (d:ℝ)^(n-1) ≤ Cn1 := by rw [hCn1]; exact elim_Cdom hn hd
  have hCn1pos : 0 < Cn1 := by
    have h2 : (1:ℝ) ≤ (d:ℝ)^(n-1) := one_le_pow₀ hd1
    linarith [hCdom, h2]
  -- ## `Pmin`
  set Pmin : ℝ := A / H0 / (d:ℝ)^(n-m) with hPmin
  have hPmin_le : Pmin ≤ P := by rw [hPmin]; exact hPlow
  have hcoef_nn : 0 ≤ 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W := by linarith [hcoef]
  -- ## The key estimate
  have hinvH0 : 1/H0 ≤ (d:ℝ)/ψ := by
    have hpsi_d : ψ/(d:ℝ) ≤ H0 := by
      rw [div_le_iff₀ hd0]; linarith [hψH0]
    have hp : 0 < ψ/(d:ℝ) := by positivity
    have h := one_div_le_one_div_of_le hp hpsi_d
    rwa [one_div_div] at h
  have hH0P : H0 * Pmin = A/(d:ℝ)^(n-m) := by
    rw [hPmin]; field_simp
  have hterm1 : 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0*Pmin
      = (A*(d:ℝ)/(d:ℝ)^(n-m))*(64*(n:ℝ)*((n:ℝ)+1)*M) := by
    have h1 : 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0*Pmin
        = 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*(H0*Pmin) := by ring
    rw [h1, hH0P]; ring
  have hterm2 : W*Pmin ≤ (A*(d:ℝ)/(d:ℝ)^(n-m))*(W/ψ) := by
    have hWA : 0 ≤ W*A/(d:ℝ)^(n-m) := by positivity
    have hdd : Pmin = A/(H0*(d:ℝ)^(n-m)) := by rw [hPmin, div_div]
    calc W*Pmin = (W*A/(d:ℝ)^(n-m)) * (1/H0) := by rw [hdd]; field_simp
      _ ≤ (W*A/(d:ℝ)^(n-m)) * ((d:ℝ)/ψ) := mul_le_mul_of_nonneg_left hinvH0 hWA
      _ = (A*(d:ℝ)/(d:ℝ)^(n-m))*(W/ψ) := by ring
  have hB : A*(d:ℝ)/(d:ℝ)^(n-m) = ψ^m/(d:ℝ)^(n-1) := by
    rw [hAeq]
    have hp : (d:ℝ)^m * (d:ℝ)^(n-m) = (d:ℝ)^n := by rw [← pow_add]; congr 1; omega
    have hp' : (d:ℝ) * (d:ℝ)^(n-1) = (d:ℝ)^n := by rw [← pow_succ']; congr 1; omega
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, hp', hp]
  have hψpow : ψ^(m-1) * ψ = ψ^m := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hprod1 : (A*(d:ℝ)/(d:ℝ)^(n-m))*(64*(n:ℝ)*((n:ℝ)+1)*M - W/ψ)
      = (ψ^(m-1)/(d:ℝ)^(n-1))*(64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W) := by
    rw [hB, ← hψpow]
    field_simp
  have hKey : W ≤ Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * Pmin) := by
    have hstep : (ψ^(m-1)/(d:ℝ)^(n-1))*(64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W)
        ≤ (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * Pmin := by
      have h1 : (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W)*Pmin
          = 64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0*Pmin - W*Pmin := by ring
      rw [h1, hterm1]
      have hA4 : (A*(d:ℝ)/(d:ℝ)^(n-m))*(64*(n:ℝ)*((n:ℝ)+1)*M) - W*Pmin
          ≥ (A*(d:ℝ)/(d:ℝ)^(n-m))*(64*(n:ℝ)*((n:ℝ)+1)*M)
            - (A*(d:ℝ)/(d:ℝ)^(n-m))*(W/ψ) := by linarith [hterm2]
      have hA5 : (A*(d:ℝ)/(d:ℝ)^(n-m))*(64*(n:ℝ)*((n:ℝ)+1)*M)
            - (A*(d:ℝ)/(d:ℝ)^(n-m))*(W/ψ)
          = (ψ^(m-1)/(d:ℝ)^(n-1))*(64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W) := by
        rw [← mul_sub, hprod1]
      rw [← hA5]
      exact hA4
    have hb : 1 ≤ Cn1/(d:ℝ)^(n-1) := by
      rw [one_le_div (by positivity)]; exact hCdom
    have hbψ : 1 ≤ ψ^(m-1) := one_le_pow₀ hψ1
    have hKnn : 0 ≤ 64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W := by linarith [hcore]
    have hmul10 : (1:ℝ) ≤ (Cn1/(d:ℝ)^(n-1)) * ψ^(m-1) := by
      have h1 : (1:ℝ) * 1 ≤ (Cn1/(d:ℝ)^(n-1)) * ψ^(m-1) :=
        mul_le_mul hb hbψ (by norm_num) (by linarith [hb])
      simpa using h1
    have hmul : (1:ℝ) * (64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W)
        ≤ (Cn1/(d:ℝ)^(n-1)) * ψ^(m-1) * (64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W) :=
      mul_le_mul_of_nonneg_right hmul10 hKnn
    have hK : W ≤ 64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W := by linarith [hcore]
    have h2 : (Cn1/(d:ℝ)^(n-1)) * ψ^(m-1) * (64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W)
        = Cn1 * ((ψ^(m-1)/(d:ℝ)^(n-1))*(64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W)) := by
      field_simp
    rw [h2] at hmul
    calc W ≤ (64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W) := hK
      _ ≤ Cn1 * ((ψ^(m-1)/(d:ℝ)^(n-1))*(64*(n:ℝ)*((n:ℝ)+1)*M*ψ - W)) := by
          linarith [hmul]
      _ ≤ Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * Pmin) :=
          mul_le_mul_of_nonneg_left hstep (le_of_lt hCn1pos)
  -- ## Final assembly
  have hstep1 : Cn1 * (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0) * P ≤ Cn * M * H0 * P := by
    have h := mul_le_mul_of_nonneg_right hCstep (by positivity : (0:ℝ) ≤ M*H0*P)
    calc Cn1 * (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0) * P
        = (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*Cn1) * (M*H0*P) := by ring
      _ ≤ Cn * (M*H0*P) := h
      _ = Cn * M * H0 * P := by ring
  have hstep2 : Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * P)
      ≤ Cn1 * (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0) * P := by
    have h1 : Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * P)
        = Cn1 * (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0) * P - Cn1 * W * P := by ring
    have h2 : 0 ≤ Cn1 * W * P := by positivity
    linarith [h1, h2]
  have hstep3 : Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * Pmin)
      ≤ Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * P) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hCn1pos)
    exact mul_le_mul_of_nonneg_left hPmin_le hcoef_nn
  have hsharp : Cn1 * W * P + W ≤ Cn * M * H0 * P := by
    have heq : Cn1 * W * P
        = Cn1 * (64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0) * P
          - Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * P) := by ring
    have hlow : W ≤ Cn1 * ((64*(n:ℝ)*((n:ℝ)+1)*(d:ℝ)*M*H0 - W) * P) :=
      le_trans hKey hstep3
    linarith [heq, hlow, hstep1]
  have hM'P : Cn1 * M' * P ≤ Cn1 * W * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM'W (le_of_lt hCn1pos)) (le_of_lt hP)
  linarith [hsharp, hM'P, hY_W]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logindep_reduction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# logindep_reduction — BW §6 (p. 26–27); 2–3k lines, medium risk

**Claim.** If the principal logs are ℚ-dependent, then `BWHolds φ α` follows from `BWHolds`
for fewer logs.

**Steps.**
1. **Fallback.** As in `bw_independent` step 2, reduce to primitive `b₀` with `H ≥ X(n,d)`,
   using `liouville_logForm`.
2. **Small relation.** Take a minimal dependent subset `{1..m}` (after reindexing), and order
   it so that `h'(α_m)` is maximal in it. `small_relation` gives `y` with all `yᵢ ≠ 0`,
   `∑yᵢℓᵢ = 0`, and `Y = max|yᵢ| ≤ (9md³)^m∏h'`.
   * The case `α_i = 1` (`ℓᵢ = 0`) is included, with `m = 1`.
3. **Eliminate `α_m`.** Set `b⁽ᵐ⁾ = y_m b₀ - b₀ₘ y`. Then `lam(b⁽ᵐ⁾) = y_m Λ₀ ≠ 0`, and the
   `m`-th coordinate vanishes, so this is a form in `n-1` logs.
4. **Apply `IH` at `n-1`** with `B' = max(2, 2YB)`.
5. **Arithmetic (BW p. 27).**
   * `max(log B', 1/d)/h'(α_m) ≤ d(H + 3m log(9md))`. This uses `h'(α_m) ≥ 1/d`,
     `log x/x ≤ 1/e`, and `H ≥ log(9md)`.
   * `log|y_m| ≤ 3md^m H∏h'`.
   * `(3m+1)dC(n-1,d) + 3md^m ≤ C(n,d)`. This holds with large room, because
     `C(n,d)/C(n-1,d) ≥ 32(n+1)nd`.
-/

namespace Work.BW

open Complex
open BakerWustholz

/-! ## Auxiliary lemmas -/

/-- The modified height is at least `1/d`. -/
lemma bwDuplicate989_one_div_finrank_le_modifiedHeight {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (β : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ modifiedHeight φ β := by
  simp only [BakerWustholz.modifiedHeight]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Reindexing identity for the extension of a relation `y` supported along an injective `e`. -/
lemma sum_extend {n m : ℕ} (e : Fin m → Fin n) (he : Function.Injective e) (y : Fin m → ℤ)
    (F : Fin n → ℂ) :
    (∑ i : Fin n, (((∑ j : Fin m, if e j = i then y j else 0) : ℤ) : ℂ) * F i)
      = ∑ j : Fin m, (y j : ℂ) * F (e j) := by
  have h1 : ∀ i : Fin n, (((∑ j : Fin m, if e j = i then y j else 0) : ℤ) : ℂ)
      = ∑ j : Fin m, (if e j = i then (y j : ℂ) else 0) := by
    intro i
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : e j = i <;> simp [h]
  calc (∑ i : Fin n, (((∑ j : Fin m, if e j = i then y j else 0) : ℤ) : ℂ) * F i)
      = ∑ i : Fin n, (∑ j : Fin m, (if e j = i then (y j : ℂ) else 0)) * F i :=
        Finset.sum_congr rfl fun i _ => by rw [h1 i]
    _ = ∑ i : Fin n, ∑ j : Fin m, (if e j = i then (y j : ℂ) else 0) * F i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
    _ = ∑ j : Fin m, ∑ i : Fin n, (if e j = i then (y j : ℂ) else 0) * F i :=
        Finset.sum_comm
    _ = ∑ j : Fin m, (y j : ℂ) * F (e j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : (∑ i : Fin n, (if e j = i then (y j : ℂ) else 0) * F i)
            = ∑ i : Fin n, (if e j = i then (y j : ℂ) * F i else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : e j = i <;> simp [h]
        rw [h2, Finset.sum_ite_eq]
        simp

/-- Elimination of one logarithm. -/
lemma elim_identity {n : ℕ} (Yext bvec : Fin n → ℤ) (i0 : Fin n) (F : Fin n → ℂ)
    (hrel : ∑ i : Fin n, (Yext i : ℂ) * F i = 0) :
    (∑ i ∈ Finset.univ.erase i0, (((Yext i0 * bvec i - bvec i0 * Yext i : ℤ)) : ℂ) * F i)
      = (Yext i0 : ℂ) * ∑ i : Fin n, (bvec i : ℂ) * F i := by
  have hterm : ∀ i : Fin n, (((Yext i0 * bvec i - bvec i0 * Yext i : ℤ)) : ℂ) * F i
      = (Yext i0 : ℂ) * ((bvec i : ℂ) * F i) - (bvec i0 : ℂ) * ((Yext i : ℂ) * F i) := by
    intro i; push_cast; ring
  have hfull : (∑ i : Fin n, (((Yext i0 * bvec i - bvec i0 * Yext i : ℤ)) : ℂ) * F i)
      = (Yext i0 : ℂ) * ∑ i : Fin n, (bvec i : ℂ) * F i := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hrel]
    ring
  have hzero : (((Yext i0 * bvec i0 - bvec i0 * Yext i0 : ℤ)) : ℂ) * F i0 = 0 := by
    rw [show (Yext i0 * bvec i0 - bvec i0 * Yext i0 : ℤ) = 0 from by ring]
    simp
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => (((Yext i0 * bvec i - bvec i0 * Yext i : ℤ)) : ℂ) * F i) (Finset.mem_univ i0)
  rw [hzero, add_zero] at h
  rw [h, hfull]

/-- If `n ≤ 1` then any linear form with zero ... -/

theorem logindep_reduction {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (hdep : ¬ LinearIndependent ℚ (fun i => Complex.log (φ (α i))))
    (IH : ∀ m < n, ∀ β : Fin m → K, (∀ i, β i ≠ 0) → BWHolds φ β) :
    BWHolds φ α := by
  classical
  intro b B hB hbB hΛ
  have hφα : ∀ i, φ (α i) ≠ 0 := fun i h => hα i (φ.injective (by rw [h, map_zero]))
  set d : ℕ := Module.finrank ℚ K with hd
  have hd1 : 1 ≤ d := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  -- the maximal coefficient
  set β : ℕ := Finset.univ.sup (fun i : Fin n => (b i).natAbs) with hβ
  have hβval : β = Finset.univ.sup (fun i : Fin n => (b i).natAbs) := hβ
  have hβb : ∀ i, (b i).natAbs ≤ β := fun i => by
    rw [hβval]
    exact Finset.le_sup (f := fun i : Fin n => (b i).natAbs) (Finset.mem_univ i)
  have hβB : β ≤ B := by
    rw [hβval]; exact Finset.sup_le fun i _ => hbB i
  have hlogB : Real.log 2 ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hlogβB : Real.log (β : ℝ) ≤ Real.log (B : ℝ) := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hB))
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hβB)
  have hlogβ : Real.log (β : ℝ) ≤ hL b d := by
    simp only [hL, hβval]
    exact le_max_left _ _
  -- the case `n ≤ 1`
  have hsmall : n ≤ 1 → lam φ α b = 0 := by
    intro hn
    haveI : Subsingleton (Fin n) := ⟨fun a b => by
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (by omega)⟩
    have hzero : ∀ i : Fin n, Complex.log (φ (α i)) = 0 := by
      intro i
      by_contra hne
      apply hdep
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h1 : g j • Complex.log (φ (α j)) = 0 := by
        have h2 := hg
        rw [Finset.sum_eq_single j] at h2
        · exact h2
        · intro b _ hb
          exact absurd (Subsingleton.elim b j) hb
        · intro h
          exact absurd (Finset.mem_univ j) h
      rcases smul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd (by rwa [Subsingleton.elim j i] at h2) hne
    simp [lam, hzero]
  by_cases hn2 : 2 ≤ n
  · have hn1 : 1 ≤ n := by omega
    by_cases hcase : hL b d < Xbw n d
    · -- ============ FALLBACK (Liouville) ============
      have hliou := liouville_logForm φ α hα (fun i => Complex.log (φ (α i)))
        (fun i => Complex.exp_log (hφα i)) b (by simpa [lam] using hΛ)
      rw [← hd] at hliou
      have hPpos : 0 < ∏ i : Fin n, modifiedHeight φ (α i) :=
        Finset.prod_pos fun i _ =>
          lt_of_lt_of_le (one_div_pos.mpr hdpos) (bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
      have hPlow : (1 : ℝ) / (d : ℝ) ^ n ≤ ∏ i : Fin n, modifiedHeight φ (α i) := by
        have h1 : ∏ i : Fin n, (1 / (d : ℝ)) ≤ ∏ i : Fin n, modifiedHeight φ (α i) :=
          Finset.prod_le_prod (fun i _ => le_of_lt (one_div_pos.mpr hdpos))
            (fun i _ => bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
        simpa [one_div, inv_pow] using h1
      have hβ1 : 1 ≤ β := by
        obtain ⟨i, hi⟩ : ∃ i : Fin n, b i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hΛ (by simp [lam, h])
        exact le_trans (Int.natAbs_pos.mpr hi) (hβb i)
      have hsum1 : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
          ≤ (β : ℝ) * ∑ i : Fin n, Height.logHeight₁ (α i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hβb i) (Height.zero_le_logHeight₁ _)
      have hsum2 : (∑ i : Fin n, Height.logHeight₁ (α i))
          ≤ (d : ℝ) * ∑ i : Fin n, modifiedHeight φ (α i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h : Height.logHeight₁ (α i) / (d : ℝ) ≤ modifiedHeight φ (α i) := le_max_left _ _
        have h2 : Height.logHeight₁ (α i) = (d : ℝ) * (Height.logHeight₁ (α i) / (d : ℝ)) := by
          field_simp
        rw [h2]
        exact mul_le_mul_of_nonneg_left h (le_of_lt hdpos)
      have hper : ∀ i : Fin n, modifiedHeight φ (α i)
          ≤ (d : ℝ) ^ (n - 1) * ∏ j : Fin n, modifiedHeight φ (α j) := by
        intro i
        have hmul : modifiedHeight φ (α i) * (∏ j ∈ Finset.univ.erase i, modifiedHeight φ (α j))
            = ∏ j : Fin n, modifiedHeight φ (α j) :=
          Finset.mul_prod_erase Finset.univ (fun j => modifiedHeight φ (α j)) (Finset.mem_univ i)
        have hle : (1 / (d : ℝ)) ^ (n - 1)
            ≤ ∏ j ∈ Finset.univ.erase i, modifiedHeight φ (α j) := by
          have h1 : ∏ j ∈ Finset.univ.erase i, (1 / (d : ℝ))
              ≤ ∏ j ∈ Finset.univ.erase i, modifiedHeight φ (α j) :=
            Finset.prod_le_prod (fun j _ => le_of_lt (one_div_pos.mpr hdpos))
              (fun j _ => bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
          have h2 : (Finset.univ.erase i).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rwa [Finset.prod_const, h2] at h1
        have hpos : 0 ≤ modifiedHeight φ (α i) :=
          le_trans (le_of_lt (one_div_pos.mpr hdpos)) (bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
        have h3 : modifiedHeight φ (α i) * ((1 / (d : ℝ)) ^ (n - 1))
            ≤ modifiedHeight φ (α i) * ∏ j ∈ Finset.univ.erase i, modifiedHeight φ (α j) :=
          mul_le_mul_of_nonneg_left hle hpos
        rw [hmul] at h3
        have h4 : modifiedHeight φ (α i)
            = (d : ℝ) ^ (n - 1) * (modifiedHeight φ (α i) * (1 / (d : ℝ)) ^ (n - 1)) := by
          have hpow : (d : ℝ) ^ (n - 1) * (1 / (d : ℝ)) ^ (n - 1) = 1 := by
            rw [← mul_pow, mul_one_div, div_self (ne_of_gt hdpos), one_pow]
          rw [show (d : ℝ) ^ (n - 1) * (modifiedHeight φ (α i) * (1 / (d : ℝ)) ^ (n - 1))
              = modifiedHeight φ (α i) * ((d : ℝ) ^ (n - 1) * (1 / (d : ℝ)) ^ (n - 1))
              from by ring, hpow, mul_one]
        rw [h4]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have hsum3 : (∑ i : Fin n, modifiedHeight φ (α i))
          ≤ (n : ℝ) * (d : ℝ) ^ (n - 1) * ∏ i : Fin n, modifiedHeight φ (α i) := by
        calc (∑ i : Fin n, modifiedHeight φ (α i))
            ≤ ∑ _i : Fin n, (d : ℝ) ^ (n - 1) * ∏ j : Fin n, modifiedHeight φ (α j) :=
              Finset.sum_le_sum fun i _ => hper i
          _ = (n : ℝ) * (d : ℝ) ^ (n - 1) * ∏ j : Fin n, modifiedHeight φ (α j) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hsum : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
          ≤ (n : ℝ) * (β : ℝ) * (d : ℝ) ^ n * ∏ i : Fin n, modifiedHeight φ (α i) := by
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := le_of_lt hdpos
        have hβ0 : (0 : ℝ) ≤ (β : ℝ) := by positivity
        calc (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
            ≤ (β : ℝ) * ∑ i : Fin n, Height.logHeight₁ (α i) := hsum1
          _ ≤ (β : ℝ) * ((d : ℝ) * ∑ i : Fin n, modifiedHeight φ (α i)) :=
              mul_le_mul_of_nonneg_left hsum2 hβ0
          _ ≤ (β : ℝ) * ((d : ℝ) * ((n : ℝ) * (d : ℝ) ^ (n - 1)
                * ∏ i : Fin n, modifiedHeight φ (α i))) := by
              refine mul_le_mul_of_nonneg_left ?_ hβ0
              exact mul_le_mul_of_nonneg_left hsum3 hd0
          _ = (n : ℝ) * (β : ℝ) * (d : ℝ) ^ n * ∏ i : Fin n, modifiedHeight φ (α i) := by
              have hdn : (d : ℝ) ^ (n - 1) * (d : ℝ) = (d : ℝ) ^ n := by
                rw [← pow_succ, Nat.sub_add_cancel hn1]
              rw [← hdn]
              ring
      have harith := fallback_arith hn1 hd1 (β := (β : ℝ))
        (M := max (Real.log (B : ℝ)) (1 / (d : ℝ)))
        (P := ∏ i : Fin n, modifiedHeight φ (α i))
        (by exact_mod_cast hβ1)
        (le_of_lt (lt_of_le_of_lt hlogβ hcase))
        (le_trans hlogβB (le_max_left _ _))
        (le_trans hlogB (le_max_left _ _))
        hPpos hPlow
      have hliou' : Real.log ‖lam φ α b‖
          ≥ -(∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
            - (d : ℝ) * Real.log 2 := by
        simpa only [lam] using hliou
      have hgoal : Real.log ‖lam φ α b‖
          ≥ -(BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
              * ∏ i : Fin n, modifiedHeight φ (α i)) := by
        have h2 : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i)) + (d : ℝ) * Real.log 2
            ≤ BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
              * ∏ i : Fin n, modifiedHeight φ (α i) := by linarith
        linarith
      exact hgoal
    · -- ============ MAIN CASE ============
      have hHle : hL b d ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) := by
        simp only [hL]
        rw [← hβval]
        exact max_le_max hlogβB le_rfl
      have hMX : Xbw n d ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) :=
        le_trans (not_lt.mp hcase) hHle
      obtain ⟨m, hm1, e, heinj, hdep_e, hind_e⟩ :=
        minimal_dependent (fun i => Complex.log (φ (α i))) hdep
      have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective e heinj
      set βf : Fin m → K := fun j => α (e j) with hβf
      set ℓf : Fin m → ℂ := fun j => Complex.log (φ (βf j)) with hℓf
      have hβne : ∀ j, βf j ≠ 0 := fun j => hα (e j)
      have hℓexp : ∀ j, Complex.exp (ℓf j) = φ (βf j) := by
        intro j
        rw [hℓf, hβf]
        exact Complex.exp_log (hφα (e j))
      have hdepf : ¬ LinearIndependent ℚ ℓf := hdep_e
      have hminf : ∀ j : Fin m, LinearIndependent ℚ (fun i : {i : Fin m // i ≠ j} => ℓf i) :=
        hind_e
      obtain ⟨y, hyne, hyrel, hybd⟩ := small_relation φ βf hβne ℓf hℓexp hdepf hminf
      -- maximise the modified height
      obtain ⟨j0, -, hj0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun j => hmod (βf j) (ℓf j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set i0 : Fin n := e j0 with hi0
      -- the extended relation
      set Yext : Fin n → ℤ := fun i => ∑ j : Fin m, if e j = i then y j else 0 with hYext
      have hYe : ∀ j : Fin m, Yext (e j) = y j := by
        intro j
        show (∑ j' : Fin m, if e j' = e j then y j' else 0) = y j
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp only [if_neg (fun h => hj' (heinj h))]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      set Ymax : ℕ := Finset.univ.sup (fun j : Fin m => (y j).natAbs) with hYmax
      have hYmax_ge : ∀ j : Fin m, (y j).natAbs ≤ Ymax := fun j => by
        rw [hYmax]
        exact Finset.le_sup (f := fun j : Fin m => (y j).natAbs) (Finset.mem_univ j)
      have hYmax1 : 1 ≤ Ymax := le_trans (Int.natAbs_pos.mpr (hyne j0)) (hYmax_ge j0)
      have hYext_abs : ∀ i : Fin n, (Yext i).natAbs ≤ Ymax := by
        intro i
        by_cases h : ∃ j : Fin m, e j = i
        · obtain ⟨j, rfl⟩ := h
          rw [hYe j]
          exact hYmax_ge j
        · push_neg at h
          have h0 : Yext i = 0 := by
            rw [hYext]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [h j]
          rw [h0]
          simp
      have hYext_ne : Yext i0 ≠ 0 := by
        rw [hi0, hYe j0]
        exact hyne j0
      have hrel : (∑ i : Fin n, (Yext i : ℂ) * Complex.log (φ (α i))) = 0 := by
        rw [sum_extend e heinj y (fun i => Complex.log (φ (α i)))]
        simpa [hℓf, hβf] using hyrel
      have helim : (∑ i ∈ Finset.univ.erase i0,
            (((Yext i0 * b i - b i0 * Yext i : ℤ)) : ℂ) * Complex.log (φ (α i)))
          = (Yext i0 : ℂ) * lam φ α b := by
        have h1 : lam φ α b = ∑ i : Fin n, (b i : ℂ) * Complex.log (φ (α i)) := rfl
        rw [h1]
        exact elim_identity Yext b i0 (fun i => Complex.log (φ (α i))) hrel
      -- the complement and its reindexing
      set C' : Finset (Fin n) := Finset.univ.erase i0 with hC'
      have hC'card : C'.card = n - 1 := by
        rw [hC', Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
          Fintype.card_fin]
      have hcard : Fintype.card {i : Fin n // i ∈ C'} = n - 1 := by
        rw [Fintype.card_coe, hC'card]
      set e' : Fin (n - 1) ≃ {i : Fin n // i ∈ C'} :=
        ((Fintype.equivFin {i : Fin n // i ∈ C'}).trans (finCongr hcard)).symm with he'
      set β2 : Fin (n - 1) → K := fun k => α (e' k).1 with hβ2
      set b2 : Fin (n - 1) → ℤ := fun k => Yext i0 * b (e' k).1 - b i0 * Yext (e' k).1 with hb2
      set B2 : ℕ := max 2 (2 * B * Ymax) with hB2
      have hβ2ne : ∀ k, β2 k ≠ 0 := fun k => hα _
      have hB22 : 2 ≤ B2 := by rw [hB2]; exact le_max_left _ _
      have hb2B : ∀ k, (b2 k).natAbs ≤ B2 := by
        intro k
        rw [hb2, hB2]
        refine le_trans ?_ (le_max_right 2 (2 * B * Ymax))
        have h4 : (Yext i0).natAbs ≤ Ymax := hYext_abs i0
        have h5 : (Yext (e' k).1).natAbs ≤ Ymax := hYext_abs _
        have h6 : (b (e' k).1).natAbs ≤ B := hbB _
        have h7 : (b i0).natAbs ≤ B := hbB _
        calc (Yext i0 * b (e' k).1 - b i0 * Yext (e' k).1).natAbs
            ≤ (Yext i0 * b (e' k).1).natAbs + (b i0 * Yext (e' k).1).natAbs :=
              Int.natAbs_sub_le _ _
          _ = (Yext i0).natAbs * (b (e' k).1).natAbs + (b i0).natAbs * (Yext (e' k).1).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul]
          _ ≤ Ymax * B + B * Ymax := add_le_add (Nat.mul_le_mul h4 h6) (Nat.mul_le_mul h7 h5)
          _ = 2 * B * Ymax := by ring
      have hlam2 : lam φ β2 b2 = (Yext i0 : ℂ) * lam φ α b := by
        have h1 : (∑ i ∈ Finset.univ.erase i0,
              (((Yext i0 * b i - b i0 * Yext i : ℤ)) : ℂ) * Complex.log (φ (α i)))
            = ∑ i ∈ C', (((Yext i0 * b i - b i0 * Yext i : ℤ)) : ℂ) * Complex.log (φ (α i)) := by
          rw [hC']
        calc lam φ β2 b2
            = ∑ k : Fin (n - 1), (b2 k : ℂ) * Complex.log (φ (β2 k)) := rfl
          _ = ∑ i : {i : Fin n // i ∈ C'},
                (((Yext i0 * b i.1 - b i0 * Yext i.1 : ℤ)) : ℂ) * Complex.log (φ (α i.1)) := by
              refine Fintype.sum_equiv e' _ _ fun k => ?_
              simp only [hβ2, hb2]
          _ = ∑ i ∈ C', (((Yext i0 * b i - b i0 * Yext i : ℤ)) : ℂ) * Complex.log (φ (α i)) := by
              conv_lhs => rw [← Finset.attach_eq_univ (s := C')]
              exact Finset.sum_attach C'
                (fun i : Fin n =>
                  (((Yext i0 * b i - b i0 * Yext i : ℤ)) : ℂ) * Complex.log (φ (α i)))
          _ = (Yext i0 : ℂ) * lam φ α b := by rw [← h1]; exact helim
      have hne2 : lam φ β2 b2 ≠ 0 := by
        rw [hlam2]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hYext_ne) hΛ
      -- reindex the IH
      have hIH2 := IH (n - 1) (by omega) β2 hβ2ne b2 B2 hB22 hb2B hne2
      rw [← hd] at hIH2
      -- product bookkeeping
      have hP_eq : (∏ k : Fin (n - 1), modifiedHeight φ (β2 k))
          = ∏ i ∈ C', modifiedHeight φ (α i) := by
        have h1 : (∏ k : Fin (n - 1), modifiedHeight φ (β2 k))
            = ∏ i : {i : Fin n // i ∈ C'}, modifiedHeight φ (α i.1) := by
          refine Fintype.prod_equiv e' _ _ fun k => ?_
          simp only [hβ2]
        rw [h1]
        conv_lhs => rw [← Finset.attach_eq_univ (s := C')]
        exact Finset.prod_attach C' (fun i : Fin n => modifiedHeight φ (α i))
      have hprod_split : (∏ i : Fin n, modifiedHeight φ (α i))
          = modifiedHeight φ (α i0) * ∏ i ∈ C', modifiedHeight φ (α i) := by
        rw [hC']
        exact (Finset.mul_prod_erase Finset.univ (fun i => modifiedHeight φ (α i))
          (Finset.mem_univ i0)).symm
      have hmax' : ∀ j : Fin m, modifiedHeight φ (α (e j)) ≤ modifiedHeight φ (α (e j0)) :=
        fun j => by
          simpa only [modifiedHeight, hmod, hℓf, hβf] using hj0max j (Finset.mem_univ j)
      have hPDB := prod_drop_bounds (n := n) (m := m) (d := d) hm1 hd1
        (fun i => modifiedHeight φ (α i))
        (fun i => bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
        e heinj j0 hmax'
      obtain ⟨hAlo, hAhi, hH0d, hPlow⟩ := hPDB
      -- the positivity and bound prerequisites for the arithmetic lemma
      have hA'pos : 0 < ∏ j : Fin m, modifiedHeight φ (βf j) :=
        Finset.prod_pos fun j _ =>
          lt_of_lt_of_le (one_div_pos.mpr hdpos) (bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
      have hH0'pos : 0 < modifiedHeight φ (α i0) :=
        lt_of_lt_of_le (one_div_pos.mpr hdpos) (bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
      have hP'pos : 0 < ∏ k : Fin (n - 1), modifiedHeight φ (β2 k) :=
        Finset.prod_pos fun k _ =>
          lt_of_lt_of_le (one_div_pos.mpr hdpos) (bwDuplicate989_one_div_finrank_le_modifiedHeight φ _)
      have hYle1 : 1 ≤ (Ymax : ℝ) := by exact_mod_cast hYmax1
      obtain ⟨j1, -, hj1⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m))
        (f := fun j => (y j).natAbs) ⟨j0, Finset.mem_univ j0⟩
      have hYbd : (Ymax : ℝ) ≤ (9 * (m : ℝ) * (d : ℝ) ^ 3) ^ m * ∏ j : Fin m,
          modifiedHeight φ (βf j) := by
        have h1 : (Ymax : ℝ) = ((y j1).natAbs : ℝ) := by
          rw [hYmax, hj1]
        rw [h1]
        rw [← hd] at hybd
        simpa only [modifiedHeight, hmod, hℓf] using hybd j1
      have hXY : Xbw n d ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) := hMX
      have hM2 : Real.log 2 ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) :=
        le_trans hlogB (le_max_left _ _)
      have hM'le : max (Real.log ((B2 : ℕ) : ℝ)) (1 / (d : ℝ))
          ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) + Real.log 2 + Real.log (Ymax : ℝ) := by
        have hBY : 2 * B * Ymax = B2 := by
          rw [hB2]
          refine (max_eq_right ?_).symm
          have h1 : 1 ≤ B * Ymax :=
            Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          calc 2 = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * (B * Ymax) := Nat.mul_le_mul_left 2 h1
            _ = 2 * B * Ymax := by ring
        have hlogB2 : Real.log ((B2 : ℕ) : ℝ)
            = Real.log 2 + Real.log (B : ℝ) + Real.log (Ymax : ℝ) := by
          have h3 : ((B2 : ℕ) : ℝ) = 2 * (B : ℝ) * (Ymax : ℝ) := by
            rw [← hBY]; push_cast; ring
          rw [h3, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity)]
        have h1 : Real.log ((B2 : ℕ) : ℝ)
            ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) + Real.log 2 + Real.log (Ymax : ℝ) := by
          rw [hlogB2]
          linarith [le_max_left (Real.log (B : ℝ)) (1 / (d : ℝ))]
        have h2 : 1 / (d : ℝ)
            ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) + Real.log 2 + Real.log (Ymax : ℝ) := by
          have h3 : (1 : ℝ) / (d : ℝ) ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) :=
            le_max_right _ _
          have h4 : (0 : ℝ) ≤ Real.log 2 + Real.log (Ymax : ℝ) :=
            add_nonneg (le_of_lt (Real.log_pos (by norm_num)))
              (Real.log_nonneg (by exact_mod_cast hYmax1))
          linarith
        exact max_le h1 h2
      -- convert the product bounds to the vocabulary of `elim_arith`
      have hAlo' : 1 / (d : ℝ) ^ m ≤ ∏ j : Fin m, modifiedHeight φ (βf j) := by
        rw [one_div, ← inv_pow, ← one_div]
        exact hAlo
      have hAhi' : (∏ j : Fin m, modifiedHeight φ (βf j))
          ≤ (modifiedHeight φ (α i0)) ^ m := by
        rw [hi0]
        exact hAhi
      have hH0d' : 1 / (d : ℝ) ≤ modifiedHeight φ (α i0) := by
        rw [hi0]
        exact hH0d
      have hPlow' : (∏ j : Fin m, modifiedHeight φ (βf j)) / modifiedHeight φ (α i0)
            / (d : ℝ) ^ (n - m) ≤ ∏ k : Fin (n - 1), modifiedHeight φ (β2 k) := by
        rw [hP_eq, hC', hi0]
        exact hPlow
      have harith := elim_arith hn2 hm1 hmn hd1 hA'pos hH0'pos hP'pos hH0d' hAlo' hAhi' hPlow'
        hYle1 hYbd hXY hM2 hM'le
      -- conclude
      have hnorm : ‖lam φ β2 b2‖ = ((Yext i0).natAbs : ℝ) * ‖lam φ α b‖ := by
        rw [hlam2, Complex.norm_mul]
        congr 1
        rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      have hlog : Real.log ‖lam φ β2 b2‖
          = Real.log ((Yext i0).natAbs : ℝ) + Real.log ‖lam φ α b‖ := by
        rw [hnorm, Real.log_mul]
        · positivity
        · exact norm_ne_zero_iff.mpr hΛ
      have hYlog : Real.log ((Yext i0).natAbs : ℝ) ≤ Real.log (Ymax : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast hYext_abs i0
      have hIH3 : Real.log ‖lam φ β2 b2‖ ≥
          -(BakerWustholz.C (n - 1) d * max (Real.log ((B2 : ℕ) : ℝ)) (1 / (d : ℝ))
            * ∏ k : Fin (n - 1), modifiedHeight φ (β2 k)) := hIH2
      have hfin : Real.log ‖lam φ α b‖ ≥ -(BakerWustholz.C n d
          * max (Real.log (B : ℝ)) (1 / (d : ℝ)) * ∏ i : Fin n, modifiedHeight φ (α i)) := by
        have h1 : -(BakerWustholz.C (n - 1) d * max (Real.log ((B2 : ℕ) : ℝ)) (1 / (d : ℝ))
              * ∏ k : Fin (n - 1), modifiedHeight φ (β2 k)) - Real.log (Ymax : ℝ)
            ≥ -(BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
              * (modifiedHeight φ (α i0)) * (∏ k : Fin (n - 1), modifiedHeight φ (β2 k))) := by
          linarith
        have h2 : BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
              * (modifiedHeight φ (α i0)) * (∏ k : Fin (n - 1), modifiedHeight φ (β2 k))
            = BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
              * ∏ i : Fin n, modifiedHeight φ (α i) := by
          rw [hprod_split, hP_eq]
          ring
        linarith [hlog, hYlog, hIH3]
      exact hfin
  · exfalso
    exact hΛ (hsmall (by omega))

end Work.BW

end

/- SOURCE: Submission.Work.BW.Main -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Baker–Wüstholz for every length `n`, by strong induction on `n`: the ℚ-independent case is
`bw_independent` (BW §§7–21), the dependent case is `logindep_reduction` (BW §6). -/
theorem bw_holds {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) :
    ∀ (n : ℕ) (α : Fin n → K), (∀ i, α i ≠ 0) → BWHolds φ α := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro α hα
    by_cases h : LinearIndependent ℚ (fun i => Complex.log (φ (α i)))
    · exact bw_independent φ α hα h (fun m hm β hβ => IH m hm β hβ)
    · exact logindep_reduction φ α hα h (fun m hm β hβ => IH m hm β hβ)

end Work.BW

end

/- SOURCE: Submission -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Complex

namespace Submission

theorem bakerWustholz_linearForms_logs {n : ℕ} (hn : 0 < n)
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (b : Fin n → ℤ) {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B)
    (hΛ_ne_zero : (∑ i, (b i : ℂ) * Complex.log (φ (α i))) ≠ 0) :
    Real.log ‖∑ i, (b i : ℂ) * Complex.log (φ (α i))‖
      ≥ -(BakerWustholz.C n (Module.finrank ℚ K)
          * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) :=
  Work.BW.bw_holds φ n α hα b B hB hbB hΛ_ne_zero

end Submission

end
