/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.SelectiveImports
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
@[expose] public section
open Order

-- Adapted from Mathlib RingTheory/KrullDimension/Basic.lean,
-- Jujian Zhang (2024), Fangming Li and Jujian Zhang; Apache-2.0.
lemma ringKrullDim_eq_bot_iff_subsingleton {R : Type*} [CommSemiring R] :
    ringKrullDim R = ⊥ ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun h ↦ krullDim_eq_bot⟩
  contrapose! h
  exact ne_of_gt ((WithBot.bot_lt_coe (0 : ℕ∞)).trans_le krullDim_nonneg)

lemma zero_le_ringKrullDim_iff_nontrivial {R : Type*} [CommSemiring R] :
    0 ≤ ringKrullDim R ↔ Nontrivial R := by
  contrapose!
  rw [WithBot.lt_zero_iff_eq_bot, ringKrullDim_eq_bot_iff_subsingleton]

-- Adapted from Mathlib RingTheory/Ideal/KrullsHeightTheorem.lean,
-- Andrew Yang (2025), Wanyi He, Jiedong Jiang, Christian Merten,
-- Jingting Wang, Andrew Yang and Shouxin Zhang; Apache-2.0.
lemma Ideal.height_span_le_card_of_span_ne_top {R : Type*} [CommRing R]
    [IsNoetherianRing R] {s : Finset R} (ht : Ideal.span (s : Set R) ≠ ⊤) :
    (Ideal.span (s : Set R)).height ≤ s.card := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes ht
  exact le_trans (Ideal.height_mono hp.1.2)
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp)
