/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
/-
Copyright (c) 2024 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Compatibility lemmas copied from Mathlib commit
5e0c4e5239cb0a2d86d68a884bf52cfd963fce22, adapted to pinned Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Mathematical statements unchanged.
Sources: Algebra/Polynomial/HasseDeriv.lean and
NumberTheory/NumberField/Completion/FinitePlace.lean.
-/
module
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
@[expose] public section

namespace Polynomial
@[simp] theorem hasseDeriv_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) (p : R[X]) :
    hasseDeriv k (p.map f) = (hasseDeriv k p).map f := by
  ext
  simp [hasseDeriv_coeff]
end Polynomial

open Ideal IsDedekindDomain HeightOneSpectrum WithZeroMulInt WithZero
open scoped WithZero NNReal
namespace NumberField.FinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
lemma equivHeightOneSpectrum_symm_apply_algebraMap
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.1.LiesOver v.1] (x : K) :
    FinitePlace.equivHeightOneSpectrum.symm w (algebraMap K L x) =
      FinitePlace.equivHeightOneSpectrum.symm v x ^
        (w.1.ramificationIdx (𝓞 K) * w.1.inertiaDeg (𝓞 K)) := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, zero_pow]
    exact (mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 K)) (w.asIdeal.inertiaDeg_pos (𝓞 K))).ne'
  simp_rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  rw [← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L v, map_pow,
    WithZeroMulInt.toNNReal_neg_apply _ (by simpa), WithZeroMulInt.toNNReal_neg_apply _ (by simpa),
    ← Ideal.absNorm_pow_inertiaDeg v.1 w.1,
    Ideal.ramificationIdx'_eq_ramificationIdx v.1 w.1 v.ne_bot]
  simp only [Nat.cast_pow, NNReal.coe_zpow, ← zpow_natCast, ← zpow_mul]
  grind
end NumberField.FinitePlace
