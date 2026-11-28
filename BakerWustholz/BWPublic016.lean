/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic015
public import Mathlib.RingTheory.GradedAlgebra.Radical
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.stabAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary definitions for `Work.BW.stab_closedSub`.

`transl x : MR N →ₐ[ℂ] MR N` is a ℂ-algebra substitution depending on the parameter
`x : Fin (N+1) → ℂ`.  To say that "the coefficients of `transl x F` are polynomials in `x`"
we build the universal substitution `translFam : MR N →ₐ[ℂ] GPoly N`, whose values are
polynomials in the `N+1` group coordinates and whose coefficients lie in `MR N`; evaluating
those coordinates at `x` recovers `transl x`.

For a linear functional `μ` on `MR N` this turns `x ↦ μ (transl x F)` into the honest
polynomial `cruxPoly F μ`; `invSub K q` is the "denominator-cleared" pullback of `q` along
`x ↦ ginv x` inside `G`. -/

namespace Work.BW

/-- Polynomials in the `N + 1` group coordinates `Y₀,…,Y_N`, with coefficients in `MR N`:
the universal target of the substitution defining `transl`. -/
abbrev GPoly (N : ℕ) := MvPolynomial (Fin (N + 1)) (MR N)

/-- Universal graph of the substitution defining `transl`:
`X_{i0} ↦ X_{i0}`, `X_{01} ↦ X_{01} + Y₀X_{00}`, `X_{i+1,1} ↦ Y_{i+1}X_{i+1,1}`,
where `Y` are the group coordinates. -/
noncomputable def gCoord {N : ℕ} (v : Fin (N + 1) × Fin 2) : GPoly N :=
  open Classical in
  if v.2 = 0 then MvPolynomial.C (MvPolynomial.X v : MR N)
  else if v.1 = 0 then
    MvPolynomial.C (MvPolynomial.X v : MR N) +
      MvPolynomial.C (MvPolynomial.X (0, 0) : MR N) * (MvPolynomial.X 0 : GPoly N)
  else MvPolynomial.C (MvPolynomial.X v : MR N) * (MvPolynomial.X v.1 : GPoly N)

/-- The universal substitution: specialising the coordinates `Y` at `x` gives `transl x`. -/
noncomputable def translFam {N : ℕ} : MR N →ₐ[ℂ] GPoly N :=
  MvPolynomial.aeval gCoord

/-- The polynomial in the variables `x` representing `x ↦ μ (transl x F)`. -/
noncomputable def cruxPoly {N : ℕ} (F : MR N) (μ : MR N →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ s ∈ (translFam F).support,
    MvPolynomial.C (μ ((translFam F).coeff s)) *
      s.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ e)

/-- The pullback of `q` along `x ↦ ginv x`, with the `gᵢ⁻¹` cleared by `K` extra powers
of `Y_{i+1}`: `eval g (invSub K q) = (∏ i, (g i.succ)^K) * eval (ginv g) q` on `G`. -/
noncomputable def invSub {N : ℕ} (K : ℕ) (q : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ s ∈ q.support,
    MvPolynomial.C (q.coeff s) * ((-MvPolynomial.X (0 : Fin (N + 1)))^(s 0)) *
      ∏ i : Fin N, (MvPolynomial.X i.succ)^(K - s i.succ)

end Work.BW

end

/- SOURCE: Submission.Work.BW.cruxPolyEval -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `cruxPolyEval`: the crux polynomial really represents `x ↦ μ (τ_x F)`

`cruxPoly F μ` is the polynomial (in the `N+1` group coordinates `Y₀,…,Y_N`) whose
coefficients are the `μ`-images of the coefficients of the universal substitution
`translFam F : GPoly N = MvPolynomial (Fin (N+1)) (MR N)`, and whose monomials are those
coefficients' supports.  The point of the construction is the identity

  `eval x (cruxPoly F μ) = μ (transl x F)`,

i.e. evaluating the polynomial at the point `x` of `G = G_a × G_m^N` recovers the
functional `μ` applied to the translated polynomial `transl x F`.

The proof factors the right hand side through the *same* substitution evaluated in `MR N`:
the `ℂ`-algebra hom `bwLocal711_evx x : GPoly N →ₐ[ℂ] MR N` substitutes the group coordinates by
`C (x i)`.  It sends `translFam F = aeval gCoord F` to `transl x F` (the variable
substitutions `gCoord` and `bwLocal711_uT x` defining `transl` match), and coefficientwise reading off
`μ` commutes with `bwLocal711_evx x` because `μ` is `ℂ`-linear.
-/

namespace Work.BW

/-- The `ℂ`-algebra hom `GPoly N →ₐ[ℂ] MR N` specialising the group coordinates at the point
`x : Fin (N+1) → ℂ`: it is the identity on coefficients (`C c ↦ c`) and sends the coordinate
variable `Y_i` to the constant `C (x i)`. -/
private noncomputable def bwLocal711_evx {N : ℕ} (x : Fin (N + 1) → ℂ) : GPoly N →ₐ[ℂ] MR N :=
  MvPolynomial.aevalTower (AlgHom.id ℂ (MR N)) (fun i => (MvPolynomial.C (x i) : MR N))

private lemma bwLocal711_evx_C {N : ℕ} (x : Fin (N + 1) → ℂ) (c : MR N) :
    bwLocal711_evx x (MvPolynomial.C c) = c := by
  simp [bwLocal711_evx, MvPolynomial.aevalTower_C]

private lemma bwLocal711_evx_X {N : ℕ} (x : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    bwLocal711_evx x (MvPolynomial.X i : GPoly N) = (MvPolynomial.C (x i) : MR N) := by
  simp [bwLocal711_evx, MvPolynomial.aevalTower_X]

/-- The variable substitution defining `transl x`, restated as a named function so that
`transl x = MvPolynomial.aeval (bwLocal711_uT x)` holds by definitional equality. -/
private noncomputable def bwLocal711_uT {N : ℕ} (g : Fin (N + 1) → ℂ) : Fin (N + 1) × Fin 2 → MR N :=
  fun v => if v.2 = 0 then MvPolynomial.X v
    else if v.1 = 0 then MvPolynomial.X v + MvPolynomial.C (g 0) * MvPolynomial.X (0, 0)
    else MvPolynomial.C (g v.1) * MvPolynomial.X v

private lemma bwLocal711_transl_eq_aeval_uT {N : ℕ} (g : Fin (N + 1) → ℂ) :
    transl g = MvPolynomial.aeval (bwLocal711_uT g) := rfl

/-- Unfolding `Finsupp.prod`. -/
private lemma bwLocal711_finsupp_prod_eq {α M N : Type*} [Zero M] [CommMonoid N] (s : α →₀ M)
    (g : α → M → N) : s.prod g = ∏ i ∈ s.support, g i (s i) := rfl

/-- Substituting the group coordinates into `gCoord v` gives the substitution `bwLocal711_uT x v` defining
`transl x`.  This is the pointwise compatibility of the two variable substitutions. -/
private lemma bwLocal711_evx_gCoord {N : ℕ} (x : Fin (N + 1) → ℂ) (v : Fin (N + 1) × Fin 2) :
    bwLocal711_evx x (gCoord v) = bwLocal711_uT x v := by
  obtain ⟨i, b⟩ := v
  fin_cases b
  · simp [gCoord, bwLocal711_uT, bwLocal711_evx]
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [gCoord, bwLocal711_uT, bwLocal711_evx]
      try ring
    · simp [gCoord, bwLocal711_uT, bwLocal711_evx]
      try ring

/-- `bwLocal711_evx x` on a monomial: the coefficient is untouched, the monomial is evaluated at `x`. -/
private lemma bwLocal711_evx_monomial {N : ℕ} (x : Fin (N + 1) → ℂ) (v : Fin (N + 1) →₀ ℕ) (c : MR N) :
    bwLocal711_evx x (MvPolynomial.monomial v c) =
      c * (MvPolynomial.C (v.prod (fun i k => x i ^ k)) : MR N) := by
  rw [MvPolynomial.monomial_eq, map_mul, bwLocal711_evx_C]
  congr 1
  rw [bwLocal711_finsupp_prod_eq, bwLocal711_finsupp_prod_eq,
      map_prod (bwLocal711_evx x) (fun i => (MvPolynomial.X i : GPoly N) ^ v i) v.support]
  rw [show (∏ i ∈ v.support, bwLocal711_evx x ((MvPolynomial.X i : GPoly N) ^ v i))
        = ∏ i ∈ v.support, (MvPolynomial.C (x i ^ v i) : MR N) from
      Finset.prod_congr rfl (fun i _ => by rw [map_pow, bwLocal711_evx_X, ← MvPolynomial.C_pow])]
  exact (map_prod (MvPolynomial.C : ℂ →+* MR N) (fun i => x i ^ v i) v.support).symm

/-- Evaluating the monomial `∏ Y_i^{v_i}` at the point `x`. -/
private lemma bwLocal711_eval_prod_X {N : ℕ} (x : Fin (N + 1) → ℂ) (v : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.eval x (v.prod (fun i k => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ k))
      = v.prod (fun i k => x i ^ k) := by
  have h : v.prod (fun i k => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ k)
      = MvPolynomial.monomial v (1 : ℂ) := by
    rw [MvPolynomial.monomial_eq]; simp
  rw [h, MvPolynomial.eval_monomial]; simp

/-- The key termwise identity: reading off `μ` from the coefficient of a monomial and
substituting the coordinates at `x` commutes with first substituting `Y_i ↦ C (x i)`
inside `MR N`. -/
private lemma bwLocal711_mu_evx_monomial {N : ℕ} (μ : MR N →ₗ[ℂ] ℂ) (x : Fin (N + 1) → ℂ)
    (v : Fin (N + 1) →₀ ℕ) (c : MR N) :
    μ (bwLocal711_evx x (MvPolynomial.monomial v c)) =
      MvPolynomial.eval x
        (MvPolynomial.C (μ c) *
          v.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ e)) := by
  rw [bwLocal711_evx_monomial, map_mul (MvPolynomial.eval x), MvPolynomial.eval_C, bwLocal711_eval_prod_X]
  rw [show c * (MvPolynomial.C (v.prod (fun i k => x i ^ k)) : MR N)
        = (v.prod (fun i k => x i ^ k)) • c from by
      rw [mul_comm, Algebra.smul_def, MvPolynomial.C_eq_algebraMap]]
  rw [map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- The polynomial reading off `μ` from the coefficients of `G : GPoly N`
(`cruxPoly F μ = bwLocal711_cruxGPoly (translFam F) μ`). -/
private noncomputable def bwLocal711_cruxGPoly {N : ℕ} (G : GPoly N) (μ : MR N →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ s ∈ G.support,
    MvPolynomial.C (μ (G.coeff s)) *
      s.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ e)

/-- `μ (bwLocal711_evx x G)` is obtained by evaluating `bwLocal711_cruxGPoly G μ` at `x`. -/
private lemma bwLocal711_mu_evx_eq_eval_crux {N : ℕ} (μ : MR N →ₗ[ℂ] ℂ) (x : Fin (N + 1) → ℂ)
    (G : GPoly N) : μ (bwLocal711_evx x G) = MvPolynomial.eval x (bwLocal711_cruxGPoly G μ) := by
  simp only [bwLocal711_cruxGPoly]
  conv_lhs => rw [G.as_sum]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun s _ => bwLocal711_mu_evx_monomial μ x s (G.coeff s))

/-- `bwLocal711_evx x` turned `translFam F` into `transl x F`. -/
private lemma bwLocal711_evx_translFam {N : ℕ} (F : MR N) (x : Fin (N + 1) → ℂ) :
    bwLocal711_evx x (translFam F) = transl x F := by
  have h := MvPolynomial.comp_aeval_apply (f := gCoord) (φ := bwLocal711_evx x) (p := F)
  rw [show translFam F = MvPolynomial.aeval gCoord F from rfl, h]
  rw [show (fun i => bwLocal711_evx x (gCoord i)) = bwLocal711_uT x from funext (bwLocal711_evx_gCoord x)]
  rw [bwLocal711_transl_eq_aeval_uT x]

theorem cruxPolyEval {N : ℕ} (F : MR N) (μ : MR N →ₗ[ℂ] ℂ) (x : Fin (N + 1) → ℂ) :
    MvPolynomial.eval x (cruxPoly F μ) = μ (transl x F) := by
  rw [← bwLocal711_evx_translFam F x]
  exact (bwLocal711_mu_evx_eq_eval_crux μ x (translFam F)).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.invSubEval -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `∏ (gᵢ)ᴷ` factor times the `ginv g`-monomials collapses to the
`K`-shifted monomials, using `s i.succ ≤ K` and `g i.succ ≠ 0`. -/
lemma prod_ginv_aux {N : ℕ} (K : ℕ) (g : Fin (N + 1) → ℂ) (hg : InG g)
    (s : Fin (N + 1) →₀ ℕ) (hs : ∀ i : Fin N, s i.succ ≤ K) :
    (∏ i : Fin N, (g i.succ) ^ K) *
        (∏ j : Fin (N + 1), (ginv g j) ^ (s j)) =
      (-g 0) ^ (s 0) * ∏ i : Fin N, (g i.succ) ^ (K - s i.succ) := by
  rw [Fin.prod_univ_succ (fun j : Fin (N + 1) => (ginv g j) ^ (s j))]
  simp only [ginv, Fin.cons_zero, Fin.cons_succ]
  have hAC : (∏ i : Fin N, (g i.succ) ^ K) * (∏ i : Fin N, ((g i.succ)⁻¹) ^ (s i.succ))
      = ∏ i : Fin N, (g i.succ) ^ (K - s i.succ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [inv_pow, ← pow_sub₀ (g i.succ) (hg i) (hs i)]
  rw [← hAC]
  ring

/-- Reducing the LHS to a sum over the support of `q`. -/
lemma eval_invSub {N : ℕ} (q : MvPolynomial (Fin (N + 1)) ℂ) (K : ℕ)
    (g : Fin (N + 1) → ℂ) :
    MvPolynomial.eval g (invSub K q) =
      ∑ s ∈ q.support, q.coeff s * (-g 0) ^ (s 0) *
        ∏ i : Fin N, (g i.succ) ^ (K - s i.succ) := by
  rw [invSub, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [map_mul, map_pow, map_neg, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Reducing the RHS to the same sum over the support of `q`. -/
lemma mul_eval_ginv {N : ℕ} (q : MvPolynomial (Fin (N + 1)) ℂ) (K : ℕ)
    (hK : ∀ s ∈ q.support, ∀ i : Fin N, s i.succ ≤ K) (g : Fin (N + 1) → ℂ) (hg : InG g) :
    (∏ i : Fin N, (g i.succ) ^ K) * MvPolynomial.eval (ginv g) q =
      ∑ s ∈ q.support, q.coeff s * (-g 0) ^ (s 0) *
        ∏ i : Fin N, (g i.succ) ^ (K - s i.succ) := by
  rw [MvPolynomial.eval_eq' (ginv g) q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h := prod_ginv_aux K g hg s (hK s hs)
  calc (∏ i : Fin N, (g i.succ) ^ K) *
          (q.coeff s * ∏ j : Fin (N + 1), (ginv g j) ^ (s j))
      = q.coeff s * ((∏ i : Fin N, (g i.succ) ^ K) *
          ∏ j : Fin (N + 1), (ginv g j) ^ (s j)) := by ring
    _ = q.coeff s * ((-g 0) ^ (s 0) * ∏ i : Fin N, (g i.succ) ^ (K - s i.succ)) := by rw [h]
    _ = q.coeff s * (-g 0) ^ (s 0) * ∏ i : Fin N, (g i.succ) ^ (K - s i.succ) := by ring

theorem invSubEval {N : ℕ} (q : MvPolynomial (Fin (N + 1)) ℂ) (K : ℕ)
    (hK : ∀ s ∈ q.support, ∀ i : Fin N, s i.succ ≤ K) (g : Fin (N + 1) → ℂ) (hg : InG g) :
    MvPolynomial.eval g (invSub K q) =
      (∏ i : Fin N, (g i.succ) ^ K) * MvPolynomial.eval (ginv g) q := by
  rw [eval_invSub]
  exact (mul_eval_ginv q K hK g hg).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.stab_closedSub -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `stab_closedSub`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

===== DESIGN_B.md =====
# How `zero_estimate_stepwise` is split into nodes (phase 3, 2026-09-27)

**The statement of `zero_estimate_stepwise` does not change.** It matches the workspace text
byte for byte, and only its proof becomes an assembly.

## Files

* **Definitions.** New definitions are in `DefsB.lean` (no `sorry`). Install it as
  `Submission/Work/BW/DefsB.lean`, importing `Submission.Work.BW.DefsMult`, in `namespace Work.BW`.
* **Nodes.** There are 19 statement files. Each ends in `:= by sorry` and has no import or
  namespace lines.
* **What each node file holds.** Its doc comment gives the proof idea, the size in k lines, and
  the dependencies.

## Elaboration check

I ran one check on 3.144 with

* **Imports.** The file imported Mathlib, `DefsMult`, `subgroup_rayDeg`, `multiHom_assPrime`,
  `rayDeg_bot`, `rayHilb_poly`, `zeroest_defs` and `rayDeg_mono`.
* **Contents.** `DefsB`, then all 19 statements.
* **Result.** 19 `sorry` warnings, no errors, and no name clashes with those modules.
* **Not imported.** `refined_bezout` has no olean yet, and `rayDim_lt_of_lt`'s olean is stale.
  The statements here only name those two nodes in doc comments, so importing them is not needed.

## Key simplification

Philippon's operators `δ^x_g` (4.1–4.2) are defined here as polynomial maps. There are no
analytic functions and no "components meeting G" quotients.
* **`transl g`.** A graded `aeval` substitution:
  * `X₀₁ ↦ X₀₁ + g₀X₀₀`;
  * `X_{i1} ↦ gᵢX_{i1}`.
* **`derH w`.** A multidegree-preserving invariant derivation:
  * `w₀X₀₀∂_{X₀₁} + ∑ wᵢX_{i1}∂_{X_{i1}}`.
* **Consequences.**
  * Prop 4.3 becomes an exact identity: `δ^tδ^{t'} = δ^{t+t'}`, and `τ` commutes with `δ`.
  * Prop 4.4 is true by definition, since `Hset` is phrased as ideal membership in `𝔓`.
* **Point sets.** The step point sets are `{sγ : s ≤ S}`, so the chain ideals are explicit
  (`chainIdeal A B`).

## DAG and sizes (k lines, DeepSeek)

| node | deps | size |
|---|---|---|
| **B1** `transl_basic` | — | 0.6–1 |
| **B1** `derH_basic` | — | 1.5–2.5 |
| **B1** `vanish_span` | derH_basic | 0.8–1.5 |
| **B1** `rayHilb_transl` | transl_basic | 0.4–0.8 |
| **B1** `mem_of_vanish_ZG` | transl_basic | 0.8–1.5 |
| **B1** `rayPoly_ne_zero_of_meetsG` | rayHilb_poly | 0.3–0.6 |
| **B2** `closedSub_jordan` | (expPoly_zeros-style independence) | 1.5–2.5 |
| **B2** `closedSub_torus` | Mathlib `linearIndependent_monoidHom` | 0.8–1.5 |
| **B2** `closedSub_structure` | B2a, B2b, ratSpan_saturation | 1.5–2.5 |
| **B2** `stab_closedSub` | transl_basic | 1–2 |
| **B3** `subIdeal_isPrime` | multiHom_subIdeal | 1–1.5 |
| **B3** `wuestholz_length` | derH_basic, subIdeal_isPrime | 2.5–4 |
| **§5.1** `chain_first_stable` | B1, multiHom_assPrime, rayDim_lt_of_lt, rayDeg_bot | 1–2 |
| **§5.1** `hset_contains_steps` | B1 | 0.4–0.8 |
| **§5.1** `hset_zero_cosets` | rayHilb_transl, rayDim_lt_of_lt, rayPoly_ne_zero_of_meetsG, multiHom_assPrime | 1–1.5 |
| **§5.1** `coset_minimalPrime` | mem_of_vanish_ZG, subIdeal_isPrime, B1 | 1.5–2.5 |
| **§5.1** `coset_length` | wuestholz_length, vanish_span, transl_basic | 0.6–1 |
| **§5.1** `stab_step` | all of the above in this table, refined_bezout, rayDeg_bot | 1.5–2.5 |
| **assembly** `zero_estimate_stepwise` | chain_first_stable, stab_step, subgroup_rayDeg | 0.6–1 |
| **total** | | **≈19–34k (central ≈25k)** |

**This is larger than the phase-2 estimate of 9–16k.** That estimate did not count the subgroup
classification B2, the cone Nullstellensatz step, or the §5.1 bookkeeping.

**Parallelism.**
* **Wave 1, can start now:** all of B1, B2 and B3, plus `hset_contains_steps`.
* **Wave 2:** `chain_first_stable`, `hset_zero_cosets`, `coset_minimalPrime` and `coset_length`.
* **Wave 3:** `stab_step`.
* **Wave 4:** the assembly.

## Notes for the owner (H32)

* **`pointwise_zero_dichotomy` / `expPoly_zeros` are not on this route.** `expPoly_zeros` (or its
  proof idea) is reusable in `closedSub_jordan`.
* **`B2` is split** into `closedSub_jordan`, `closedSub_torus` and `closedSub_structure`, with
  `stab_closedSub` separate. Each is ≤ 2.5k.
* **`hmax` hypotheses.** `stab_step` and `hset_zero_cosets` need "𝔓 is of maximal dimension among
  the minimal primes through `G`". `chain_first_stable` supplies it.-/

namespace Work.BW

/-! ### Basic facts about `transl` and the group law -/

/-- `transl (gone N)` fixes every coordinate variable. -/
lemma stabG_transl_gone_X {N : ℕ} (v : Fin (N + 1) × Fin 2) :
    transl (gone N) (MvPolynomial.X v) = MvPolynomial.X v := by
  obtain ⟨a, b⟩ := v
  by_cases h2 : b = 0
  · simp [transl, h2]
  · by_cases h1 : a = 0
    · simp [transl, h2, h1, gone]
    · obtain ⟨j, hj⟩ := (Fin.eq_zero_or_eq_succ a).resolve_left h1
      subst hj
      simp [transl, h2, Fin.succ_ne_zero, gone]

/-- `transl (gone N)` is the identity. -/
lemma stabG_transl_gone {N : ℕ} : (transl (gone N) : MR N →+* MR N) = RingHom.id (MR N) := by
  refine RingHom.ext (fun F => ?_)
  have h : transl (gone N : Fin (N + 1) → ℂ) = AlgHom.id ℂ (MR N) := by
    apply MvPolynomial.algHom_ext
    intro v
    exact stabG_transl_gone_X v
  simpa using congrArg (fun f : MR N →ₐ[ℂ] MR N => f F) h

/-- `transl` respects the group law. -/
lemma stabG_transl_comp {N : ℕ} (g h : Fin (N + 1) → ℂ) :
    (transl g : MR N →+* MR N).comp (transl h : MR N →+* MR N) =
      (transl (gmul g h) : MR N →+* MR N) :=
  RingHom.ext (fun F => (transl_basic g h).2.2.1 F)

/-- Bridge: `Ideal.map` only sees the underlying function, not the coercion of `transl`. -/
lemma stabG_map_coe {N : ℕ} (g : Fin (N + 1) → ℂ) (I : Ideal (MR N)) :
    Ideal.map (transl g) I = Ideal.map (transl g : MR N →+* MR N) I := rfl

/-- `Ideal.map` of a composed ring homomorphism. -/
lemma stabG_map_comp {N : ℕ} (f g : MR N →+* MR N) (I : Ideal (MR N)) :
    Ideal.map (g.comp f) I = Ideal.map g (Ideal.map f I) :=
  (Ideal.map_map f g).symm

/-- `(transl g⁻¹) ∘ (transl g) = id` on `G`. -/
lemma stabG_transl_ginv_left {N : ℕ} (g : Fin (N + 1) → ℂ) (hg : InG g) :
    (transl (ginv g) : MR N →+* MR N).comp (transl g : MR N →+* MR N) = RingHom.id (MR N) :=
  RingHom.ext (fun F => (transl_basic g g).2.2.2.2 hg F)

lemma stabG_ginv_ginv {N : ℕ} (g : Fin (N + 1) → ℂ) : ginv (ginv g) = g := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
  · rw [h, ginv, Fin.cons_zero, ginv, Fin.cons_zero, neg_neg]
  · rw [ginv, Fin.cons_succ, ginv, Fin.cons_succ, inv_inv]

lemma stabG_inG_ginv {N : ℕ} {g : Fin (N + 1) → ℂ} (hg : InG g) : InG (ginv g) :=
  fun i => by
    have : ginv g i.succ = (g i.succ)⁻¹ := by rw [ginv, Fin.cons_succ]
    rw [this]
    exact inv_ne_zero (hg i)

lemma stabG_inG_gmul {N : ℕ} {a b : Fin (N + 1) → ℂ} (ha : InG a) (hb : InG b) :
    InG (gmul a b) :=
  fun i => by
    have : gmul a b i.succ = a i.succ * b i.succ := by rw [gmul, Fin.cons_succ]
    rw [this]
    exact mul_ne_zero (ha i) (hb i)

/-- `(transl g) ∘ (transl g⁻¹) = id` on `G`. -/
lemma stabG_transl_ginv_right {N : ℕ} (g : Fin (N + 1) → ℂ) (hg : InG g) :
    (transl g : MR N →+* MR N).comp (transl (ginv g) : MR N →+* MR N) = RingHom.id (MR N) := by
  have h := stabG_transl_ginv_left (ginv g) (stabG_inG_ginv hg)
  rwa [stabG_ginv_ginv] at h

/-- One-sided stability at `y` upgrades to one-sided stability at `y⁻¹`. -/
lemma stabG_map_ginv {N : ℕ} (𝔓 : Ideal (MR N)) {y : Fin (N + 1) → ℂ} (hy : InG y)
    (h : Ideal.map (transl y) 𝔓 = 𝔓) : Ideal.map (transl (ginv y)) 𝔓 = 𝔓 := by
  have h' : Ideal.map (transl y : MR N →+* MR N) 𝔓 = 𝔓 := by
    simpa only [stabG_map_coe] using h
  have key := congrArg (Ideal.map (transl (ginv y) : MR N →+* MR N)) h'
  rw [← stabG_map_comp (transl y : MR N →+* MR N) (transl (ginv y) : MR N →+* MR N),
    stabG_transl_ginv_left y hy, Ideal.map_id] at key
  simpa only [stabG_map_coe] using key.symm

lemma stabG_mem_of_forall_dual {N : ℕ} (𝔓 : Ideal (MR N)) {v : MR N}
    (h : ∀ φ : MR N →ₗ[ℂ] ℂ, (∀ z ∈ 𝔓, φ z = 0) → φ v = 0) : v ∈ 𝔓 := by
  have key : (∀ φ ∈ Submodule.dualAnnihilator (Submodule.restrictScalars ℂ 𝔓), φ v = 0) ↔
      v ∈ Submodule.restrictScalars ℂ 𝔓 :=
    Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v
  exact key.mp (fun φ hφ => h φ (fun z hz => (Submodule.mem_dualAnnihilator φ).mp hφ z hz))

/-! ### The equations cutting out the stabiliser -/

/-- Degree bound clearing the powers `gᵢ⁻¹` occurring in `eval (ginv ·) q`. -/
noncomputable def stabG_boundK {N : ℕ} (q : MvPolynomial (Fin (N + 1)) ℂ) : ℕ :=
  ∑ s ∈ q.support, ∑ i : Fin N, s i.succ

lemma stabG_boundK_spec {N : ℕ} (q : MvPolynomial (Fin (N + 1)) ℂ) :
    ∀ s ∈ q.support, ∀ i : Fin N, s i.succ ≤ stabG_boundK q := by
  intro s hs i
  have h1 : s i.succ ≤ ∑ j : Fin N, s j.succ :=
    Finset.single_le_sum (f := fun j : Fin N => s j.succ) (s := Finset.univ)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (∑ j : Fin N, s j.succ) ≤ stabG_boundK q :=
    Finset.single_le_sum (f := fun s' : Fin (N + 1) →₀ ℕ => ∑ j : Fin N, s' j.succ)
      (s := q.support) (fun s' _ => Nat.zero_le _) hs
  exact le_trans h1 h2

/-- The equations cutting out `stabG 𝔓` in `G`. -/
noncomputable def stabG_eqns {N : ℕ} (𝔓 : Ideal (MR N)) : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
  {q | ∃ (F : MR N) (_ : F ∈ 𝔓) (μ : MR N →ₗ[ℂ] ℂ), (∀ y ∈ 𝔓, μ y = 0) ∧ q = cruxPoly F μ} ∪
  {p | ∃ (F : MR N) (_ : F ∈ 𝔓) (μ : MR N →ₗ[ℂ] ℂ), (∀ y ∈ 𝔓, μ y = 0) ∧
        p = invSub (stabG_boundK (cruxPoly F μ)) (cruxPoly F μ)}

/-! ### Main theorem -/

/-- B2d. The stabiliser of a multihomogeneous ideal is a closed subgroup of `G`. Proof:
`g ∈ stabG 𝔓 ⇔ τ_g 𝔓 ≤ 𝔓 ∧ τ_{g⁻¹} 𝔓 ≤ 𝔓`; for each homogeneous generator `F` of degree `d`,
`τ_g F ∈ 𝔓 ∩ R_d` is a set of linear conditions on coefficients polynomial in `g` (in `g⁻¹` for
the second, cleared by powers of the `gᵢ`). Size 1–2k. -/
theorem stab_closedSub {N : ℕ} (𝔓 : Ideal (MR N)) (hH : MultiHom N 𝔓) :
    IsClosedSubG (stabG 𝔓) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact hy.1
  · refine ⟨fun i => by simp [gone], ?_⟩
    simp only [stabG_map_coe, stabG_transl_gone, Ideal.map_id]
  · rintro a ⟨haG, haP⟩ b ⟨hbG, hbP⟩
    have haP' : Ideal.map (transl a : MR N →+* MR N) 𝔓 = 𝔓 := by
      simpa only [stabG_map_coe] using haP
    have hbP' : Ideal.map (transl b : MR N →+* MR N) 𝔓 = 𝔓 := by
      simpa only [stabG_map_coe] using hbP
    refine ⟨stabG_inG_gmul haG hbG, ?_⟩
    simp only [stabG_map_coe]
    rw [← stabG_transl_comp a b,
      stabG_map_comp (transl b : MR N →+* MR N) (transl a : MR N →+* MR N), hbP', haP']
  · rintro a ⟨haG, haP⟩
    exact ⟨stabG_inG_ginv haG, stabG_map_ginv 𝔓 haG haP⟩
  · refine ⟨stabG_eqns 𝔓, ?_⟩
    ext y
    constructor
    · rintro ⟨hyG, hyP⟩
      refine ⟨hyG, fun f hf => ?_⟩
      rcases hf with ⟨F, hF, μ, hμ, rfl⟩ | ⟨F, hF, μ, hμ, rfl⟩
      · rw [cruxPolyEval]
        exact hμ _ (hyP ▸ Ideal.mem_map_of_mem (transl y) hF)
      · have hmem : transl (ginv y) F ∈ 𝔓 :=
          (stabG_map_ginv 𝔓 hyG hyP) ▸ Ideal.mem_map_of_mem (transl (ginv y)) hF
        rw [invSubEval (q := cruxPoly F μ) (K := stabG_boundK (cruxPoly F μ))
          (hK := stabG_boundK_spec _) (g := y) (hg := hyG), cruxPolyEval, hμ _ hmem, mul_zero]
    · rintro ⟨hyG, hz⟩
      have hle : Ideal.map (transl y) 𝔓 ≤ 𝔓 := by
        rw [Ideal.map_le_iff_le_comap]
        intro F hF
        rw [Ideal.mem_comap]
        refine stabG_mem_of_forall_dual 𝔓 (fun φ hφ0 => ?_)
        rw [← cruxPolyEval F φ y]
        exact hz _ (Or.inl ⟨F, hF, φ, hφ0, rfl⟩)
      have hle' : Ideal.map (transl (ginv y)) 𝔓 ≤ 𝔓 := by
        rw [Ideal.map_le_iff_le_comap]
        intro F hF
        rw [Ideal.mem_comap]
        refine stabG_mem_of_forall_dual 𝔓 (fun φ hφ0 => ?_)
        have hq : (∏ i : Fin N, (y i.succ) ^ (stabG_boundK (cruxPoly F φ))) *
            φ (transl (ginv y) F) = 0 := by
          rw [← cruxPolyEval F φ (ginv y), ← invSubEval (q := cruxPoly F φ)
            (K := stabG_boundK (cruxPoly F φ)) (hK := stabG_boundK_spec _) (g := y) (hg := hyG)]
          exact hz _ (Or.inr ⟨F, hF, φ, hφ0, rfl⟩)
        exact (mul_eq_zero.mp hq).resolve_left
          (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hyG i)))
      have hle'' : Ideal.map (transl (ginv y) : MR N →+* MR N) 𝔓 ≤ 𝔓 := by
        simpa only [stabG_map_coe] using hle'
      refine ⟨hyG, le_antisymm (by simpa only [stabG_map_coe] using hle) ?_⟩
      have hge : 𝔓 ≤ Ideal.map (transl y : MR N →+* MR N) 𝔓 := by
        calc 𝔓 = Ideal.map ((transl y : MR N →+* MR N).comp (transl (ginv y))) 𝔓 := by
                rw [stabG_transl_ginv_right y hyG, Ideal.map_id]
          _ = Ideal.map (transl y : MR N →+* MR N)
                (Ideal.map (transl (ginv y) : MR N →+* MR N) 𝔓) :=
                stabG_map_comp (transl (ginv y) : MR N →+* MR N) (transl y : MR N →+* MR N) 𝔓
          _ ≤ Ideal.map (transl y : MR N →+* MR N) 𝔓 := Ideal.map_mono hle''
      simpa only [stabG_map_coe] using hge

end Work.BW

end

/- SOURCE: Submission.Work.BW.closedSubAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions for B2c (`closedSub_structure`)

Characters on the torus `G_m^N`, the group-law helpers, the character lattice of a subgroup,
its saturation, and the kernel of a lattice of characters.
-/

namespace Work.BW

open _root_.Finset

/-- Torus points of `G_m^N`: all coordinates are nonzero. -/
def Tor (N : ℕ) : Set (Fin N → ℂ) := {y | ∀ i, y i ≠ 0}

/-- The monomial character `χ_z(y) = ∏ i, y i ^ (z i)`. -/
noncomputable def torChar {N : ℕ} (z : Fin N → ℤ) (y : Fin N → ℂ) : ℂ := ∏ i, (y i) ^ (z i)

/-- Pointwise product of torus points (the group law of `G_m^N`). -/
def tmul {N : ℕ} (x y : Fin N → ℂ) : Fin N → ℂ := fun i => x i * y i

/-- Pointwise inverse of a torus point. -/
noncomputable def tInv {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ := fun i => (x i)⁻¹

/-- One of the torus `G_m^N`. -/
def tOne (N : ℕ) : Fin N → ℂ := fun _ => 1

theorem torChar_zero {N : ℕ} (y : Fin N → ℂ) : torChar 0 y = 1 := by
  simp [torChar]

theorem torChar_add {N : ℕ} (z w : Fin N → ℤ) {y : Fin N → ℂ} (hy : ∀ i, y i ≠ 0) :
    torChar (z + w) y = torChar z y * torChar w y := by
  have h1 : (∏ i, y i ^ (z i + w i)) = ∏ i, (y i ^ (z i) * y i ^ (w i)) :=
    Finset.prod_congr rfl (fun i _ => zpow_add₀ (hy i) (z i) (w i))
  simp only [torChar, Pi.add_apply]
  rw [h1, Finset.prod_mul_distrib]

theorem torChar_smul {N : ℕ} (c : ℤ) (z : Fin N → ℤ) {y : Fin N → ℂ} (hy : ∀ i, y i ≠ 0) :
    torChar (c • z) y = (torChar z y) ^ c := by
  have h1 : (∏ i, y i ^ (c * z i)) = ∏ i, (y i ^ (z i)) ^ c :=
    Finset.prod_congr rfl (fun i _ => by rw [mul_comm]; exact zpow_mul (y i) (z i) c)
  simp only [torChar, Pi.smul_apply, smul_eq_mul]
  rw [h1, Finset.prod_zpow]

theorem torChar_tmul {N : ℕ} (z : Fin N → ℤ) (x y : Fin N → ℂ) :
    torChar z (tmul x y) = torChar z x * torChar z y := by
  have h1 : (∏ i, (x i * y i) ^ (z i)) = ∏ i, (x i ^ (z i) * y i ^ (z i)) :=
    Finset.prod_congr rfl (fun i _ => mul_zpow (x i) (y i) (z i))
  simp only [torChar, tmul]
  rw [h1, Finset.prod_mul_distrib]

theorem torChar_tInv {N : ℕ} (z : Fin N → ℤ) (x : Fin N → ℂ) :
    torChar z (tInv x) = (torChar z x)⁻¹ := by
  have h1 : (∏ i, (x i)⁻¹ ^ (z i)) = ∏ i, ((x i) ^ (z i))⁻¹ :=
    Finset.prod_congr rfl (fun i _ => inv_zpow (x i) (z i))
  simp only [torChar, tInv]
  rw [h1, Finset.prod_inv_distrib]

/-- A subgroup of the torus `G_m^N`. -/
def IsTorSub {N : ℕ} (K : Set (Fin N → ℂ)) : Prop :=
  K ⊆ Tor N ∧ (∀ x ∈ K, ∀ y ∈ K, tmul x y ∈ K) ∧ tOne N ∈ K ∧ (∀ x ∈ K, tInv x ∈ K)

/-- The character lattice of `K`: integer vectors `z` with `χ_z ≡ 1` on the torus points of `K`. -/
noncomputable def charLat {N : ℕ} (K : Set (Fin N → ℂ)) : Submodule ℤ (Fin N → ℤ) where
  carrier := {z | ∀ y ∈ K, (∀ i, y i ≠ 0) → torChar z y = 1}
  zero_mem' := by intro y _ _; exact torChar_zero y
  add_mem' := by
    intro z w hz hw y hy h
    rw [torChar_add z w h, hz y hy h, hw y hy h, one_mul]
  smul_mem' := by
    intro c z hz y hy h
    rw [torChar_smul c z h, hz y hy h, one_zpow]

/-- The saturation of a sublattice of `ℤ^N`. -/
noncomputable def satLat {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) : Submodule ℤ (Fin N → ℤ) where
  carrier := {z | ∃ m : ℤ, m ≠ 0 ∧ m • z ∈ L}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    intro z w ⟨m, hm, hz⟩ ⟨n, hn, hw⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    have h1 : n • (m • z) ∈ L := L.smul_mem n hz
    have h2 : m • (n • w) ∈ L := L.smul_mem m hw
    have e1 : (m * n) • z = n • (m • z) := by rw [mul_comm m n, mul_smul]
    have e2 : (m * n) • w = m • (n • w) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact L.add_mem h1 h2
  smul_mem' := by
    intro c z ⟨m, hm, hz⟩
    refine ⟨m, hm, ?_⟩
    rw [smul_comm]
    exact L.smul_mem c hz

/-- The kernel of a lattice of characters, as a set of torus points. -/
def kerLat {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) : Set (Fin N → ℂ) :=
  {y | (∀ i, y i ≠ 0) ∧ ∀ z ∈ L, torChar z y = 1}

theorem mem_charLat_iff {N : ℕ} {K : Set (Fin N → ℂ)} {z : Fin N → ℤ} :
    z ∈ charLat K ↔ ∀ y ∈ K, (∀ i, y i ≠ 0) → torChar z y = 1 := Iff.rfl

theorem charLat_anti {N : ℕ} {K K' : Set (Fin N → ℂ)} (hKK : K ⊆ K') :
    charLat K' ≤ charLat K := by
  intro z hz y hy hne
  exact hz y (hKK hy) hne

theorem le_satLat {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) : L ≤ satLat L := by
  intro z hz
  exact ⟨1, one_ne_zero, by simpa using hz⟩

theorem satLat_sat {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) {z : Fin N → ℤ} {m : ℤ}
    (hm : m ≠ 0) (hz : m • z ∈ satLat L) : z ∈ satLat L := by
  obtain ⟨n, hn, hnz⟩ := hz
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have e : (m * n) • z = n • (m • z) := by rw [mul_comm m n, mul_smul]
  rw [e]
  exact hnz

theorem charLat_le_satLat {N : ℕ} (K : Set (Fin N → ℂ)) :
    charLat K ≤ satLat (charLat K) := le_satLat _

theorem kerLat_mono {N : ℕ} {L L' : Submodule ℤ (Fin N → ℤ)} (h : L ≤ L') :
    kerLat L' ⊆ kerLat L := by
  intro y ⟨hy, hyl⟩
  exact ⟨hy, fun z hz => hyl z (h hz)⟩

theorem kerLat_tmul {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) {x y : Fin N → ℂ}
    (hx : x ∈ kerLat L) (hy : y ∈ kerLat L) : tmul x y ∈ kerLat L := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun i => mul_ne_zero (hx1 i) (hy1 i), ?_⟩
  intro z hz
  rw [torChar_tmul, hx2 z hz, hy2 z hz, one_mul]

theorem kerLat_tInv {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) {x : Fin N → ℂ}
    (hx : x ∈ kerLat L) : tInv x ∈ kerLat L := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨fun i => inv_ne_zero (hx1 i), ?_⟩
  intro z hz
  rw [torChar_tInv, hx2 z hz, inv_one]

theorem kerLat_one {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) : tOne N ∈ kerLat L := by
  refine ⟨fun i => one_ne_zero, ?_⟩
  intro z hz
  simp [torChar, tOne]

theorem kerLat_sub {N : ℕ} (L : Submodule ℤ (Fin N → ℤ)) {x y : Fin N → ℂ}
    (hx : x ∈ kerLat L) (hy : y ∈ kerLat L) : tmul (tInv x) y ∈ kerLat L :=
  kerLat_tmul L (kerLat_tInv L hx) hy

/-- `InG (cons 0 t)` is exactly `t ∈ Tor N`. -/
theorem inG_cons_iff {N : ℕ} {t : Fin N → ℂ} : InG (Fin.cons (0 : ℂ) t) ↔ t ∈ Tor N := by
  constructor <;> intro h i
  · simpa using h i
  · simpa [InG] using h i

end Work.BW

end

/- SOURCE: Submission.Work.BW.torus_coset_cover -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covering a set of torus points by finitely many cosets of the kernel of a character lattice

`torChar_ne_zero_of_ne` and `torChar_eq_one_of_mem_span` are the two elementary facts about
monomial characters used below: a character is nonzero on torus points, and the set of points
where a collection of characters is trivial is closed under taking the `ℤ`-span of the
exponents (`charLat` of a singleton).

The main result `torus_coset_cover` shows that a set `K ⊆ (ℂ*)^N` of torus points can be
covered by finitely many cosets of `kerLat (span (range M))` with coset representatives taken
inside `K`, as soon as every row of `M` lies in the saturation of the character lattice of `K`.
The proof picks a finite generating set `s` of `satLat (charLat K)` (submodules of `ℤ^N` are
finitely generated), a common positive multiple `N₀` of the generators with `N₀ • z ∈ charLat K`,
and observes that every `k ∈ K` then has `χ_z(k)^{N₀} = 1` for all generators `z`. Hence the
tuples `(χ_z(k))_z` live in the finite product of the groups of `N₀`-th roots of unity; choosing
one representative in `K` per tuple gives the required finite set.
-/

namespace Work.BW

/-- A monomial character does not vanish on a torus point. -/
lemma torChar_ne_zero_of_ne {N : ℕ} (z : Fin N → ℤ) {y : Fin N → ℂ}
    (hy : ∀ i, y i ≠ 0) : torChar z y ≠ 0 := by
  simp only [torChar]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hy i))

/-- If a monomial character is trivial on the generators `z ∈ s`, it is trivial on the whole
`ℤ`-span of `s`. -/
lemma torChar_eq_one_of_mem_span {N : ℕ} (s : Finset (Fin N → ℤ)) (y : Fin N → ℂ)
    (hy : ∀ i, y i ≠ 0) (h : ∀ z ∈ s, torChar z y = 1) :
    ∀ z ∈ Submodule.span ℤ (s : Set (Fin N → ℤ)), torChar z y = 1 := by
  intro z hz
  have hsub : Submodule.span ℤ (s : Set (Fin N → ℤ)) ≤ charLat ({y} : Set (Fin N → ℂ)) := by
    apply Submodule.span_le.mpr
    intro z hz
    refine (mem_charLat_iff).mpr ?_
    intro y' hy' _
    rw [Set.mem_singleton_iff] at hy'
    subst hy'
    exact h z hz
  exact (mem_charLat_iff).mp (hsub hz) y (Set.mem_singleton y) hy

theorem torus_coset_cover {N : ℕ} (K : Set (Fin N → ℂ)) (hK : K ⊆ Tor N)
    (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (hM : ∀ j, M j ∈ satLat (charLat K)) :
    ∃ F : Finset (Fin N → ℂ), (↑F : Set (Fin N → ℂ)) ⊆ K ∧
      ∀ k ∈ K, ∃ f ∈ F, tmul (tInv f) k ∈ kerLat (Submodule.span ℤ (Set.range M)) := by
  classical
  -- Submodules of `ℤ^N` are finitely generated.
  haveI : IsNoetherianRing ℤ := inferInstance
  haveI : IsNoetherian ℤ (Fin N → ℤ) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ (Fin N → ℤ)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (satLat (charLat K))
  -- `s` is a finite generating set of `L' = satLat (charLat K)`.
  let ι := {z : Fin N → ℤ // z ∈ s}
  haveI : Fintype ι := Finset.Subtype.fintype s
  have hgen : ∀ z : ι, ∃ m : ℤ, m ≠ 0 ∧ m • z.1 ∈ charLat K := by
    intro z
    have hz : z.1 ∈ satLat (charLat K) := by
      rw [← hs]; exact Submodule.subset_span z.2
    exact hz
  -- Turn the witnessing multiple into a positive natural number.
  have hgen2 : ∀ z : ι, ∃ n : ℕ, n ≠ 0 ∧ (n : ℤ) • z.1 ∈ charLat K := by
    intro z
    obtain ⟨m, hm, hmz⟩ := hgen z
    refine ⟨m.natAbs, Int.natAbs_ne_zero.mpr hm, ?_⟩
    rcases Int.natAbs_eq m with h | h
    · rw [← h]; exact hmz
    · have h' : ((m.natAbs : ℕ) : ℤ) = -m := by
        have hh := congrArg Neg.neg h
        rw [neg_neg] at hh
        exact hh.symm
      rw [h', neg_smul]
      exact (charLat K).neg_mem hmz
  let mul : ι → ℕ := fun z => Classical.choose (hgen2 z)
  have hmul_ne : ∀ z, mul z ≠ 0 := fun z => (Classical.choose_spec (hgen2 z)).1
  have hmul_mem : ∀ z, (mul z : ℤ) • z.1 ∈ charLat K :=
    fun z => (Classical.choose_spec (hgen2 z)).2
  -- A uniform positive multiple of all generators, again inside `charLat K`.
  let N₀ : ℕ := ∏ z : ι, mul z
  have hN₀_ne : N₀ ≠ 0 := by
    change (∏ z : ι, mul z) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro z _
    exact hmul_ne z
  haveI : NeZero N₀ := ⟨hN₀_ne⟩
  have hN₀_mem : ∀ z : ι, (N₀ : ℤ) • z.1 ∈ charLat K := by
    intro z
    have h := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun w : ι => mul w)
      (Finset.mem_univ z)
    have hN : N₀ = (∏ x ∈ (Finset.univ : Finset ι).erase z, mul x) * mul z := by
      change (∏ x : ι, mul x) = (∏ x ∈ (Finset.univ : Finset ι).erase z, mul x) * mul z
      rw [← h, mul_comm]
    have key : (N₀ : ℤ) • z.1 =
        (((∏ x ∈ (Finset.univ : Finset ι).erase z, mul x : ℕ)) : ℤ) • ((mul z : ℤ) • z.1) := by
      rw [hN, Nat.cast_mul, mul_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (hmul_mem z)
  letI : Fintype (rootsOfUnity N₀ ℂ) := Fintype.ofFinite _
  -- The tuple of characters of a torus point, indexed by the generators.
  let Ψ : K → (ι → rootsOfUnity N₀ ℂ) := fun k z =>
    rootsOfUnity.mkOfPowEq (torChar z.1 k.1) (by
      have h1 : torChar ((N₀ : ℤ) • z.1) k.1 = 1 :=
        (mem_charLat_iff.mp (hN₀_mem z)) k.1 k.2 (fun i => hK k.2 i)
      have h2 : (torChar z.1 k.1) ^ (N₀ : ℤ) = 1 := by
        rw [← torChar_smul (N₀ : ℤ) z.1 (fun i => hK k.2 i), h1]
      rwa [zpow_natCast] at h2)
  -- The (finite) set of tuples realised by points of `K`.
  let T : Finset (ι → rootsOfUnity N₀ ℂ) := Finset.univ.filter (fun t => t ∈ Set.range Ψ)
  have hTmem : ∀ t, t ∈ T ↔ t ∈ Set.range Ψ := by
    intro t; simp [T]
  let rep : (t : {t // t ∈ T}) → K := fun t => Classical.choose ((hTmem t.1).mp t.2)
  have hrep : ∀ t : {t // t ∈ T}, Ψ (rep t) = t.1 :=
    fun t => Classical.choose_spec ((hTmem t.1).mp t.2)
  let F : Finset (Fin N → ℂ) := T.attach.image (fun t => (rep t).1)
  refine ⟨F, ?_, ?_⟩
  · intro y hy
    simp only [F, Finset.coe_image, Finset.coe_attach, Set.mem_image] at hy
    obtain ⟨t, -, rfl⟩ := hy
    exact (rep t).2
  · intro k hk
    let k' : K := ⟨k, hk⟩
    have hmem : Ψ k' ∈ T := (hTmem _).mpr ⟨k', rfl⟩
    let t : {t // t ∈ T} := ⟨Ψ k', hmem⟩
    have hΨt : Ψ (rep t) = Ψ k' := by rw [hrep t]
    refine ⟨(rep t).1, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨t, Finset.mem_attach T t, rfl⟩
    · refine ⟨fun i => mul_ne_zero (inv_ne_zero ?_) (hK hk i), ?_⟩
      · exact hK (rep t).2 i
      · intro w hw
        have hgen1 : ∀ z : ι, torChar z.1 (tmul (tInv (rep t).1) k) = 1 := by
          intro z
          have hcoord : ((Ψ (rep t) z : ℂˣ) : ℂ) = ((Ψ k' z : ℂˣ) : ℂ) := by
            rw [hΨt]
          simp only [Ψ, rootsOfUnity.coe_mkOfPowEq] at hcoord
          rw [torChar_tmul, torChar_tInv, hcoord, inv_mul_cancel₀]
          exact torChar_ne_zero_of_ne z.1 (fun i => hK hk i)
        have hw' : w ∈ Submodule.span ℤ (s : Set (Fin N → ℤ)) := by
          rw [hs]
          exact Submodule.span_le.mpr (fun x hx => by
            obtain ⟨j, rfl⟩ := hx; exact hM j) hw
        exact torChar_eq_one_of_mem_span s (tmul (tInv (rep t).1) k)
          (fun i => mul_ne_zero (inv_ne_zero (hK (rep t).2 i)) (hK hk i))
          (fun z hz => hgen1 ⟨z, hz⟩) w hw'

end Work.BW

end

/- SOURCE: Submission.Work.BW.torus_basis_satLat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A primitive system spanning the saturation of the character lattice

For an arbitrary set `K ⊆ ℂ^N` (typical case: a subgroup of the torus `G_m^N`), this file
produces a matrix `M : Fin ρ → Fin N → ℤ` whose rows form a *primitive system* and whose
`ℤ`-span is exactly the saturation `satLat (charLat K)` of the character lattice of `K`.

The mathematics is the structure theory of lattices: `satLat (charLat K)` is a pure
(saturated) submodule of the free `ℤ`-module `ℤ^N`, hence it is free of rank `ρ ≤ N`; a basis
of it has `ℚ`-linearly independent rows (its `ℤ`-independence upgrades to `ℚ`-independence)
and its `ℤ`-span is saturated by construction. The basis is produced by
`Submodule.basisOfPid` applied to the standard basis of `ℤ^N`, and the `ℚ`-independence of its
rows by `linearIndependent_algebraMap_comp_iff` (flatness of `ℚ` over `ℤ`).
-/

open Module

namespace Work.BW

/-- The rows of a basis `B` of a submodule `L ≤ ℤ^N`, viewed in the ambient `ℤ^N`, span `L`. -/
private theorem bwLocal716_span_range_coe_basis {N ρ : ℕ} (L : Submodule ℤ (Fin N → ℤ))
    (B : Basis (Fin ρ) ℤ L) :
    Submodule.span ℤ (Set.range (fun j : Fin ρ => ((B j : L) : Fin N → ℤ))) = L := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (B j).2
  · intro z hz
    have hrepr : ∑ i, B.repr ⟨z, hz⟩ i • ((B i : L) : Fin N → ℤ) = z := by
      have h := congrArg (Submodule.subtype L) (B.sum_repr ⟨z, hz⟩)
      simp only [map_sum, map_smul] at h
      simpa using h
    rw [← hrepr]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- A submodule of `ℤ^N` whose free basis is indexed by `Fin ρ` has `ρ ≤ N`. -/
private theorem bwLocal716_card_basis_le {N ρ : ℕ} (L : Submodule ℤ (Fin N → ℤ)) (B : Basis (Fin ρ) ℤ L) :
    ρ ≤ N := by
  have hfin : Module.Finite ℤ (Fin N → ℤ) := inferInstance
  have h1 : finrank ℤ L = ρ := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have h2 : finrank ℤ L ≤ finrank ℤ (Fin N → ℤ) := Submodule.finrank_le L
  rw [h1, Module.finrank_fin_fun] at h2
  exact h2

theorem torus_basis_satLat {N : ℕ} (K : Set (Fin N → ℂ)) :
    ∃ (ρ : ℕ) (M : Fin ρ → Fin N → ℤ), ρ ≤ N ∧ PrimSys M ∧
      Submodule.span ℤ (Set.range M) = satLat (charLat K) := by
  classical
  let L : Submodule ℤ (Fin N → ℤ) := satLat (charLat K)
  let b : Basis (Fin N) ℤ (Fin N → ℤ) := Pi.basisFun ℤ (Fin N)
  let s := Submodule.basisOfPid b L
  let Ma : Fin s.1 → Fin N → ℤ := fun j => ((s.2 j : L) : Fin N → ℤ)
  have hspan : Submodule.span ℤ (Set.range Ma) = L := bwLocal716_span_range_coe_basis L s.2
  have hρ : s.1 ≤ N := bwLocal716_card_basis_le L s.2
  -- The rows are `ℤ`-linearly independent, being the image of a basis of `L`.
  have hvZ : LinearIndependent ℤ Ma := by
    rw [linearIndependent_iff']
    intro t c hc
    have hb := (s.2).linearIndependent
    rw [linearIndependent_iff'] at hb
    refine hb t c ?_
    apply Subtype.coe_injective
    simpa [Ma, Submodule.coe_sum, Submodule.coe_smul] using hc
  -- ... hence `ℚ`-linearly independent after casting (`ℚ` is flat over `ℤ`).
  have hq : LinearIndependent ℚ (fun j i => ((Ma j i : ℤ) : ℚ)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ) (v := Ma)).mpr hvZ
  refine ⟨s.1, Ma, hρ, ⟨hq, ?_⟩, ?_⟩
  · -- Saturation: `L = satLat (charLat K)` is pure.
    intro x m hm hmx
    rw [hspan] at hmx ⊢
    exact satLat_sat (charLat K) hm hmx
  · rw [hspan]

end Work.BW

end

/- SOURCE: Submission.Work.BW.char_sum_at_of_vanishing -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Character sums on a subsemigroup of the torus

The monomial character `χ_z(y) = ∏ i, y i ^ (z i)` of the torus `G_m^N` is a monoid homomorphism
in `y`. On a subsemigroup `K` of `Tor N` (closed under `tmul`, containing `tOne N`) the characters
are linearly independent as soon as they are pairwise distinct as functions on `K` (Dedekind's
theorem); this is `char_linIndep` below, proved from scratch by the classical minimality argument.

`char_sum_at_of_vanishing` is the consequence used for the Baker–Wüstholz development: a finite
`ℂ`-linear combination of characters which vanishes on `K` and which is "compatible" with
evaluation at an arbitrary point `y` (equal characters on `K` give equal values at `y`) vanishes
at `y`. The characters occurring in the combination are grouped into classes of equal restriction
to `K`; linear independence forces the coefficient sum of each class to vanish, and compatibility
then propagates the vanishing to `y`.
-/

namespace Work.BW

open _root_.Finset

/-- The monomial character `χ_z` takes the value `1` at the identity of the torus. -/
theorem torChar_tOne {N : ℕ} (z : Fin N → ℤ) : torChar z (tOne N) = 1 := by
  simp [torChar, tOne]

/-- The character `χ_z` read as a function on the points of a subset `K` of the torus. -/
noncomputable def charOn {N : ℕ} (K : Set (Fin N → ℂ)) (z : Fin N → ℤ) :
    {k : Fin N → ℂ // k ∈ K} → ℂ := fun k => torChar z k.1

/-- Linear independence, on a subsemigroup `K` of the torus, of pairwise distinct monomial
characters: a `ℂ`-linear combination of them vanishing at every point of `K` has all coefficients
zero. (Dedekind's theorem, in the form needed here.) -/
theorem char_linIndep {N : ℕ} {K : Set (Fin N → ℂ)}
    (hKm : ∀ x ∈ K, ∀ y ∈ K, tmul x y ∈ K) (hKone : tOne N ∈ K)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → {k : Fin N → ℂ // k ∈ K} → ℂ)
    (hone : ∀ i ∈ s, f i ⟨tOne N, hKone⟩ = 1)
    (hmul : ∀ i ∈ s, ∀ a b : {k : Fin N → ℂ // k ∈ K},
      f i ⟨tmul a.1 b.1, hKm a.1 a.2 b.1 b.2⟩ = f i a * f i b)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, (∀ k, f i k = f j k) → i = j)
    (hz : ∀ k : {k : Fin N → ℂ // k ∈ K}, ∑ i ∈ s, c i * f i k = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  have H : ∀ (s : Finset ι) (c : ι → ℂ),
      (∀ i ∈ s, f i ⟨tOne N, hKone⟩ = 1) →
      (∀ i ∈ s, ∀ a b : {k : Fin N → ℂ // k ∈ K},
        f i ⟨tmul a.1 b.1, hKm a.1 a.2 b.1 b.2⟩ = f i a * f i b) →
      (∀ i ∈ s, ∀ j ∈ s, (∀ k, f i k = f j k) → i = j) →
      (∀ k : {k : Fin N → ℂ // k ∈ K}, ∑ i ∈ s, c i * f i k = 0) → ∀ i ∈ s, c i = 0 := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro s ih c hone hmul hdist hz
    by_cases hcard : 1 < s.card
    · -- at least two indices: subtract a suitable multiple of one character from the relation
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨k₀, hk₀⟩ : ∃ k : {k : Fin N → ℂ // k ∈ K}, f i₁ k ≠ f i₂ k := by
        by_contra h
        refine hne (hdist i₁ hi₁ i₂ hi₂ fun k => ?_)
        by_contra h2
        exact h ⟨k, h2⟩
      -- the difference of the relation and its `k₀`-translate is supported on `s.erase i₂`
      have hrel : ∀ k : {k : Fin N → ℂ // k ∈ K},
          ∑ i ∈ s.erase i₂, (c i * (f i k₀ - f i₂ k₀)) * f i k = 0 := by
        intro k
        have h4 : ∑ i ∈ s, (c i * (f i k₀ - f i₂ k₀)) * f i k = 0 := by
          have h1 : ∑ i ∈ s, (c i * (f i k₀ - f i₂ k₀)) * f i k
              = ∑ i ∈ s, c i * f i ⟨tmul k₀.1 k.1, hKm k₀.1 k₀.2 k.1 k.2⟩
                - ∑ i ∈ s, f i₂ k₀ * (c i * f i k) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hmul i hi k₀ k]
            ring
          rw [h1, hz ⟨tmul k₀.1 k.1, hKm k₀.1 k₀.2 k.1 k.2⟩, ← Finset.mul_sum, hz k, mul_zero,
            sub_zero]
        have h5 := Finset.sum_erase_add s (fun i => (c i * (f i k₀ - f i₂ k₀)) * f i k) hi₂
        rw [h4] at h5
        have hz0 : (c i₂ * (f i₂ k₀ - f i₂ k₀)) * f i₂ k = 0 := by ring
        rw [hz0, add_zero] at h5
        exact h5
      have hone' : ∀ i ∈ s.erase i₂, f i ⟨tOne N, hKone⟩ = 1 :=
        fun i hi => hone i (Finset.mem_of_mem_erase hi)
      have hmul' : ∀ i ∈ s.erase i₂, ∀ a b : {k : Fin N → ℂ // k ∈ K},
          f i ⟨tmul a.1 b.1, hKm a.1 a.2 b.1 b.2⟩ = f i a * f i b :=
        fun i hi => hmul i (Finset.mem_of_mem_erase hi)
      have hdist' : ∀ i ∈ s.erase i₂, ∀ j ∈ s.erase i₂, (∀ k, f i k = f j k) → i = j :=
        fun i hi j hj h => hdist i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) h
      have hci₁ : c i₁ = 0 := by
        have h0 := ih (s.erase i₂) (Finset.erase_ssubset hi₂)
          (fun i => c i * (f i k₀ - f i₂ k₀)) hone' hmul' hdist' hrel i₁
          (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hk₀
      -- discard the vanishing coefficient `c i₁` as well
      have hrel₁ : ∀ k : {k : Fin N → ℂ // k ∈ K}, ∑ i ∈ s.erase i₁, c i * f i k = 0 := by
        intro k
        have h5 := Finset.sum_erase_add s (fun i => c i * f i k) hi₁
        rw [hz k] at h5
        rw [hci₁, zero_mul, add_zero] at h5
        exact h5
      have hone'' : ∀ i ∈ s.erase i₁, f i ⟨tOne N, hKone⟩ = 1 :=
        fun i hi => hone i (Finset.mem_of_mem_erase hi)
      have hmul'' : ∀ i ∈ s.erase i₁, ∀ a b : {k : Fin N → ℂ // k ∈ K},
          f i ⟨tmul a.1 b.1, hKm a.1 a.2 b.1 b.2⟩ = f i a * f i b :=
        fun i hi => hmul i (Finset.mem_of_mem_erase hi)
      have hdist'' : ∀ i ∈ s.erase i₁, ∀ j ∈ s.erase i₁, (∀ k, f i k = f j k) → i = j :=
        fun i hi j hj h => hdist i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) h
      intro i hi
      by_cases hii : i = i₁
      · rw [hii]; exact hci₁
      · exact ih (s.erase i₁) (Finset.erase_ssubset hi₁) c hone'' hmul'' hdist'' hrel₁ i
          (Finset.mem_erase.mpr ⟨hii, hi⟩)
    · have hle : s.card ≤ 1 := Nat.le_of_not_lt hcard
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · intro i hi
        rw [Finset.card_eq_zero.mp h0] at hi
        simp at hi
      · have h1 : s.card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have ha_mem : a ∈ s := by rw [ha]; exact Finset.mem_singleton_self a
        have hfa : f a ⟨tOne N, hKone⟩ = 1 := hone a ha_mem
        intro i hi
        rw [ha, Finset.mem_singleton] at hi
        rw [hi]
        have h := hz ⟨tOne N, hKone⟩
        rw [ha, Finset.sum_singleton, hfa, mul_one] at h
        exact h
  exact H s c hone hmul hdist hz

/-- **Character sums propagate from a subsemigroup to any compatible point.** If a finite
`ℂ`-linear combination of monomial characters vanishes on the subsemigroup `K ⊆ Tor N`, and if
characters that agree on `K` also agree at `y`, then the combination vanishes at `y`. -/
theorem char_sum_at_of_vanishing {N : ℕ} {K : Set (Fin N → ℂ)}
    (hKm : ∀ x ∈ K, ∀ y ∈ K, tmul x y ∈ K) (hKone : tOne N ∈ K) (hKtor : K ⊆ Tor N)
    {ι : Type*} (s : Finset ι) (S : ι → ℂ) (w : ι → Fin N → ℤ) (y : Fin N → ℂ)
    (hzero : ∀ k ∈ K, ∑ i ∈ s, S i * torChar (w i) k = 0)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, (∀ k ∈ K, torChar (w i) k = torChar (w j) k) →
      torChar (w i) y = torChar (w j) y) :
    ∑ i ∈ s, S i * torChar (w i) y = 0 := by
  classical
  have _ := hKtor
  let φ : ι → {k : Fin N → ℂ // k ∈ K} → ℂ := fun i => charOn K (w i)
  have hmaps : ∀ i ∈ s, φ i ∈ s.image φ := fun i hi => Finset.mem_image_of_mem φ hi
  -- the coefficient of each class of characters vanishes
  have hrel : ∀ g ∈ s.image φ,
      (∑ i ∈ s.filter (fun i => φ i = g), S i) = 0 := by
    have hone : ∀ g ∈ s.image φ, g ⟨tOne N, hKone⟩ = 1 := by
      intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
      simp only [φ, charOn]
      exact torChar_tOne (w i)
    have hmul : ∀ g ∈ s.image φ, ∀ a b : {k : Fin N → ℂ // k ∈ K},
        g ⟨tmul a.1 b.1, hKm a.1 a.2 b.1 b.2⟩ = g a * g b := by
      intro g hg a b
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
      simp only [φ, charOn]
      exact torChar_tmul (w i) a.1 b.1
    have hdist : ∀ g ∈ s.image φ, ∀ g' ∈ s.image φ, (∀ k, g k = g' k) → g = g' :=
      fun g _ g' _ h => funext h
    have hz : ∀ k : {k : Fin N → ℂ // k ∈ K},
        ∑ g ∈ s.image φ, (∑ i ∈ s.filter (fun i => φ i = g), S i) * g k = 0 := by
      intro k
      have h1 : ∑ g ∈ s.image φ, (∑ i ∈ s.filter (fun i => φ i = g), S i) * g k
          = ∑ g ∈ s.image φ, ∑ i ∈ s.filter (fun i => φ i = g), S i * φ i k := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [← hi.2]
      rw [h1, Finset.sum_fiberwise_of_maps_to hmaps (fun i => S i * φ i k)]
      simp only [φ, charOn]
      exact hzero k.1 k.2
    exact char_linIndep hKm hKone (s.image φ)
      (fun g => ∑ i ∈ s.filter (fun i => φ i = g), S i) (fun g => g) hone hmul hdist hz
  -- evaluate at `y` and sum the (vanishing) class coefficients
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => S i * torChar (w i) y)]
  refine Finset.sum_eq_zero fun g hg => ?_
  by_cases hemp : (s.filter (fun i => φ i = g)).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hemp
    rw [Finset.mem_filter] at hi₀
    have hconst : ∀ i ∈ s.filter (fun i => φ i = g), S i * torChar (w i) y
        = S i * torChar (w i₀) y := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hchars : ∀ k ∈ K, torChar (w i) k = torChar (w i₀) k := fun k hk => by
        have h2 : φ i ⟨k, hk⟩ = φ i₀ ⟨k, hk⟩ := by rw [hi.2, hi₀.2]
        simp only [φ, charOn] at h2
        exact h2
      rw [hcompat i hi.1 i₀ hi₀.1 hchars]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    have hAg : (∑ i ∈ s.filter (fun i => φ i = g), S i) = 0 := hrel g hg
    rw [hAg, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty]

end Work.BW

end

/- SOURCE: Submission.Work.BW.torus_closed_subgroup -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Closed subgroups of `0 × G_m^N` are kernels of their character lattice

`torus_closed_subgroup` is statement B2b of the Baker–Wüstholz multiplicity block: if `H` is a
Zariski-closed subgroup of `G = G_a × G_m^N` all of whose elements have vanishing `G_a`-coordinate,
then any point `y` of `0 × G_m^N` at which all characters trivial on `H` are trivial already lies
in `H`.

The proof evaluates a defining polynomial `f` at `(0,t)` for `t` in the torus part `K` of `H`,
rewrites the result as a character sum `∑ c, coeff c · χ_{c'} (t)` and applies the
character-independence lemma `char_sum_at_of_vanishing`.
-/

namespace Work.BW

open MvPolynomial

/-- Evaluation at a point of `0 × G_m^N`, expanded along the support of `f`. -/
lemma eval_cons_zero {N : ℕ} (f : MvPolynomial (Fin (N + 1)) ℂ) (t : Fin N → ℂ) :
    MvPolynomial.eval (Fin.cons (0 : ℂ) t) f =
      ∑ c ∈ f.support, f.coeff c *
        ((0 : ℂ) ^ (c 0) * torChar (fun i : Fin N => (c i.succ : ℤ)) t) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  rw [torChar, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zpow_natCast]

/-- **B2b.** A Zariski-closed subgroup of `0 × G_m^N` is the kernel of its character lattice. -/
theorem torus_closed_subgroup {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) (hH : IsClosedSubG H)
    (hH0 : ∀ h ∈ H, h 0 = 0) (y : Fin (N + 1) → ℂ) (hy : InG y) (hy0 : y 0 = 0)
    (hchar : ∀ m : Fin N → ℤ, (∀ h ∈ H, ∏ i, h i.succ ^ m i = 1) → ∏ i, y i.succ ^ m i = 1) :
    y ∈ H := by
  classical
  obtain ⟨hInG, hgone, hmul, hinv, S, hS⟩ := hH
  rw [hS]
  refine ⟨hy, fun f hf => ?_⟩
  -- the torus part `K` of `H`
  set K : Set (Fin N → ℂ) := {t | Fin.cons (0 : ℂ) t ∈ H} with hKdef
  have hKtor : K ⊆ Tor N := by
    intro t ht i
    rw [hKdef] at ht
    have h := (hInG (Fin.cons (0 : ℂ) t) ht) i
    simpa using h
  have hKm : ∀ x ∈ K, ∀ z ∈ K, tmul x z ∈ K := by
    intro x hx z hz
    rw [hKdef] at hx hz ⊢
    show Fin.cons (0 : ℂ) (tmul x z) ∈ H
    have heq : gmul (Fin.cons (0 : ℂ) x) (Fin.cons (0 : ℂ) z)
        = Fin.cons (0 : ℂ) (tmul x z) := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [gmul, tmul]
    rw [← heq]
    exact hmul _ hx _ hz
  have hKone : tOne N ∈ K := by
    rw [hKdef]
    show Fin.cons (0 : ℂ) (fun _ : Fin N => (1 : ℂ)) ∈ H
    simpa [gone] using hgone
  -- the defining polynomial vanishes on the torus part
  have hvan : ∀ t ∈ K, MvPolynomial.eval (Fin.cons (0 : ℂ) t) f = 0 := by
    intro t ht
    rw [hKdef] at ht
    rw [hS] at ht
    exact ht.2 f hf
  -- the character sum relation
  have hrel : ∀ t ∈ K, ∑ c ∈ f.support,
      (f.coeff c * (0 : ℂ) ^ (c 0)) * torChar (fun i : Fin N => (c i.succ : ℤ)) t = 0 := by
    intro t ht
    have h1 := hvan t ht
    rw [eval_cons_zero] at h1
    simpa only [mul_assoc] using h1
  -- compatibility at `y`
  have hcompat : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (∀ k ∈ K, torChar (fun a : Fin N => (i a.succ : ℤ)) k
        = torChar (fun a : Fin N => (j a.succ : ℤ)) k) →
      torChar (fun a : Fin N => (i a.succ : ℤ)) (fun a : Fin N => y a.succ)
        = torChar (fun a : Fin N => (j a.succ : ℤ)) (fun a : Fin N => y a.succ) := by
    intro i hi j hj hij
    set m : Fin N → ℤ := fun a => (i a.succ : ℤ) - (j a.succ : ℤ) with hmdef
    have hmK : m ∈ charLat K := by
      rw [mem_charLat_iff]
      intro k hk hkne
      have heq : (fun a : Fin N => (j a.succ : ℤ)) + m
          = (fun a : Fin N => (i a.succ : ℤ)) := by
        funext a; simp [hmdef]
      have h3 : torChar m k * torChar (fun a : Fin N => (j a.succ : ℤ)) k
          = torChar (fun a : Fin N => (i a.succ : ℤ)) k := by
        rw [mul_comm, ← torChar_add _ _ hkne, heq]
      have h5 : torChar m k * torChar (fun a : Fin N => (j a.succ : ℤ)) k
          = torChar (fun a : Fin N => (j a.succ : ℤ)) k := h3.trans (hij k hk)
      have h6 : torChar m k = 1 := by
        apply mul_right_cancel₀
          (torChar_ne_zero_of_ne (fun a : Fin N => (j a.succ : ℤ)) hkne)
        rw [one_mul]
        exact h5
      exact h6
    have hmchar : torChar m (fun a : Fin N => y a.succ) = 1 := by
      have h := hchar m ?_
      · simpa [torChar] using h
      · intro h hh
        have hhK : (fun a : Fin N => h a.succ) ∈ K := by
          rw [hKdef]
          show Fin.cons (0 : ℂ) (fun a : Fin N => h a.succ) ∈ H
          have heq : h = Fin.cons (0 : ℂ) (fun a : Fin N => h a.succ) := by
            funext a
            refine Fin.cases ?_ ?_ a
            · simpa using hH0 h hh
            · intro b; simp
          rwa [← heq]
        have hhne : ∀ a : Fin N, h a.succ ≠ 0 := fun a => (hInG h hh) a
        simpa [torChar] using (mem_charLat_iff.mp hmK) _ hhK hhne
    have : torChar (fun a : Fin N => (i a.succ : ℤ)) (fun a : Fin N => y a.succ)
        = torChar (fun a : Fin N => (j a.succ : ℤ)) (fun a : Fin N => y a.succ) := by
      have heq : (fun a : Fin N => (j a.succ : ℤ)) + m
          = (fun a : Fin N => (i a.succ : ℤ)) := by
        funext a; simp [hmdef]
      have hyne : ∀ a : Fin N, y a.succ ≠ 0 := fun a => hy a
      rw [← heq, torChar_add _ _ hyne, hmchar, mul_one]
    exact this
  -- the character-independence lemma
  have hmain := char_sum_at_of_vanishing hKm hKone hKtor f.support
    (fun c => f.coeff c * (0 : ℂ) ^ (c 0)) (fun c a => (c a.succ : ℤ))
    (fun a : Fin N => y a.succ) hrel hcompat
  have hyeq : y = Fin.cons (0 : ℂ) (fun a : Fin N => y a.succ) := by
    funext a
    refine Fin.cases ?_ ?_ a
    · simpa using hy0
    · intro b; simp
  rw [hyeq, eval_cons_zero]
  simpa only [mul_assoc] using hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_ptTheta_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem eval_ptTheta_eq {N : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ) (θ : Fin N → ℂ) (t : ℕ) :
    MvPolynomial.eval (ptTheta θ t) P =
      ∑ a ∈ P.support, (∏ i : Fin N, θ i ^ (a i.succ)) ^ t *
        (P.coeff a * (t : ℂ) ^ (a 0)) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_succ]
  simp only [ptTheta, Fin.cons_zero, Fin.cons_succ]
  have h2 : (∏ x : Fin N, (θ x ^ t) ^ d x.succ) = ∏ i : Fin N, θ i ^ (d i.succ * t) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, mul_comm]
  have h1 : (∏ i : Fin N, θ i ^ d i.succ) ^ t = ∏ i : Fin N, θ i ^ (d i.succ * t) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
  rw [h1, h2]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_gpow_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluation of a polynomial at the point `(t·a, y₁^t, …, y_N^t)` of `G = G_a × G_m^N`
(the `t`-th power of the point `(a, y₁, …, y_N)`), expanded along the monomials of `f`.
The proof is the same computation as the existing sibling
`Submission.Work.BW.eval_ptTheta_eq` (the case `a = 1`), i.e. `MvPolynomial.eval_eq'`
followed by `Fin.prod_univ_succ`, `Finset.prod_pow` and `pow_mul`. -/
theorem eval_gpow_eq {N : ℕ} (f : MvPolynomial (Fin (N + 1)) ℂ) (y : Fin N → ℂ) (a : ℂ) (t : ℕ) :
    MvPolynomial.eval (Fin.cons ((t : ℂ) * a) (fun i : Fin N => y i ^ t)) f =
      ∑ m ∈ f.support, (∏ i : Fin N, y i ^ (m i.succ)) ^ t *
        (f.coeff m * a ^ (m 0) * (t : ℂ) ^ (m 0)) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h1 : (∏ i : Fin N, y i ^ d i.succ) ^ t = ∏ i : Fin N, y i ^ (d i.succ * t) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
  have h2 : (∏ x : Fin N, (y x ^ t) ^ d x.succ) = ∏ i : Fin N, y i ^ (d i.succ * t) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, mul_comm]
  rw [h1, h2]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.expPoly_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace Work.BW

noncomputable section

/-- The finite-difference operator on complex polynomials based at `w`:
`Op w Q = C w * taylor 1 Q - Q`, i.e. `(Op w Q)(x) = w · Q(x + 1) - Q(x)`.
Iterating `Op (z i / z i₀)` kills the `i₀`-component of an exponential-polynomial identity
(the base `1` component drops degree) and leaves the other bases unchanged. -/
def Op (w : ℂ) (Q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C w * Polynomial.taylor (1 : ℂ) Q - Q

@[simp] lemma Op_zero (w : ℂ) : Op w 0 = 0 := by simp [Op]

/-- Evaluation of the finite-difference operator. -/
lemma Op_eval (w : ℂ) (Q : Polynomial ℂ) (x : ℂ) :
    (Op w Q).eval x = w * Q.eval (x + 1) - Q.eval x := by
  simp only [Op, eval_sub, eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X]

/-- One finite-difference step applied simultaneously to a family of polynomials: the
`wᵢ`-weighted sums of the `Op`-images equal the difference of the shifted and unshifted sums. -/
lemma sum_step {ι : Type*} (s : Finset ι) (w : ι → ℂ) (R : ι → Polynomial ℂ) (t : ℕ) :
    ∑ i ∈ s, (w i) ^ t * (Op (w i) (R i)).eval (t : ℂ)
      = ∑ i ∈ s, (w i) ^ (t + 1) * (R i).eval ((t + 1 : ℕ) : ℂ)
        - ∑ i ∈ s, (w i) ^ t * (R i).eval (t : ℂ) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Op_eval, pow_succ]
  push_cast
  ring

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.expPoly_zeros -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Zero lemma for exponential polynomials

If a function of the form `t ↦ ∑ᵢ zᵢ^t · pᵢ(t)` over a finite index set `s`, where the distinct
values of `z` number `m`, the polynomials `pᵢ` have degree `≤ d`, and the function vanishes at
`t = 0, 1, …, S` with `(d+1)·m ≤ S+1`, then it vanishes for *every* `t`.

The proof is by induction on the total "weight" `∑_{a} (deg Q_a + 1)` over the distinct bases,
using the finite-difference step `f(t+1) - a₀·f(t)`, which lowers the degree of the `a₀`-component
by one and leaves the others unchanged (or lowers them too).
-/

open Polynomial

namespace Work.BW

/-- Weight of a polynomial: `deg + 1`, with the zero polynomial having weight `0`. This is exactly
the number of "basis monomials" `t ↦ z^t t^k` (`0 ≤ k ≤ deg`) attached to a nonzero polynomial. -/
noncomputable def wt (p : Polynomial ℂ) : ℕ := if p = 0 then 0 else p.natDegree + 1

/-- Total weight of a family of polynomials indexed by a finite set of complex bases. -/
noncomputable def wgt (A : Finset ℂ) (Q : ℂ → Polynomial ℂ) : ℕ := ∑ a ∈ A, wt (Q a)

/-- The finite-difference transform of a family `Q` at the base `a₀`:
`(stepPoly Q a₀) a = C a · taylor 1 (Q a) - C a₀ · Q a`. -/
noncomputable def stepPoly (Q : ℂ → Polynomial ℂ) (a0 : ℂ) : ℂ → Polynomial ℂ :=
  fun a => Polynomial.C a * Polynomial.taylor (1 : ℂ) (Q a) - Polynomial.C a0 * Q a

lemma wt_zero : wt (0 : Polynomial ℂ) = 0 := by simp [wt]

lemma wt_eq {p : Polynomial ℂ} (hp : p ≠ 0) : wt p = p.natDegree + 1 := by
  simp only [wt]; rw [if_neg hp]

/-- The polynomial `q(X+1) - q(X)` drops degree by (at least) one. -/
lemma natDegree_taylor_one_sub_le (q : Polynomial ℂ) :
    (Polynomial.taylor (1 : ℂ) q - q).natDegree ≤ q.natDegree - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_sub]
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
  · have hm0 : m ≠ 0 := by omega
    have hcq : q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero h0
    rw [hcq, hq]
    simp [Polynomial.coeff_C, hm0]
  · have hmge : q.natDegree ≤ m := by omega
    rcases lt_or_eq_of_le hmge with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hlt),
          coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
    · subst heq
      have hthis : (Polynomial.taylor (1 : ℂ) q).coeff q.natDegree = q.coeff q.natDegree := by
        have e : (Polynomial.taylor (1 : ℂ) q).natDegree = q.natDegree := natDegree_taylor q 1
        conv_lhs => rw [← e]
        rw [coeff_natDegree, leadingCoeff_taylor, coeff_natDegree]
      rw [hthis, sub_self]

lemma taylor_one_ne_zero_iff (p : Polynomial ℂ) : Polynomial.taylor (1 : ℂ) p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; exact h (by rw [hp]; simp)
  · intro hp h
    have h2 : (Polynomial.taylor (1 : ℂ) p).leadingCoeff = 0 := by rw [h]; simp
    rw [leadingCoeff_taylor] at h2
    exact (leadingCoeff_ne_zero.mpr hp) h2

lemma wt_C_mul_le (c : ℂ) (p : Polynomial ℂ) : wt (C c * p) ≤ wt p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [wt]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [wt]
    · rw [wt_eq (mul_ne_zero (C_ne_zero.mpr hc) hp), wt_eq hp, natDegree_C_mul hc]

lemma wt_taylor (p : Polynomial ℂ) : wt (Polynomial.taylor (1 : ℂ) p) = wt p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [wt]
  · rw [wt_eq hp, wt_eq ((taylor_one_ne_zero_iff p).mpr hp), natDegree_taylor]

lemma wt_sub_le (p q : Polynomial ℂ) : wt (p - q) ≤ max (wt p) (wt q) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [wt]
    · rw [zero_sub, wt_eq (neg_ne_zero.mpr hq), natDegree_neg, wt_eq hq]
      exact le_max_right _ _
  · rcases eq_or_ne q 0 with rfl | hq
    · rw [sub_zero, wt_eq hp]
      exact le_max_left _ _
    · rcases eq_or_ne (p - q) 0 with hpq | hpq
      · rw [hpq, wt_zero]; exact Nat.zero_le _
      · rw [wt_eq hpq, wt_eq hp, wt_eq hq]
        calc (p - q).natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
              Nat.add_le_add_right (natDegree_sub_le p q) 1
          _ = max (p.natDegree + 1) (q.natDegree + 1) := (max_add_add_right _ _ _).symm

lemma wt_taylor_sub_le (p : Polynomial ℂ) :
    wt (Polynomial.taylor (1 : ℂ) p - p) ≤ p.natDegree := by
  by_cases h : Polynomial.taylor (1 : ℂ) p - p = 0
  · rw [h, wt_zero]; exact Nat.zero_le _
  · have hp1 : 1 ≤ p.natDegree := by
      rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
      · exact absurd (by
          have hq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero h0
          rw [hq]; simp [taylor_apply]) h
      · exact hpos
    rw [wt_eq h]
    have hd := natDegree_taylor_one_sub_le p
    omega

/-- For `a ≠ a₀` the differenced component keeps its weight. -/
lemma wt_step_off (c d : ℂ) (R : Polynomial ℂ) :
    wt (C c * Polynomial.taylor (1 : ℂ) R - C d * R) ≤ wt R := by
  have h1 : wt (C c * Polynomial.taylor (1 : ℂ) R) ≤ wt R :=
    le_trans (wt_C_mul_le c _) (le_of_eq (wt_taylor R))
  have h2 : wt (C d * R) ≤ wt R := wt_C_mul_le d R
  exact le_trans (wt_sub_le _ _) (max_le h1 h2)

/-- The weight strictly decreases under the finite-difference step at a nonzero component. -/
lemma wgt_step (A : Finset ℂ) (Q : ℂ → Polynomial ℂ) (a0 : ℂ) (ha0 : a0 ∈ A)
    (hQ : Q a0 ≠ 0) : wgt A (stepPoly Q a0) ≤ wgt A Q - 1 := by
  have hsplit1 : wgt A Q = wt (Q a0) + ∑ a ∈ A.erase a0, wt (Q a) :=
    (Finset.add_sum_erase A (fun a => wt (Q a)) ha0).symm
  have hsplit2 : wgt A (stepPoly Q a0) =
      wt (stepPoly Q a0 a0) + ∑ a ∈ A.erase a0, wt (stepPoly Q a0 a) :=
    (Finset.add_sum_erase A (fun a => wt (stepPoly Q a0 a)) ha0).symm
  rw [hsplit1, hsplit2]
  have hdiag : wt (stepPoly Q a0 a0) ≤ (Q a0).natDegree := by
    have heq : stepPoly Q a0 a0 = C a0 * (Polynomial.taylor (1 : ℂ) (Q a0) - Q a0) := by
      simp only [stepPoly]; ring
    rw [heq]
    exact le_trans (wt_C_mul_le a0 _) (wt_taylor_sub_le (Q a0))
  have hrest : ∑ a ∈ A.erase a0, wt (stepPoly Q a0 a) ≤ ∑ a ∈ A.erase a0, wt (Q a) :=
    Finset.sum_le_sum (fun a _ => wt_step_off a a0 (Q a))
  rw [wt_eq hQ]
  calc wt (stepPoly Q a0 a0) + ∑ a ∈ A.erase a0, wt (stepPoly Q a0 a)
      ≤ (Q a0).natDegree + ∑ a ∈ A.erase a0, wt (Q a) := add_le_add hdiag hrest
    _ = (Q a0).natDegree + 1 + ∑ a ∈ A.erase a0, wt (Q a) - 1 := by omega

/-- The finite-difference identity: `∑_a aᵗ (stepPoly Q a₀ a)(t) = F(t+1) - a₀·F(t)`. -/
lemma step_identity (A : Finset ℂ) (Q : ℂ → Polynomial ℂ) (a0 : ℂ) (t : ℕ) :
    (∑ a ∈ A, a ^ t * ((stepPoly Q a0 a).eval (t : ℂ)))
      = (∑ a ∈ A, a ^ (t + 1) * (Q a).eval ((t + 1 : ℕ) : ℂ))
        - a0 * (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hev : (stepPoly Q a0 a).eval (t : ℂ)
      = a * (Q a).eval ((t : ℂ) + 1) - a0 * (Q a).eval (t : ℂ) := by
    simp only [stepPoly, eval_sub, eval_mul, eval_C, taylor_apply, eval_comp, eval_add,
      eval_X]
  rw [hev, pow_succ]
  push_cast
  ring

/-- Core zero lemma: a nonzero exponential polynomial over a *set* of distinct complex bases
weighted by `wgt` cannot vanish on `wgt` consecutive values `0, …, wgt-1` unless it is zero. -/
theorem expPoly_core (A : Finset ℂ) (Q : ℂ → Polynomial ℂ)
    (h : ∀ t : ℕ, t < wgt A Q → (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) = 0) :
    ∀ t : ℕ, (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) = 0 := by
  suffices H : ∀ N, ∀ (A : Finset ℂ) (Q : ℂ → Polynomial ℂ), wgt A Q = N →
      (∀ t : ℕ, t < wgt A Q → (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) = 0) →
      ∀ t : ℕ, (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) = 0 by
    exact H _ A Q rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A Q hN hzero
    by_cases hex : ∃ a ∈ A, Q a ≠ 0
    · obtain ⟨a0, ha0, hQa0⟩ := hex
      have hwpos : 1 ≤ wgt A Q := by
        have hle : wt (Q a0) ≤ wgt A Q := by
          rw [wgt]
          exact Finset.single_le_sum (f := fun a => wt (Q a)) (fun a _ => Nat.zero_le _) ha0
        rw [wt_eq hQa0] at hle
        omega
      have hw' : wgt A (stepPoly Q a0) ≤ wgt A Q - 1 := wgt_step A Q a0 ha0 hQa0
      have hlt : wgt A (stepPoly Q a0) < N := by rw [← hN]; omega
      have hzero' : ∀ t : ℕ, t < wgt A (stepPoly Q a0) →
          (∑ a ∈ A, a ^ t * ((stepPoly Q a0 a).eval (t : ℂ))) = 0 := by
        intro t ht
        have ht1 : t + 1 < wgt A Q := by omega
        have ht0 : t < wgt A Q := by omega
        rw [step_identity A Q a0 t, hzero (t + 1) ht1, hzero t ht0, mul_zero, sub_zero]
      have hrec : ∀ t : ℕ, (∑ a ∈ A, a ^ t * ((stepPoly Q a0 a).eval (t : ℂ))) = 0 :=
        ih (wgt A (stepPoly Q a0)) hlt A (stepPoly Q a0) rfl hzero'
      have hstep : ∀ t : ℕ, (∑ a ∈ A, a ^ (t + 1) * (Q a).eval ((t + 1 : ℕ) : ℂ))
          = a0 * (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) := by
        intro t
        have h1 := hrec t
        rw [step_identity A Q a0 t, sub_eq_zero] at h1
        exact h1
      have h0 : (∑ a ∈ A, a ^ 0 * (Q a).eval ((0 : ℕ) : ℂ)) = 0 := hzero 0 hwpos
      intro t
      induction t with
      | zero => simpa using h0
      | succ n ih2 => rw [hstep n, ih2, mul_zero]
    · intro t
      refine Finset.sum_eq_zero (fun a ha => ?_)
      have hqa : Q a = 0 := by
        by_contra hc
        exact hex ⟨a, ha, hc⟩
      rw [hqa]; simp

/-- **Zero lemma for exponential polynomials.** If `∑ᵢ zᵢᵗ pᵢ(t)` vanishes for `t = 0, …, S`
where `S + 1 ≥ (d+1)·#{distinct values of z}` and `deg pᵢ ≤ d`, then it vanishes for all `t`. -/
theorem expPoly_zeros {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) (p : ι → Polynomial ℂ)
    (d : ℕ) (hp : ∀ i ∈ s, (p i).natDegree ≤ d) (S : ℕ)
    (hS : (d + 1) * (s.image z).card ≤ S + 1)
    (hzero : ∀ t, t ≤ S → ∑ i ∈ s, z i ^ t * (p i).eval (t : ℂ) = 0) :
    ∀ t : ℕ, ∑ i ∈ s, z i ^ t * (p i).eval (t : ℂ) = 0 := by
  classical
  set A : Finset ℂ := s.image z with hA
  set Q : ℂ → Polynomial ℂ := (fun a => ∑ i ∈ s.filter (fun i => z i = a), p i) with hQ
  -- Fiber decomposition: the grouped sum equals the original sum.
  have hfib : ∀ t : ℕ, (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ))
      = ∑ i ∈ s, z i ^ t * (p i).eval (t : ℂ) := by
    intro t
    have hmap : ∀ i ∈ s, z i ∈ A := by
      intro i hi; rw [hA]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => z i ^ t * (p i).eval (t : ℂ))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hQ]
    simp only
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.mp hi).2]
  -- Degree bound after grouping.
  have hQdeg : ∀ a ∈ A, (Q a).natDegree ≤ d := by
    intro a _
    rw [hQ]
    exact Polynomial.natDegree_sum_le_of_forall_le (s.filter (fun i => z i = a)) (fun i => p i)
      (fun i hi => hp i (Finset.mem_of_mem_filter i hi))
  have hwbound : wgt A Q ≤ A.card * (d + 1) := by
    rw [wgt]
    calc ∑ a ∈ A, wt (Q a) ≤ ∑ _a ∈ A, (d + 1) :=
          Finset.sum_le_sum (fun a ha => by
            rcases eq_or_ne (Q a) 0 with hq | hq
            · rw [hq, wt_zero]; exact Nat.zero_le _
            · rw [wt_eq hq]; exact Nat.add_le_add_right (hQdeg a ha) 1)
      _ = A.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hzero' : ∀ t, t < wgt A Q → (∑ a ∈ A, a ^ t * (Q a).eval (t : ℂ)) = 0 := by
    intro t ht
    have htS : t ≤ S := by
      have hle : wgt A Q ≤ S + 1 := by
        refine le_trans hwbound ?_
        rw [hA, mul_comm]
        exact hS
      omega
    rw [hfib t]
    exact hzero t htS
  intro t
  rw [← hfib t]
  exact expPoly_core A Q hzero' t

end Work.BW

end

/- SOURCE: Submission.Work.BW.Op_one_iterate_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- `Op 1` is the forward difference operator; on the level of `natDegree` it at least drops the
degree by one (in the truncated sense, which also covers the constant polynomials). -/
lemma natDegree_Op_one_le (Q : Polynomial ℂ) :
    (Op (1 : ℂ) Q).natDegree ≤ Q.natDegree - 1 := by
  have h : Op (1 : ℂ) Q = Polynomial.taylor (1 : ℂ) Q - Q := by simp [Op]
  rw [h]
  exact natDegree_taylor_one_sub_le Q

/-- When `Op 1 Q` does not vanish, it strictly lowers the degree. (The only polynomials for which
`Op 1 Q` vanishes are the constants, and for those `natDegree Q = 0`.) -/
lemma natDegree_Op_one_lt (Q : Polynomial ℂ) (hQ : Op (1 : ℂ) Q ≠ 0) :
    (Op (1 : ℂ) Q).natDegree < Q.natDegree := by
  have hle := natDegree_Op_one_le Q
  have hpos : 1 ≤ Q.natDegree := by
    by_contra h
    have h0 : Q.natDegree = 0 := by omega
    apply hQ
    rw [eq_C_of_natDegree_eq_zero h0]
    simp [Op]
  omega

/-- Invariant along the iteration of the forward difference operator: either the `m`-th iterate has
already vanished, or its degree has dropped by at least `m`. -/
lemma iterate_Op_one_eq_zero_or (m : ℕ) (Q : Polynomial ℂ) :
    ((Op (1 : ℂ))^[m]) Q = 0 ∨ (((Op (1 : ℂ))^[m]) Q).natDegree + m ≤ Q.natDegree := by
  induction m generalizing Q with
  | zero => right; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    rcases ih (Op (1 : ℂ) Q) with h | h
    · exact Or.inl h
    · by_cases h0 : Op (1 : ℂ) Q = 0
      · refine Or.inl ?_
        rw [h0, Function.iterate_fixed (show Op (1 : ℂ) 0 = 0 by simp [Op])]
      · refine Or.inr ?_
        have hlt := natDegree_Op_one_lt Q h0
        omega

/-- Iterating the forward difference operator `Op 1` more than `natDegree` times kills the
polynomial. -/
theorem Op_one_iterate_zero (Q : Polynomial ℂ) :
    ((Work.BW.Op (1 : ℂ))^[Q.natDegree + 1]) Q = 0 := by
  rcases iterate_Op_one_eq_zero_or (Q.natDegree + 1) Q with h | h
  · exact h
  · omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.Op_iterate_eq_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- If `w ≠ 1`, the finite-difference operator `Op w` is injective on complex
polynomials: it has no nonzero kernel. Indeed `Op w Q = 0` means
`C w * taylor 1 Q = Q`, and comparing leading coefficients (the translation
`taylor 1` preserves the leading coefficient) gives `w * lc(Q) = lc(Q)`, whence
`lc(Q) = 0`, i.e. `Q = 0`, as soon as `w ≠ 1`. -/
lemma Op_eq_zero_of_ne_one {w : ℂ} (hw : w ≠ 1) {Q : Polynomial ℂ}
    (h : Op w Q = 0) : Q = 0 := by
  rw [Op] at h
  have hQ : C w * taylor (1 : ℂ) Q = Q := sub_eq_zero.mp h
  by_contra hne
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hc : w * Q.leadingCoeff = Q.leadingCoeff := by
    have h1 := congrArg Polynomial.leadingCoeff hQ
    rwa [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_taylor] at h1
  exact hw (mul_right_cancel₀ hlc (by rw [one_mul]; exact hc))

/-- `Op w` is additive in the polynomial argument. -/
lemma Op_sub_apply (w : ℂ) (P R : Polynomial ℂ) :
    Op w (P - R) = Op w P - Op w R := by
  simp only [Op, taylor_apply, sub_comp]
  ring

/-- For `w ≠ 1` the finite-difference operator `Op w` is injective. -/
lemma Op_injective_of_ne_one {w : ℂ} (hw : w ≠ 1) : Function.Injective (Op w) := by
  intro P R hPR
  have hz : Op w (P - R) = 0 := by
    rw [Op_sub_apply, hPR, sub_self]
  exact sub_eq_zero.mp (Op_eq_zero_of_ne_one hw hz)

theorem Op_iterate_eq_zero {w : ℂ} (hw : w ≠ 1) (Q : Polynomial ℂ) (k : ℕ)
    (h : ((Work.BW.Op w)^[k]) Q = 0) : Q = 0 := by
  have hk0 : ((Work.BW.Op w)^[k]) 0 = 0 :=
    Function.iterate_fixed (Work.BW.Op_zero w) k
  have hinj := Function.Injective.iterate (Op_injective_of_ne_one hw) k
  exact hinj (h.trans hk0.symm)

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_step_iterate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Iterating the finite-difference step `Op` preserves the identity
`∑ᵢ wᵢ^t · Rᵢ(t) = 0`: this is `sum_step` run backwards, since
`∑ᵢ wᵢ^t (Op wᵢ Rᵢ)(t) = A_{t+1}(R) - A_t(R)` with `A_t(R) = ∑ᵢ wᵢ^t Rᵢ(t)`. -/
theorem sum_step_iterate {ι : Type*} (s : Finset ι) (w : ι → ℂ) (Q : ι → Polynomial ℂ)
    (h : ∀ t : ℕ, ∑ i ∈ s, (w i) ^ t * (Q i).eval (t : ℂ) = 0) (k : ℕ) :
    ∀ t : ℕ, ∑ i ∈ s, (w i) ^ t * (((Work.BW.Op (w i))^[k]) (Q i)).eval (t : ℂ) = 0 := by
  induction k with
  | zero =>
    intro t
    simpa using h t
  | succ k ih =>
    intro t
    simp only [Function.iterate_succ_apply']
    rw [sum_step s w (fun i => ((Work.BW.Op (w i))^[k]) (Q i)) t]
    rw [ih (t + 1), ih t]
    ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.div_base_vanish -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Rescaling every base of a vanishing exponential-polynomial identity by a fixed nonzero constant
`z a` preserves the identity: `∑ i ∈ s, z i^t Q i t = 0` implies
`∑ i ∈ s, (z i / z a)^t Q i t = 0` (divide through by `z a^t`). -/
theorem div_base_vanish {ι : Type*} (s : Finset ι) (z : ι → ℂ) (Q : ι → Polynomial ℂ) (a : ι)
    (hza : z a ≠ 0)
    (h : ∀ t : ℕ, ∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ) = 0) :
    ∀ t : ℕ, ∑ i ∈ s, (z i / z a) ^ t * (Q i).eval (t : ℂ) = 0 := by
  intro t
  have key : ∀ i ∈ s, (z i / z a) ^ t * (Q i).eval (t : ℂ)
      = (z i ^ t * (Q i).eval (t : ℂ)) / (z a) ^ t := by
    intro i _
    rw [div_pow]
    ring
  calc ∑ i ∈ s, (z i / z a) ^ t * (Q i).eval (t : ℂ)
      = ∑ i ∈ s, (z i ^ t * (Q i).eval (t : ℂ)) / (z a) ^ t := Finset.sum_congr rfl key
    _ = (∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ)) / (z a) ^ t := (Finset.sum_div s _ _).symm
    _ = 0 := by rw [h t, zero_div]

end Work.BW

end

/- SOURCE: Submission.Work.BW.expPoly_indep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace Work.BW

/-- Linear independence of the exponential monomials `t ↦ z i ^ t * (Q i).eval t`: if
`t ↦ ∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ)` vanishes for every `t : ℕ`, and the bases `z i` are
non-zero and pairwise distinct on `s`, then every `Q i` is the zero polynomial.
(Proof: strong induction on `s.card`.  Pick `i₀ ∈ s` with `Q i₀ ≠ 0` and set `z' i = z i / z i₀`, so
that `z' i₀ = 1`.  Applying the finite-difference operator
`Q ↦ C (z' i) * taylor 1 (Q i) - Q i` `((Q i₀).natDegree + 1)` times kills the `i₀`-component
(the base `1` component drops degree each time, `Polynomial.natDegree_taylor_one_sub_le`) and
leaves the other bases unchanged, giving the same vanishing identity for the resulting family on
`s.erase i₀`; the induction hypothesis makes each remaining component zero, i.e.
`z' i * Q i (t+1) = Q i t`, which forces `Q i = 0` since `z' i ≠ 1`; finally `z i₀ ≠ 0` and the
original identity force `Q i₀ = 0`.) -/
theorem expPoly_indep {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ)
    (Q : ι → Polynomial ℂ)
    (hz : ∀ i ∈ s, z i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j)
    (h : ∀ t : ℕ, ∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ) = 0) :
    ∀ i ∈ s, Q i = 0 := by
  classical
  -- Strong induction on the finite set, phrased through `Finset.induction_on`.
  have key : ∀ s : Finset ι, ∀ (z : ι → ℂ) (Q : ι → Polynomial ℂ),
      (∀ i ∈ s, z i ≠ 0) → (∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j) →
      (∀ t : ℕ, ∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ) = 0) →
      ∀ i ∈ s, Q i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro z Q hz hinj h i hi
        exact absurd hi (Finset.notMem_empty i)
    | insert a s ha ih =>
        intro z Q hz hinj h
        have hza : z a ≠ 0 := hz a (Finset.mem_insert_self a s)
        -- Divide all bases by `z a`, so that the base `a` becomes `1`.
        let w : ι → ℂ := fun i => z i / z a
        have hwa : w a = 1 := by dsimp only [w]; exact div_self hza
        have hzeq : ∀ i, z i = w i * z a := by
          intro i
          dsimp only [w]
          rw [div_mul_cancel₀ (z i) hza]
        have hw0 : ∀ t : ℕ, ∑ i ∈ insert a s, (w i) ^ t * (Q i).eval (t : ℂ) = 0 :=
          div_base_vanish (insert a s) z Q a hza h
        -- Apply the finite-difference operator `Op (w i)` `natDegree (Q a) + 1` times.
        let R : ι → Polynomial ℂ := fun i => ((Op (w i))^[(Q a).natDegree + 1]) (Q i)
        have hR0 : ∀ t : ℕ, ∑ i ∈ insert a s, (w i) ^ t * (R i).eval (t : ℂ) = 0 := by
          intro t
          exact sum_step_iterate (insert a s) w Q hw0 ((Q a).natDegree + 1) t
        -- The `a`-component is annihilated (its base is `1`).
        have hRa : R a = 0 := by
          dsimp only [R]
          rw [hwa]
          exact Op_one_iterate_zero (Q a)
        have hRs : ∀ t : ℕ, ∑ i ∈ s, (w i) ^ t * (R i).eval (t : ℂ) = 0 := by
          intro t
          have ht := hR0 t
          rw [Finset.sum_insert ha] at ht
          simp only [hRa, Polynomial.eval_zero, mul_zero, zero_add] at ht
          exact ht
        -- Induction hypothesis on the remaining set `s`.
        have hz' : ∀ i ∈ s, w i ≠ 0 := by
          intro i hi
          dsimp only [w]
          exact div_ne_zero (hz i (Finset.mem_insert_of_mem hi)) hza
        have hinj' : ∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j := by
          intro i hi j hj hij
          refine hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) ?_
          rw [hzeq i, hzeq j, hij]
        have hQs : ∀ i ∈ s, Q i = 0 := by
          intro i hi
          have hRi : R i = 0 := ih w R hz' hinj' hRs i hi
          have hwi1 : w i ≠ 1 := by
            intro hwi
            have hia : i = a := by
              refine hinj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) ?_
              rw [hzeq i, hwi, one_mul]
            exact ha (hia ▸ hi)
          dsimp only [R] at hRi
          exact Op_iterate_eq_zero hwi1 (Q i) ((Q a).natDegree + 1) hRi
        -- Finally `Q a = 0` from the original identity.
        have hQa : Q a = 0 := by
          have heval : ∀ t : ℕ, (Q a).eval (t : ℂ) = 0 := by
            intro t
            have ht := h t
            rw [Finset.sum_insert ha] at ht
            have hsum0 : ∑ i ∈ s, z i ^ t * (Q i).eval (t : ℂ) = 0 := by
              refine Finset.sum_eq_zero (fun i hi => ?_)
              rw [hQs i hi, Polynomial.eval_zero, mul_zero]
            rw [hsum0, add_zero] at ht
            exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero t hza)
          refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
          refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
            (f := fun t : ℕ => (t : ℂ)) (Nat.cast_injective))
          rintro x ⟨t, rfl⟩
          exact heval t
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hQa
        · exact hQs i hi
  exact key s z Q hz hinj h

end Work.BW

end

/- SOURCE: Submission.Work.BW.closedSub_jordan -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# B2a: the Jordan splitting for `G_a × G_m^N`

Node `closedSub_jordan` of the split of `zero_estimate_stepwise` (block B2 of DESIGN_B.md): a
Zariski-closed subgroup `H` of `G = G_a × G_m^N` contains the torus part `(0, y)` of each of its
elements `(a, y) = a₀ × (y_1, …, y_N)`, and contains the whole `G_a`-line `{(b, 1, …, 1)}` as soon
as some element of `H` has `a₀ ≠ 0`.

Proof.  Let `f` be a polynomial vanishing on `H` and let `(a₀, y) ∈ H` with `y_i ≠ 0`.  The
`t`-th powers `(a₀, y)^t = (t·a₀, y₁^t, …, y_N^t)` lie in `H` (`gpow`, `gpow_zero`, `gpow_succ`),
so `t ↦ f((a₀,y)^t)` vanishes for every `t : ℕ`.  Expanding `eval` in monomials
(`eval_gpow_eq`), grouping the monomials `m` of `f` by their character value
`lam = ∏_i y_i^{m_{i.succ}}` and normalising, this reads

  `∑ m, (z m)^t * (Q m).eval t = 0`  with  `Q m = monomial (m 0) (f.coeff m * a₀^{m 0})`,

an identity of exponential polynomials.  Linear independence of the monomials `t ↦ lam^t * N(t)`
(`expPoly_indep`, applied after regrouping the fibres with `fiber_eval_pow`) kills every fibre sum
`QA lam = ∑_{z m = lam} Q m`.  Evaluating the resulting identities
`∑_lam mu_lam (QA lam).eval c = 0` at `c = 0`, `mu_lam = lam` yields `f(0, y) = 0` (the torus
part of `(a₀, y)` is in `H`), and at `c = b/a₀`, `mu_lam = 1` (using `a₀ ≠ 0`) yields
`f(b, 1, …, 1) = 0` for all `b`.

Here `Submission.Work.BW.eval_gpow_eq` and `Submission.Work.BW.expPoly_indep` are the two
delegated auxiliary lemmas; the rest of the argument (fibre regrouping, the group powers and the
two evaluations) is in this file.  The lemmas `gpow`, `gpow_zero`, `gpow_succ` and `jordan_aux`
are reusable by the sibling nodes B2b (`closedSub_torus`) and B2c (`closedSub_structure`).
-/

namespace Work.BW

open Polynomial

/-! ### Auxiliary lemmas -/

/-- Regrouping a sum over the fibres of a map `z : ι → ℂ`: the value at `x` of the exponential
polynomial attached to the fibre sums `∑_{z m = lam} Q m` equals `∑ m (z m)^t * (Q m)(x)`. -/
lemma fiber_eval_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ)
    (Q : ι → Polynomial ℂ) (t : ℕ) (x : ℂ) :
    ∑ lam ∈ s.image z, lam ^ t * (∑ m ∈ s.filter (fun m => z m = lam), Q m).eval x
      = ∑ m ∈ s, z m ^ t * (Q m).eval x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image z) (g := z)
    (f := fun m => z m ^ t * (Q m).eval x) (fun m hm => Finset.mem_image_of_mem z hm)]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.mp hm).2]

/-- `t`-th power of the point `a` of `G = G_a × G_m^N` in the group law
`(u, y) · (v, z) = (u + v, y z)`. -/
noncomputable def gpow {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℕ) : Fin (N + 1) → ℂ :=
  Fin.cons ((t : ℂ) * a 0) (fun i : Fin N => a i.succ ^ t)

lemma gpow_zero {N : ℕ} (a : Fin (N + 1) → ℂ) : gpow a 0 = gone N := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [gpow, gone]

lemma gpow_succ {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℕ) :
    gpow a (t + 1) = gmul a (gpow a t) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [gpow, gmul, Fin.cons_zero, Nat.cast_add, Nat.cast_one]
    ring
  · intro j
    simp only [gpow, gmul, Fin.cons_succ, pow_succ]
    ring

/-- If `f` vanishes at the `t`-th powers `(t·a₀, y₁^t, …, y_N^t)` of the point `(a₀, y)` of
`G = G_a × G_m^N` (with all `y i ≠ 0`) for every `t : ℕ`, then `f` vanishes at the torus point
`(0, y)`, and — provided `a₀ ≠ 0` — at every point `(b, 1, …, 1)`.

Indeed, `t ↦ f((a₀,y)^t) = ∑_lam lam^t Q_lam(t)` is an exponential polynomial in `t` (the
`lam` being the finitely many values `∏_i y_i^{m_i}` over the monomials `m` of `f`, all non-zero
since `y_i ≠ 0`, and `Q_lam(t) = ∑_{∏ y^{m_i} = lam} f_m a₀^{m_0} t^{m_0}`); it vanishes on all of
`ℕ`, so every `Q_lam` is zero.  Evaluating `∑_lam mu_lam Q_lam(c)` at `c = 0`, `mu_lam = lam`
gives `f(0, y) = 0`, and at `c = b/a₀`, `mu_lam = 1` gives `f(b, 1, …, 1) = 0`. -/
lemma jordan_aux {N : ℕ} (f : MvPolynomial (Fin (N + 1)) ℂ) (y : Fin N → ℂ)
    (hy : ∀ i : Fin N, y i ≠ 0) (a0 : ℂ)
    (hvan : ∀ t : ℕ, MvPolynomial.eval (Fin.cons ((t : ℂ) * a0) (fun i : Fin N => y i ^ t)) f
      = 0) :
    MvPolynomial.eval (Fin.cons (0 : ℂ) y) f = 0 ∧
      (a0 ≠ 0 → ∀ b : ℂ, MvPolynomial.eval (Fin.cons b (fun _ : Fin N => (1 : ℂ))) f = 0) := by
  classical
  set z : (Fin (N + 1) →₀ ℕ) → ℂ := fun m => ∏ i : Fin N, y i ^ (m i.succ) with hz
  set Q : (Fin (N + 1) →₀ ℕ) → Polynomial ℂ :=
    fun m => Polynomial.monomial (m 0) (f.coeff m * a0 ^ (m 0)) with hQ
  set QA : ℂ → Polynomial ℂ :=
    fun lam => ∑ m ∈ f.support.filter (fun m => z m = lam), Q m with hQA
  -- the characters `z m` are non-zero
  have hz0 : ∀ m ∈ f.support, z m ≠ 0 := by
    intro m _
    rw [hz]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  -- the identity of exponential polynomials
  have h1 : ∀ t : ℕ, ∑ m ∈ f.support, z m ^ t * (Q m).eval (t : ℂ) = 0 := by
    intro t
    have h := hvan t
    rw [eval_gpow_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hz, hQ, Polynomial.eval_monomial]
  -- fibre regrouping
  have hconv : ∀ (t : ℕ) (x : ℂ),
      ∑ lam ∈ f.support.image z, lam ^ t * (QA lam).eval x
        = ∑ m ∈ f.support, z m ^ t * (Q m).eval x := by
    intro t x
    rw [hQA]
    exact fiber_eval_pow f.support z Q t x
  -- independence kills each fibre sum
  have h2 : ∀ lam ∈ f.support.image z, QA lam = 0 := by
    have hsum : ∀ t : ℕ, ∑ lam ∈ f.support.image z, lam ^ t * (QA lam).eval (t : ℂ) = 0 := by
      intro t
      rw [← h1 t, hconv t (t : ℂ)]
    exact expPoly_indep (f.support.image z) (fun lam : ℂ => lam) QA
      (fun lam hlam => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hlam
        exact hz0 m hm)
      (fun _ _ _ _ heq => heq)
      hsum
  constructor
  · -- the torus part: evaluate `∑_lam lam * (QA lam).eval 0`
    have hsum0 : ∑ lam ∈ f.support.image z, lam * (QA lam).eval (0 : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      rw [h2 lam hlam]
      simp
    have hL : MvPolynomial.eval (Fin.cons (0 : ℂ) y) f
        = ∑ m ∈ f.support, f.coeff m * (0 : ℂ) ^ (m 0) * ∏ i : Fin N, y i ^ (m i.succ) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hchain : ∑ lam ∈ f.support.image z, lam * (QA lam).eval (0 : ℂ)
        = ∑ m ∈ f.support, f.coeff m * (0 : ℂ) ^ (m 0) * ∏ i : Fin N, y i ^ (m i.succ) := by
      rw [show ∑ lam ∈ f.support.image z, lam * (QA lam).eval (0 : ℂ)
            = ∑ m ∈ f.support, z m * (Q m).eval (0 : ℂ) from by simpa using hconv 1 0]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hz, hQ, Polynomial.eval_monomial]
      have h00 : a0 ^ (m 0) * (0 : ℂ) ^ (m 0) = (0 : ℂ) ^ (m 0) := by
        rw [← mul_pow, mul_zero]
      calc (∏ i : Fin N, y i ^ (m i.succ)) * ((f.coeff m * a0 ^ (m 0)) * (0 : ℂ) ^ (m 0))
          = (∏ i : Fin N, y i ^ (m i.succ)) *
              (f.coeff m * (a0 ^ (m 0) * (0 : ℂ) ^ (m 0))) := by ring
        _ = (∏ i : Fin N, y i ^ (m i.succ)) * (f.coeff m * (0 : ℂ) ^ (m 0)) := by rw [h00]
        _ = f.coeff m * (0 : ℂ) ^ (m 0) * ∏ i : Fin N, y i ^ (m i.succ) := by ring
    rw [hL, ← hchain]
    exact hsum0
  · -- the `G_a`-line: evaluate `∑_lam (QA lam).eval (b/a₀)`
    intro ha0 b
    have hsum2 : ∑ lam ∈ f.support.image z, (QA lam).eval (b / a0) = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      rw [h2 lam hlam]
      simp
    have hL2 : MvPolynomial.eval (Fin.cons b (fun _ : Fin N => (1 : ℂ))) f
        = ∑ m ∈ f.support, f.coeff m * b ^ (m 0) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_pow]
      simp
    have hchain2 : ∑ lam ∈ f.support.image z, (QA lam).eval (b / a0)
        = ∑ m ∈ f.support, f.coeff m * b ^ (m 0) := by
      rw [show ∑ lam ∈ f.support.image z, (QA lam).eval (b / a0)
            = ∑ m ∈ f.support, (Q m).eval (b / a0) from by simpa using hconv 0 (b / a0)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hQ, Polynomial.eval_monomial]
      have hdiv : a0 ^ (m 0) * (b / a0) ^ (m 0) = b ^ (m 0) := by
        rw [← mul_pow, mul_div_cancel₀ b ha0]
      calc (f.coeff m * a0 ^ (m 0)) * (b / a0) ^ (m 0)
          = f.coeff m * (a0 ^ (m 0) * (b / a0) ^ (m 0)) := by ring
        _ = f.coeff m * b ^ (m 0) := by rw [hdiv]
    rw [hL2, ← hchain2]
    exact hsum2

/-! ### B2a -/

/-- B2a (Jordan splitting for `G_a × G_m^N`). A Zariski-closed subgroup `H` contains the torus
part `(0, y)` of each of its elements `(a, y)`, and contains `G_a × 1` as soon as some element has
`a ≠ 0`. Proof: for `f` vanishing on `H`, `n ↦ f((a,y)^n)` is an exponential polynomial
`∑_λ λⁿ Q_λ(n)`; independence of `n^k λⁿ` (cf. `expPoly_zeros`) kills each `Q_λ`, then evaluate
`∑_λ μ_λ Q_λ(c)` at `c = b/a, μ = 1` and at `c = 0, μ_λ = λ`. Size 1.5–2.5k. -/
theorem closedSub_jordan {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) (hH : IsClosedSubG H)
    (a : Fin (N + 1) → ℂ) (ha : a ∈ H) :
    (Fin.cons (0 : ℂ) (fun i : Fin N => a i.succ) : Fin (N + 1) → ℂ) ∈ H ∧
      (a 0 ≠ 0 → ∀ b : ℂ, (Fin.cons b (fun _ : Fin N => (1 : ℂ)) : Fin (N + 1) → ℂ) ∈ H) := by
  classical
  obtain ⟨hInG, hgone, hmul, hinv, S, hS⟩ := hH
  have hy : ∀ i : Fin N, a i.succ ≠ 0 := hInG a ha
  -- the powers `(a, y)^t` all lie in `H`
  have hpow : ∀ t : ℕ, gpow a t ∈ H := by
    intro t
    induction t with
    | zero => rw [gpow_zero]; exact hgone
    | succ t ih => rw [gpow_succ]; exact hmul a ha (gpow a t) ih
  -- hence every defining polynomial of `H` vanishes at all the powers
  have key : ∀ f ∈ S, MvPolynomial.eval (Fin.cons (0 : ℂ) (fun i : Fin N => a i.succ)) f = 0 ∧
      (a 0 ≠ 0 → ∀ b : ℂ,
        MvPolynomial.eval (Fin.cons b (fun _ : Fin N => (1 : ℂ))) f = 0) := by
    intro f hf
    refine jordan_aux f (fun i : Fin N => a i.succ) hy (a 0) ?_
    intro t
    have hmem := hpow t
    rw [hS] at hmem
    simpa only [gpow] using hmem.2 f hf
  constructor
  · rw [hS]
    refine ⟨?_, fun f hf => (key f hf).1⟩
    intro i
    simpa using hy i
  · intro ha0 b
    rw [hS]
    refine ⟨?_, fun f hf => (key f hf).2 ha0 b⟩
    intro i
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.closedSub_structure -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# B2c: the structure of closed subgroups of `G = G_a × G_m^N`

`closedSub_structure` produces, for a Zariski-closed subgroup `H ≤ G`, a connected subgroup
`G' = G_a^ε × ker 𝒵` (with `𝒵 ⊆ ℤ^N` a *saturated* lattice, presented by its basis rows `M`) that
is contained in `H` with finite index: `H` is a finite union of `G'`-cosets.

Ingredients (each in its own module):
* `Work.BW.closedSub_jordan` (B2a): `H = G_a^ε × H_T`;
* `Work.BW.torus_closed_subgroup` (B2b), built on the character-independence lemma
  `Work.BW.char_sum_at_of_vanishing`: a closed subgroup of `0 × G_m^N` is the kernel of its
  character lattice;
* `Work.BW.torus_basis_satLat`: a basis `M` of the saturation of a character lattice;
* `Work.BW.torus_coset_cover`: the torus subgroup is covered by finitely many cosets of
  `ker (span M)`, with representatives inside the subgroup.
-/


namespace Work.BW

open MvPolynomial

/-! ## The torus part of a closed subgroup -/

/-- The torus part `H ∩ {y₀ = 0}` of `H`, read in the `N` torus coordinates. -/
private def bwLocal729_torPart {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) : Set (Fin N → ℂ) :=
  {t | Fin.cons (0 : ℂ) t ∈ H}

private theorem bwLocal729_torPart_sub_Tor {N : ℕ} {H : Set (Fin (N + 1) → ℂ)} (hH : IsClosedSubG H) :
    bwLocal729_torPart H ⊆ Tor N := by
  intro t ht i
  have h := (hH.1 (Fin.cons (0 : ℂ) t) ht) i
  simpa [bwLocal729_torPart] using h

/-- `H ∩ {y₀ = 0}` is again a Zariski-closed subgroup. -/
private theorem bwLocal729_inter_zero_isClosedSubG {N : ℕ} {H : Set (Fin (N + 1) → ℂ)}
    (hH : IsClosedSubG H) : IsClosedSubG {y : Fin (N + 1) → ℂ | y ∈ H ∧ y 0 = 0} := by
  obtain ⟨hInG, hgone, hmul, hinv, S, hS⟩ := hH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact hInG y hy.1
  · exact ⟨hgone, by simp [gone]⟩
  · intro a ha b hb
    refine ⟨hmul a ha.1 b hb.1, ?_⟩
    simp [gmul, ha.2, hb.2]
  · intro a ha
    refine ⟨hinv a ha.1, ?_⟩
    simp [ginv, ha.2]
  · refine ⟨insert (MvPolynomial.X (0 : Fin (N + 1))) S, ?_⟩
    rw [hS]
    ext y
    constructor
    · rintro ⟨⟨hinG, hvan⟩, hy0⟩
      refine ⟨hinG, ?_⟩
      intro f hf
      rcases hf with rfl | hf
      · simpa using hy0
      · exact hvan f hf
    · rintro ⟨hinG, hvan⟩
      refine ⟨⟨hinG, ?_⟩, ?_⟩
      · intro f hf; exact hvan f (Or.inr hf)
      · simpa using hvan (MvPolynomial.X (0 : Fin (N + 1))) (Or.inl rfl)

/-- B2b applied to the torus part: every torus point killed by the saturated character lattice of
`H ∩ {y₀ = 0}` lies in `H`. -/
private theorem bwLocal729_mem_H_of_kerLat {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) (hH : IsClosedSubG H)
    {k : Fin N → ℂ} (hk : k ∈ kerLat (satLat (charLat (bwLocal729_torPart H)))) :
    Fin.cons (0 : ℂ) k ∈ H := by
  set H0 : Set (Fin (N + 1) → ℂ) := {y | y ∈ H ∧ y 0 = 0} with hH0def
  have hH0 : IsClosedSubG H0 := bwLocal729_inter_zero_isClosedSubG hH
  have hH0z : ∀ y ∈ H0, y 0 = 0 := fun y hy => hy.2
  have hmain := torus_closed_subgroup H0 hH0 hH0z (Fin.cons (0 : ℂ) k)
    ((inG_cons_iff).mpr hk.1) (by simp) ?_
  · exact hmain.1
  · intro m hm
    have hmK : m ∈ charLat (bwLocal729_torPart H) := by
      rw [mem_charLat_iff]
      intro y hy hym
      have hyH0 : Fin.cons (0 : ℂ) y ∈ H0 := ⟨hy, by simp⟩
      have h1 := hm (Fin.cons (0 : ℂ) y) hyH0
      simpa [torChar] using h1
    have hmSat : m ∈ satLat (charLat (bwLocal729_torPart H)) := charLat_le_satLat _ hmK
    have h2 := hk.2 m hmSat
    simpa [torChar] using h2

/-- The character of a finite `ℤ`-linear combination. -/
private theorem bwLocal729_torChar_sum {N : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (z : ι → Fin N → ℤ) {y : Fin N → ℂ} (hy : ∀ i, y i ≠ 0) :
    torChar (∑ j ∈ s, c j • z j) y = ∏ j ∈ s, (torChar (z j) y) ^ (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torChar_zero]
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, torChar_add _ _ hy, ih,
        torChar_smul _ _ hy]

/-- B2c. Every closed subgroup `H` of `G` contains a connected `G' = G_a^ε × ker 𝒵` (`𝒵` saturated,
basis rows `M`) with finite index. Proof: B2a gives `H = G_a^ε × H_T`; B2b gives `H_T = ker 𝒵_H`
with `𝒵_H` the characters trivial on `H`; take `𝒵` the saturation (basis via
`Submodule.basisOfPid`), and `ker 𝒵_H / ker 𝒵 ↪ μ_e^ρ` (`e` the exponent of `𝒵/𝒵_H`) is finite.
Size 1.5–2.5k. -/
theorem closedSub_structure {N : ℕ} (H : Set (Fin (N + 1) → ℂ)) (hH : IsClosedSubG H) :
    ∃ (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ), ρ ≤ N ∧ PrimSys M ∧ subSet N ρ ε M ⊆ H ∧
      ∃ F : Finset (Fin (N + 1) → ℂ), (↑F : Set (Fin (N + 1) → ℂ)) ⊆ H ∧
        H ⊆ ⋃ f ∈ F, gmul f '' subSet N ρ ε M := by
  classical
  obtain ⟨hInG, hgone, hmul, hinv, S, hS⟩ := hH
  have hHc : IsClosedSubG H := ⟨hInG, hgone, hmul, hinv, S, hS⟩
  -- the torus part of `H` is a torus subgroup
  have hKTor : bwLocal729_torPart H ⊆ Tor N := bwLocal729_torPart_sub_Tor hHc
  -- basis of the saturated character lattice
  obtain ⟨ρ, M, hρ, hPrim, hspan⟩ := torus_basis_satLat (bwLocal729_torPart H)
  have hM_sat : ∀ j, M j ∈ satLat (charLat (bwLocal729_torPart H)) := by
    intro j
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  -- `ε = true` exactly when some element of `H` has nonzero `G_a` coordinate
  set ε : Bool := (if (∃ a ∈ H, a 0 ≠ 0) then true else false) with hεdef
  have hε_true : ε = true → ∃ a ∈ H, a 0 ≠ 0 := by
    intro h
    by_contra hc
    have h2 : ε = false := by rw [hεdef, if_neg hc]
    rw [h2] at h
    exact Bool.noConfusion h
  have hε_false : ε = false → ∀ a ∈ H, a 0 = 0 := by
    intro h a ha
    by_contra hc
    have hex : ∃ a ∈ H, a 0 ≠ 0 := ⟨a, ha, hc⟩
    have h2 : ε = true := by rw [hεdef, if_pos hex]
    rw [h2] at h
    exact Bool.noConfusion h
  have hker_sub : ∀ k ∈ kerLat (satLat (charLat (bwLocal729_torPart H))), Fin.cons (0 : ℂ) k ∈ H :=
    fun k hk => bwLocal729_mem_H_of_kerLat H hHc hk
  -- `subSet ⊆ H`
  have hsub : subSet N ρ ε M ⊆ H := by
    intro y hy
    obtain ⟨hyε, hyne, hyM⟩ := hy
    have hker : (fun i : Fin N => y i.succ) ∈ kerLat (satLat (charLat (bwLocal729_torPart H))) := by
      refine ⟨fun i => hyne i, ?_⟩
      intro z hz
      rw [← hspan] at hz
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
      rw [← hc, bwLocal729_torChar_sum Finset.univ c M (fun i => hyne i)]
      refine Finset.prod_eq_one (fun j _ => ?_)
      have hMj : torChar (M j) (fun i : Fin N => y i.succ) = 1 := by
        simpa [torChar] using hyM j
      rw [hMj, one_zpow]
    have hkH : Fin.cons (0 : ℂ) (fun i : Fin N => y i.succ) ∈ H := hker_sub _ hker
    rcases Bool.eq_false_or_eq_true ε with hε | hε
    · obtain ⟨a, ha, ha0⟩ := hε_true hε
      have hga := (closedSub_jordan H hHc a ha).2 ha0 (y 0)
      have hprod := hmul _ hga _ hkH
      have he : gmul (Fin.cons (y 0) (fun _ : Fin N => (1 : ℂ)))
          (Fin.cons (0 : ℂ) (fun i : Fin N => y i.succ)) = y := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [gmul]
        · intro j; simp [gmul]
      rwa [he] at hprod
    · have hy0 : y 0 = 0 := hyε hε
      have he : y = Fin.cons (0 : ℂ) (fun i : Fin N => y i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simpa using hy0
        · intro j; simp
      rw [he]; exact hkH
  -- the finite coset cover
  obtain ⟨F0, hF0K, hF0⟩ := torus_coset_cover (bwLocal729_torPart H) hKTor ρ M hM_sat
  refine ⟨ε, ρ, M, hρ, hPrim, hsub, F0.image (fun t => Fin.cons (0 : ℂ) t), ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact hF0K ht
  · intro y hy
    have hyk : (fun i : Fin N => y i.succ) ∈ bwLocal729_torPart H := (closedSub_jordan H hHc y hy).1
    have hykne : ∀ i : Fin N, y i.succ ≠ 0 := hKTor hyk
    obtain ⟨f, hfF, hfker⟩ := hF0 (fun i : Fin N => y i.succ) hyk
    set z : Fin (N + 1) → ℂ :=
      Fin.cons (y 0) (tmul (tInv f) (fun i : Fin N => y i.succ)) with hzdef
    refine Set.mem_iUnion₂.mpr ⟨Fin.cons (0 : ℂ) f, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨f, hfF, rfl⟩
    · rw [Set.mem_image]
      refine ⟨z, ?_, ?_⟩
      · -- `z ∈ subSet`
        refine ⟨?_, ?_, ?_⟩
        · intro hε
          rw [hzdef]; simp only [Fin.cons_zero]
          exact hε_false hε y hy
        · intro i
          rw [hzdef]; simp only [Fin.cons_succ, tmul, tInv]
          exact mul_ne_zero (inv_ne_zero (hKTor (hF0K hfF) i)) (hykne i)
        · intro j
          rw [hzdef]; simp only [Fin.cons_succ]
          have h1 : torChar (M j) (tmul (tInv f) (fun i : Fin N => y i.succ)) = 1 :=
            hfker.2 (M j) (Submodule.subset_span ⟨j, rfl⟩)
          simpa only [torChar] using h1
      · -- `gmul (cons 0 f) z = y`
        rw [hzdef]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [gmul]
        · intro j
          simp only [gmul, Fin.cons_zero, Fin.cons_succ, tmul, tInv]
          exact mul_inv_cancel_left₀ (hKTor (hF0K hfF) j) (y j.succ)

end Work.BW

end

/- SOURCE: Submission.Work.BW.subIdealDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Auxiliary definitions for `Work.BW.subIdeal_isPrime`

The multihomogeneous ideal `subIdeal N ρ ε M` is the ideal of the closure of
`G' = G_a^ε × ker 𝒵 ⊂ (P¹)^{N+1}`, where `𝒵 = span_ℤ (range M)` is a saturated rank-`ρ`
sublattice of `ℤ^N`.  A primitive system `M` gives an isomorphism of tori
`ker 𝒵 ≅ (ℂ^×)^{N-ρ}` (see `Work.BW.kerZ_param`); writing `y_i = ∏_j t_j^{c_{ij}}` for the
corresponding exponents `c`, restrictions of multihomogeneous polynomials to `G'` become Laurent
polynomials in `t` (and polynomials in the `G_a` coordinate `u`).

The two rings and the substitution used below:
* `Laur m = ℂ[ℤ^m]` is the Laurent polynomial ring in `m` variables;
* `RingA m = (Laur m)[u]` adjoins the `G_a` coordinate;
* `psiMap ε c : MR N →ₐ[ℂ] RingA m` is the induced pull-back
  `X_{i,0} ↦ 1`, `X_{i,1} ↦ t^{(c_{ij})_j}` (`i ≥ 1`), `X_{0,1} ↦ u` if `ε`, else `0`;
* `charEval` and `EV` evaluate at a torus point and at `u = a`;
* `gammaPt` is the corresponding point of `G'`.
-/

namespace Work.BW

open MvPolynomial

noncomputable section

/-- Laurent polynomial ring in `m` variables: the group algebra of `ℤ^m`. -/
abbrev Laur (m : ℕ) : Type := AddMonoidAlgebra ℂ (Fin m → ℤ)

/-- `RingA m = (Laur m)[u]`: Laurent in the torus variables, polynomial in the `G_a` coordinate. -/
abbrev RingA (m : ℕ) : Type := Polynomial (Laur m)

/-- Evaluation of a Laurent monomial at a torus point `x`: `δ_w ↦ ∏_j x_j^{w_j}`. -/
noncomputable def charEval {m : ℕ} (x : Fin m → ℂˣ) : Laur m →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin m → ℤ)
    ((Units.coeHom ℂ).comp
      { toFun := fun w => ∏ j, x j ^ (Multiplicative.toAdd w j)
        map_one' := by simp
        map_mul' := by
          intro w w'
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [show Multiplicative.toAdd (w * w') j
                = Multiplicative.toAdd w j + Multiplicative.toAdd w' j from rfl, zpow_add] })

/-- Evaluation of `RingA m` at `u = a` and the torus point `x`. -/
noncomputable def EV {m : ℕ} (a : ℂ) (x : Fin m → ℂˣ) : RingA m →+* ℂ :=
  ((charEval x : Laur m →+* ℂ)).comp (Polynomial.evalRingHom (algebraMap ℂ (Laur m) a))

/-- The substitution `X_{i,0} ↦ 1`, `X_{i,1} ↦ t^{(c_{ij})_j}` (`i ≥ 1`), `X_{0,1} ↦ u` (if
`ε`) else `0`. -/
noncomputable def psiMap {N m : ℕ} (ε : Bool) (c : Fin N → Fin m → ℤ) :
    MR N →ₐ[ℂ] RingA m :=
  MvPolynomial.aeval (fun v : Fin (N + 1) × Fin 2 =>
    if v.2 = 0 then 1
    else if h : v.1 = 0 then (if ε then Polynomial.X else 0)
    else Polynomial.C (AddMonoidAlgebra.single (fun j : Fin m => c (Fin.pred v.1 h) j) 1))

/-- The point of `G` (affine coordinates) attached to the parameters `(a, x)`: `y₀ = a` if `ε`
(else `y₀ = 0`) and `y_i = ∏_j x_j^{c_{ij}}` for `i ≥ 1`. -/
noncomputable def gammaPt {N m : ℕ} (ε : Bool) (c : Fin N → Fin m → ℤ) (a : ℂ)
    (x : Fin m → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cons (if ε then a else 0) (fun i : Fin N => ∏ j : Fin m, x j ^ (c i j))

end

end Work.BW

namespace Work.BW

open MvPolynomial

noncomputable section

/-- The multidegree weight, packaged in `Lex` so that the grading index carries a linear order
(Mathlib's graded-ideal API needs `[LinearOrder ι] [IsOrderedCancelAddMonoid ι]`). -/
noncomputable abbrev mdegLex (N : ℕ) : Fin (N + 1) × Fin 2 → Lex (Fin (N + 1) →₀ ℕ) :=
  fun v => toLex (mdeg N v)

/-- The multigrading of `MR N` by `Lex`-ordered multidegrees; `multigrade N (toLex d)` is
definitionally `homPiece N d`. -/
noncomputable abbrev multigrade (N : ℕ) : Lex (Fin (N + 1) →₀ ℕ) → Submodule ℂ (MR N) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (mdegLex N)

/-- `multigrade N` is a ring grading, so Mathlib's graded-ideal API applies to it. -/
noncomputable instance (N : ℕ) : GradedRing (multigrade N) := by
  letI := MvPolynomial.weightedGradedAlgebra ℂ (mdegLex N)
  infer_instance

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.EV_psiMap -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

noncomputable section

/-- The `psiMap`-substitution is compatible with the constant subring: evaluating it at `(a, x)`
returns the constant back. -/
private lemma bwLocal731_EV_psiMap_C {N m : ℕ} (ε : Bool) (c : Fin N → Fin m → ℤ) (a : ℂ)
    (x : Fin m → ℂˣ) (r : ℂ) :
    EV a x (psiMap ε c (MvPolynomial.C r)) = r := by
  simp [psiMap, EV, charEval, AddMonoidAlgebra.lift_single]

/-- The `psiMap`-substitution is compatible with the point `conePt (gammaPt ε c a x)`: evaluating
the substituted variable `X v` at `(a, x)` gives the `v`-th coordinate of the cone point. -/
private lemma bwLocal731_EV_psiMap_X {N m : ℕ} (ε : Bool) (c : Fin N → Fin m → ℤ) (a : ℂ)
    (x : Fin m → ℂˣ) (v : Fin (N + 1) × Fin 2) :
    EV a x (psiMap ε c (MvPolynomial.X v)) =
      conePt N (gammaPt ε c a (fun j => (x j : ℂ))) v := by
  obtain ⟨i, b⟩ := v
  fin_cases b
  · simp [psiMap, MvPolynomial.aeval_X, conePt]
  · rw [psiMap, MvPolynomial.aeval_X]
    simp only [Fin.mk_one, conePt]
    rw [if_neg (by decide : ¬((1 : Fin 2) = 0))]
    by_cases hi : i = 0
    · subst hi
      rw [dif_pos rfl, gammaPt, Fin.cons_zero]
      cases ε <;> simp [EV, charEval]
    · rw [dif_neg hi, gammaPt]
      conv_rhs => rw [← Fin.succ_pred i hi, Fin.cons_succ]
      simp [EV, charEval, AddMonoidAlgebra.lift_single, Units.coeHom]

/-- Evaluating the pull-back `psiMap ε c f` at the point `(a, x)` (the `G_a`-coordinate `u = a` and
the torus point `x`) coincides with evaluating `f` at the cone point over
`gammaPt ε c a x`. -/
lemma EV_psiMap {N m : ℕ} (ε : Bool) (c : Fin N → Fin m → ℤ) (a : ℂ) (x : Fin m → ℂˣ)
    (f : MR N) :
    EV a x (psiMap ε c f) =
      MvPolynomial.eval (conePt N (gammaPt ε c a (fun j => (x j : ℂ)))) f := by
  suffices h : (EV a x).comp (psiMap ε c : MR N →+* RingA m) =
      MvPolynomial.eval (conePt N (gammaPt ε c a (fun j => (x j : ℂ)))) by
    exact RingHom.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, MvPolynomial.eval_C]
    exact bwLocal731_EV_psiMap_C ε c a x r
  · intro v
    rw [RingHom.comp_apply, MvPolynomial.eval_X]
    exact bwLocal731_EV_psiMap_X ε c a x v

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.rowLat_split -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Module

section Purity

variable {ι : Type*} [Fintype ι] {n : ℕ} {K : Submodule ℤ (ι → ℤ)}

omit [Fintype ι] in
/-- **Saturation gives the SNF basis vectors.** If `K ≤ ℤ^ι` is saturated (pure), then for a
Smith-normal-form pair of bases `bM` of `ℤ^ι` and `bN` of `K` with `bN i = a i • bM (f i)`, the
vectors `bM (f i)` themselves already lie in `K`. -/
private lemma bwLocal732_snf_bM_mem (snf : Module.Basis.SmithNormalForm K ι n)
    (hpure : ∀ (x : ι → ℤ) (m : ℤ), m ≠ 0 → m • x ∈ K → x ∈ K) (i : Fin n) :
    snf.bM (snf.f i) ∈ K := by
  have hne : snf.bN i ≠ 0 := Module.Basis.ne_zero snf.bN i
  have ha : snf.a i ≠ 0 := by
    intro hai
    apply hne
    apply Subtype.ext
    show (snf.bN i : ι → ℤ) = 0
    rw [snf.snf i, hai, zero_smul]
  have hmem : snf.a i • snf.bM (snf.f i) ∈ K := by
    rw [← snf.snf i]
    exact (snf.bN i).2
  exact hpure _ _ ha hmem

/-- Every element of `K` is the corresponding combination of the `bM (f i)`: its `bM`-coordinates
vanish outside `Set.range snf.f`. -/
private lemma bwLocal732_snf_expansion (snf : Module.Basis.SmithNormalForm K ι n) (y : K) :
    (y : ι → ℤ) = ∑ i : Fin n, (snf.bM.repr (y : ι → ℤ) (snf.f i)) • snf.bM (snf.f i) := by
  classical
  let g : ι → ι → ℤ := fun j => (snf.bM.repr (y : ι → ℤ) j) • snf.bM j
  have hrepr : ∑ j : ι, g j = (y : ι → ℤ) := snf.bM.sum_repr (y : ι → ℤ)
  have h1 : ∑ j ∈ (Finset.univ.image snf.f : Finset ι), g j = ∑ j : ι, g j := by
    rw [Finset.sum_subset (Finset.subset_univ _)]
    intro j _ hj
    have hj' : j ∉ Set.range snf.f := by simpa [Finset.mem_image, Set.mem_range] using hj
    simp [g, snf.repr_eq_zero_of_notMem_range y hj']
  have h2 : ∑ j ∈ (Finset.univ.image snf.f : Finset ι), g j
      = ∑ i : Fin n, g (snf.f i) := by
    rw [Finset.sum_image]
    exact snf.f.injective.injOn
  exact hrepr.symm.trans (h1.symm.trans h2)

end Purity

/-- The rows of a `ℚ`-linearly independent integer matrix are `ℤ`-linearly independent. -/
private lemma bwLocal732_rows_linearIndependent {N ρ : ℕ} (M : Matrix (Fin ρ) (Fin N) ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    LinearIndependent ℤ (fun j : Fin ρ => M j) := by
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg j
  have hg' : (∑ j, (g j : ℚ) • (fun i => (M j i : ℚ))) = 0 := by
    funext i
    have h := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at h2
    simpa using h2
  have h0 := hM (fun j => (g j : ℚ)) hg' j
  exact_mod_cast h0

/-- **Splitting of a primitive system of integer linear forms.** If the rows of `M` are
`ℚ`-linearly independent and their `ℤ`-span is saturated in `ℤ^N` (equivalently: the maximal
minors of `M` are coprime), then `M` admits an integral right inverse `S`: `M * S = 1`.

The proof uses the Smith normal form of the row lattice `𝒵 = span ℤ (range M)`: saturation
forces `𝒵` to be spanned by basis vectors of `ℤ^N`, hence to be a direct summand of `ℤ^N`. The
projection onto `𝒵` composed with the inverse of the row basis of `𝒵` gives the required `S`. -/
theorem rowLat_split {N ρ : ℕ} (M : Matrix (Fin ρ) (Fin N) ℤ) (hρ : ρ ≤ N) (hM : PrimSys M) :
    ∃ S : Matrix (Fin N) (Fin ρ) ℤ, M * S = 1 := by
  classical
  -- the rows of `M`, as a family of integer vectors
  let rM : Fin ρ → Fin N → ℤ := M
  have hli : LinearIndependent ℤ (fun j : Fin ρ => rM j) := bwLocal732_rows_linearIndependent M hM.1
  set K : Submodule ℤ (Fin N → ℤ) := Submodule.span ℤ (Set.range rM) with hK
  have hpure : ∀ (x : Fin N → ℤ) (m : ℤ), m ≠ 0 → m • x ∈ K → x ∈ K := by
    intro x m hm hx
    exact hM.2 x m hm hx
  obtain ⟨n, snf⟩ := K.smithNormalForm (Pi.basisFun ℤ (Fin N))
  have hmem : ∀ i : Fin n, snf.bM (snf.f i) ∈ K := fun i => bwLocal732_snf_bM_mem snf hpure i
  -- the Smith-normal-form projection of `ℤ^N` onto `K`
  let proj : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) :=
    snf.bM.constr ℤ (fun t : Fin N => if ht : t ∈ Set.range snf.f then snf.bM t else 0)
  have hproj_basis : ∀ t : Fin N, proj (snf.bM t)
      = (if ht : t ∈ Set.range snf.f then snf.bM t else 0) := by
    intro t
    simp only [proj, Module.Basis.constr_basis]
  have hproj : ∀ x : Fin N → ℤ, proj x ∈ K := by
    intro x
    have h1 : proj x = ∑ t : Fin N, (snf.bM.repr x t) • proj (snf.bM t) := by
      conv_lhs => rw [← snf.bM.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun t _ => by rw [map_smul])
    rw [h1]
    refine Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ ?_)
    rw [hproj_basis t]
    by_cases ht : t ∈ Set.range snf.f
    · rw [dif_pos ht]
      obtain ⟨i, hi⟩ := ht
      rw [← hi]
      exact hmem i
    · rw [dif_neg ht]
      exact K.zero_mem
  let π : (Fin N → ℤ) →ₗ[ℤ] K := proj.codRestrict K hproj
  have hretract : ∀ y : K, π (y : Fin N → ℤ) = y := by
    intro y
    apply Subtype.ext
    show proj (y : Fin N → ℤ) = (y : Fin N → ℤ)
    rw [bwLocal732_snf_expansion snf y]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hproj_basis (snf.f i), dif_pos ⟨i, rfl⟩]
  -- the basis of `K` given by the rows of `M`
  have hsp : ⊤ ≤ Submodule.span ℤ
      (Set.range (fun j : Fin ρ => (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K))) := by
    rintro x -
    rw [Submodule.mem_span_range_iff_exists_fun ℤ]
    have hx : (x : Fin N → ℤ) ∈ Submodule.span ℤ (Set.range rM) := x.2
    rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    apply Subtype.ext
    have hcoe : (K.subtype : K →ₗ[ℤ] (Fin N → ℤ))
        (∑ i : Fin ρ, c i • (⟨rM i, Submodule.subset_span (Set.mem_range_self i)⟩ : K))
        = ∑ i : Fin ρ, c i • rM i := by
      rw [map_sum]
      simp only [map_smul, Submodule.subtype_apply]
    exact hcoe.trans hc
  have hliK : LinearIndependent ℤ (fun j : Fin ρ =>
      (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K)) :=
    linearIndependent_span hli
  let bK : Basis (Fin ρ) ℤ K :=
    Basis.mk (v := fun j : Fin ρ =>
      (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K)) hliK hsp
  let ψ : K →ₗ[ℤ] (Fin ρ → ℤ) := bK.constr ℤ (fun j => Pi.single j 1)
  have hψ : ∀ j : Fin ρ, ψ (bK j) = Pi.single j 1 := by
    intro j
    simp only [ψ, Module.Basis.constr_basis]
  have hψv : ∀ j : Fin ρ,
      ψ (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K) = Pi.single j 1 := by
    intro j
    have h1 : (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K) = bK j := by
      rw [show bK j = (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K) from
        Basis.mk_apply hliK hsp j]
    rw [h1]
    exact hψ j
  let T : (Fin N → ℤ) →ₗ[ℤ] (Fin ρ → ℤ) := ψ.comp π
  have hrow : ∀ j : Fin ρ, T (rM j) = Pi.single j 1 := by
    intro j
    have h1 : π (rM j) = (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K) :=
      hretract ⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩
    calc T (rM j) = ψ (π (rM j)) := rfl
      _ = ψ (⟨rM j, Submodule.subset_span (Set.mem_range_self j)⟩ : K) := by rw [h1]
      _ = Pi.single j 1 := hψv j
  refine ⟨(fun i k => T (Pi.single i 1) k : Matrix (Fin N) (Fin ρ) ℤ), ?_⟩
  ext j k
  have key : (∑ i : Fin N, rM j i * T (Pi.single i 1) k) = (if j = k then 1 else 0) := by
    have hsum : (∑ i : Fin N, rM j i • (Pi.single i (1 : ℤ) : Fin N → ℤ)) = rM j := by
      simpa using (Pi.basisFun ℤ (Fin N)).sum_repr (rM j)
    calc (∑ i : Fin N, rM j i * T (Pi.single i 1) k)
        = (∑ i : Fin N, rM j i • T (Pi.single i 1)) k := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = (T (∑ i : Fin N, rM j i • (Pi.single i (1 : ℤ) : Fin N → ℤ))) k := by
          rw [map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = (T (rM j)) k := by rw [hsum]
      _ = (Pi.single j (1 : ℤ) : Fin ρ → ℤ) k := by rw [hrow j]
      _ = (if j = k then 1 else 0) := by
          rw [Pi.single_apply]
          by_cases h : j = k
          · simp [h]
          · simp [h, Ne.symm h]
  exact key

end Work.BW

end

/- SOURCE: Submission.Work.BW.kerZ_param -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex
open Module

/-! ## Auxiliary lemmas for `kerZ_param` -/

/-- The product `∏ i, f ^ (a i)` of integer powers of a nonzero element `f` is the power
`f ^ (∑ i, a i)`. -/
lemma prod_zpow_eq_zpow_sum {ι : Type*} [Fintype ι] {G : Type*} [CommGroupWithZero G]
    (f : G) (hf : f ≠ 0) (a : ι → ℤ) : ∏ i, f ^ (a i) = f ^ (∑ i, a i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hf]

/-- **First half of the parametrisation.**  If `M * C = 0` then every nonzero tuple `T` yields a
solution `y i = ∏ k, T k ^ (C i k)` of the system `∏ i, y i ^ (M j i) = 1`. -/
lemma prod_zpow_row_eq_one {N ρ q : ℕ} (M : Matrix (Fin ρ) (Fin N) ℤ)
    (C : Matrix (Fin N) (Fin q) ℤ) (h : M * C = 0)
    (T : Fin q → ℂ) (hT : ∀ k, T k ≠ 0) (j : Fin ρ) :
    ∏ i : Fin N, (∏ k : Fin q, T k ^ (C i k)) ^ (M j i) = 1 := by
  have hzero : ∀ k : Fin q, (∑ i : Fin N, C i k * M j i) = 0 := by
    intro k
    have h1 : (∑ i : Fin N, M j i * C i k) = 0 := by
      have h2 := congrFun (congrFun h j) k
      simpa [Matrix.mul_apply] using h2
    rw [← h1]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  calc ∏ i : Fin N, (∏ k : Fin q, T k ^ (C i k)) ^ (M j i)
      = ∏ i : Fin N, ∏ k : Fin q, (T k ^ (C i k)) ^ (M j i) :=
        Finset.prod_congr rfl (fun i _ =>
          (Finset.prod_zpow (fun k => T k ^ (C i k)) Finset.univ (M j i)).symm)
    _ = ∏ i : Fin N, ∏ k : Fin q, T k ^ (C i k * M j i) :=
        Finset.prod_congr rfl (fun i _ =>
          Finset.prod_congr rfl (fun k _ => by rw [← zpow_mul]))
    _ = ∏ k : Fin q, ∏ i : Fin N, T k ^ (C i k * M j i) := Finset.prod_comm
    _ = ∏ k : Fin q, T k ^ (∑ i : Fin N, C i k * M j i) :=
        Finset.prod_congr rfl (fun k _ =>
          prod_zpow_eq_zpow_sum (T k) (hT k) (fun i => C i k * M j i))
    _ = 1 := Finset.prod_eq_one (fun k _ => by rw [hzero k, zpow_zero])

/-- The `i i'` entry of the identity matrix over `ℂ` is the cast of the corresponding entry
of the identity matrix over `ℤ`. -/
lemma one_apply_cast {N : ℕ} (i i' : Fin N) :
    (1 : Matrix (Fin N) (Fin N) ℂ) i i' = ((1 : Matrix (Fin N) (Fin N) ℤ) i i' : ℂ) := by
  rw [Matrix.one_apply, Matrix.one_apply, Int.cast_ite]
  by_cases h : i = i' <;> simp [h]

/-- **Second half of the parametrisation.**  If `C * P + S * M = 1` then every nonzero `y` with
`∏ i, y i ^ (M j i) = 1` for all `j` is a monomial in `N - ρ` parameters. -/
lemma param_of_split {N ρ : ℕ} (M : Matrix (Fin ρ) (Fin N) ℤ)
    (C : Matrix (Fin N) (Fin (N - ρ)) ℤ) (S : Matrix (Fin N) (Fin ρ) ℤ)
    (P : Matrix (Fin (N - ρ)) (Fin N) ℤ) (hCP : C * P + S * M = 1) :
    ∀ y : Fin N → ℂ, (∀ i, y i ≠ 0) → (∀ j, ∏ i : Fin N, y i ^ (M j i) = 1) →
      ∃ T : Fin (N - ρ) → ℂ, (∀ k, T k ≠ 0) ∧
        ∀ i : Fin N, y i = ∏ k : Fin (N - ρ), T k ^ (C i k) := by
  classical
  intro y hy hy1
  -- principal logarithms
  set z : Fin N → ℂ := fun i => Complex.log (y i) with hzdef
  have hz : ∀ i, Complex.exp (z i) = y i := fun i => Complex.exp_log (hy i)
  -- integer "winding numbers" of `M z`
  have hw : ∀ j : Fin ρ, ∃ w : ℤ,
      (∑ i : Fin N, (M j i : ℂ) * z i) = (w : ℂ) * (2 * Real.pi * Complex.I) := by
    intro j
    refine Complex.exp_eq_one_iff.mp ?_
    calc Complex.exp (∑ i : Fin N, (M j i : ℂ) * z i)
        = ∏ i : Fin N, Complex.exp ((M j i : ℂ) * z i) := by
          simpa using Complex.exp_sum (Finset.univ : Finset (Fin N))
            (fun i => (M j i : ℂ) * z i)
      _ = ∏ i : Fin N, y i ^ (M j i) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [Complex.exp_int_mul, hz i]
      _ = 1 := hy1 j
  choose w hwval using hw
  -- the complexified matrices
  let Cc : Matrix (Fin N) (Fin (N - ρ)) ℂ := fun i k => (C i k : ℂ)
  let Pc : Matrix (Fin (N - ρ)) (Fin N) ℂ := fun k i => (P k i : ℂ)
  let Sc : Matrix (Fin N) (Fin ρ) ℂ := fun i j => (S i j : ℂ)
  let Mc : Matrix (Fin ρ) (Fin N) ℂ := fun j i => (M j i : ℂ)
  have hmat : Cc * Pc + Sc * Mc = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i i'
    have h1 := congrFun (congrFun hCP i) i'
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Cc, Pc, Sc, Mc]
    rw [one_apply_cast, ← h1]
    push_cast
    ring
  -- the parameters
  refine ⟨fun k => Complex.exp (∑ i : Fin N, (P k i : ℂ) * z i),
    fun k => Complex.exp_ne_zero _, ?_⟩
  intro i
  set m : ℤ := ∑ j : Fin ρ, S i j * w j with hmdef
  have hdecomp : z i = (∑ k : Fin (N - ρ), (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i'))
      + ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
    have hcomp : (Cc.mulVec (Pc.mulVec z)) i + (Sc.mulVec (Mc.mulVec z)) i = z i := by
      have h := congrFun (show (Cc * Pc + Sc * Mc).mulVec z = z from by
        rw [hmat, Matrix.one_mulVec]) i
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
      simp only [Pi.add_apply] at h
      exact h
    have hA : (Cc.mulVec (Pc.mulVec z)) i
        = ∑ k : Fin (N - ρ), (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i') := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.mulVec_apply_eq_sum]
    have hB : (Sc.mulVec (Mc.mulVec z)) i = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Matrix.mulVec_apply_eq_sum]
      have h5 : ∀ j : Fin ρ, (Mc.mulVec z) j = (w j : ℂ) * (2 * Real.pi * Complex.I) := by
        intro j
        rw [Matrix.mulVec_apply_eq_sum]
        exact hwval j
      have hsum : (∑ j : Fin ρ, Sc i j * (Mc.mulVec z) j)
          = ∑ j : Fin ρ, Sc i j * ((w j : ℂ) * (2 * Real.pi * Complex.I)) :=
        Finset.sum_congr rfl (fun j _ => by rw [h5 j])
      rw [hsum]
      have h2 : (∑ j : Fin ρ, Sc i j * ((w j : ℂ) * (2 * Real.pi * Complex.I)))
          = (∑ j : Fin ρ, (S i j : ℂ) * (w j : ℂ)) * (2 * Real.pi * Complex.I) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [Sc]
        ring
      rw [h2]
      have hcast : (∑ j : Fin ρ, (S i j : ℂ) * (w j : ℂ))
          = ((∑ j : Fin ρ, S i j * w j : ℤ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, ← hmdef]
    rw [← hcomp, hA, hB]
  -- conclusion
  calc y i = Complex.exp (z i) := (hz i).symm
    _ = Complex.exp ((∑ k : Fin (N - ρ), (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i'))
          + ((m : ℂ) * (2 * Real.pi * Complex.I))) := by rw [hdecomp]
    _ = Complex.exp (∑ k : Fin (N - ρ), (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i'))
          * Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := Complex.exp_add _ _
    _ = Complex.exp (∑ k : Fin (N - ρ), (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i')) := by
          rw [show Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 from
            Complex.exp_eq_one_iff.mpr ⟨m, by ring⟩, mul_one]
    _ = ∏ k : Fin (N - ρ), Complex.exp ((C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i')) := by
          simpa using Complex.exp_sum (Finset.univ : Finset (Fin (N - ρ)))
            (fun k => (C i k : ℂ) * (∑ i' : Fin N, (P k i' : ℂ) * z i'))
    _ = ∏ k : Fin (N - ρ), (Complex.exp (∑ i' : Fin N, (P k i' : ℂ) * z i')) ^ (C i k) := by
          refine Finset.prod_congr rfl (fun k _ => ?_)
          rw [Complex.exp_int_mul]

/-- **Splitting of the kernel lattice.** If `M * S = 1` then the kernel of `M` is a direct
summand with a `ℤ`-basis of `N - ρ` elements: there are matrices `C`, `P` with `M * C = 0` and
`C * P + S * M = 1`. -/
lemma ker_split_matrix_aux {N ρ : ℕ} (M : Matrix (Fin ρ) (Fin N) ℤ) (S : Matrix (Fin N) (Fin ρ) ℤ)
    (hρ : ρ ≤ N) (hS : M * S = 1) :
    ∃ (C : Matrix (Fin N) (Fin (N - ρ)) ℤ) (P : Matrix (Fin (N - ρ)) (Fin N) ℤ),
      M * C = 0 ∧ C * P + S * M = 1 := by
  classical
  set L : Submodule ℤ (Fin N → ℤ) := LinearMap.ker (Matrix.mulVecLin M) with hL
  have hLmem : ∀ x : Fin N → ℤ, x ∈ L ↔ M.mulVec x = 0 := by
    intro x
    rw [hL, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  let T : (Fin N → ℤ) →ₗ[ℤ] L := LinearMap.codRestrict L
    (LinearMap.id - (Matrix.mulVecLin S).comp (Matrix.mulVecLin M))
    (fun z => by
      rw [hLmem]
      show M.mulVec (z - S.mulVec (M.mulVec z)) = 0
      rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec])
  have T_coe : ∀ z : Fin N → ℤ, ((T z : L) : Fin N → ℤ) = z - S.mulVec (M.mulVec z) := by
    intro z
    simp only [T, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Matrix.mulVecLin_apply]
  have hadd : ∀ (x y : L), ((x + y : L) : Fin N → ℤ) = (x : Fin N → ℤ) + (y : Fin N → ℤ) :=
    fun x y => map_add (Submodule.subtype L) x y
  have hsmul : ∀ (c : ℤ) (x : L), ((c • x : L) : Fin N → ℤ) = c • (x : Fin N → ℤ) :=
    fun c x => map_smul (Submodule.subtype L) c x
  have hinj : Function.Injective
      (fun p : L × (Fin ρ → ℤ) => (p.1 : Fin N → ℤ) + S.mulVec p.2) := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    dsimp only at h
    have hpu : M.mulVec ((a : Fin N → ℤ) + S.mulVec u) = u := by
      rw [Matrix.mulVec_add, (hLmem a).mp a.2, zero_add, Matrix.mulVec_mulVec, hS,
        Matrix.one_mulVec]
    have hpv : M.mulVec ((b : Fin N → ℤ) + S.mulVec v) = v := by
      rw [Matrix.mulVec_add, (hLmem b).mp b.2, zero_add, Matrix.mulVec_mulVec, hS,
        Matrix.one_mulVec]
    have huv : u = v := by rw [← hpu, h, hpv]
    have hab : (a : Fin N → ℤ) = (b : Fin N → ℤ) := by
      rw [huv] at h
      exact add_right_cancel h
    exact Prod.ext (Subtype.ext hab) huv
  have hsurj : Function.Surjective
      (fun p : L × (Fin ρ → ℤ) => (p.1 : Fin N → ℤ) + S.mulVec p.2) := by
    intro z
    refine ⟨(T z, M.mulVec z), ?_⟩
    show ((T z : L) : Fin N → ℤ) + S.mulVec (M.mulVec z) = z
    rw [T_coe]
    exact sub_add_cancel _ _
  let F : (L × (Fin ρ → ℤ)) →ₗ[ℤ] (Fin N → ℤ) :=
    { toFun := fun p => (p.1 : Fin N → ℤ) + S.mulVec p.2
      map_add' := by
        rintro ⟨a, u⟩ ⟨b, v⟩
        show ((a + b : L) : Fin N → ℤ) + S.mulVec (u + v)
            = ((a : Fin N → ℤ) + S.mulVec u) + ((b : Fin N → ℤ) + S.mulVec v)
        rw [hadd, Matrix.mulVec_add]
        abel
      map_smul' := by
        rintro c ⟨a, u⟩
        show ((c • a : L) : Fin N → ℤ) + S.mulVec (c • u)
            = c • ((a : Fin N → ℤ) + S.mulVec u)
        rw [hsmul, Matrix.mulVec_smul, smul_add] }
  let E : (L × (Fin ρ → ℤ)) ≃ₗ[ℤ] (Fin N → ℤ) := LinearEquiv.ofBijective F ⟨hinj, hsurj⟩
  obtain ⟨n, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) L
  have hcard : n + ρ = N := by
    have bmap : Basis (Fin n ⊕ Fin ρ) ℤ (Fin N → ℤ) :=
      (bL.prod (Pi.basisFun ℤ (Fin ρ))).map E
    have h1 := Module.finrank_eq_card_basis bmap
    have h2 : Module.finrank ℤ (Fin N → ℤ) = N := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [h2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1.symm
  have hn : n = N - ρ := by omega
  let e' : Fin n ≃ Fin (N - ρ) := Fintype.equivOfCardEq (by simp [hn])
  let bL' : Basis (Fin (N - ρ)) ℤ L := bL.reindex e'
  let C : Matrix (Fin N) (Fin (N - ρ)) ℤ := fun i k => ((bL' k : L) : Fin N → ℤ) i
  let Pm : Matrix (Fin (N - ρ)) (Fin N) ℤ := fun k i => (bL'.repr (T (Pi.single i 1))) k
  refine ⟨C, Pm, ?_, ?_⟩
  · ext j k
    have h0 : M.mulVec ((bL' k : L) : Fin N → ℤ) = 0 := (hLmem _).mp (bL' k).2
    have h1 := congrFun h0 j
    rw [Matrix.mulVec_apply_eq_sum] at h1
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact h1
  · refine Matrix.ext_of_mulVec_single (fun j => ?_)
    rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    have hSM' : S.mulVec (M.mulVec (Pi.single j 1)) = (S * M).col j := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    have hCP : (C * Pm).col j = ((T (Pi.single j 1) : L) : Fin N → ℤ) := by
      funext i
      have hsr := Basis.sum_repr bL' (T (Pi.single j 1))
      have hcoe := congrArg (Submodule.subtype L) hsr
      simp only [map_sum, map_smul] at hcoe
      have h2 := congrFun hcoe i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [Matrix.col_apply, Matrix.mul_apply]
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [C, Pm]
      exact mul_comm _ _
    rw [hCP, T_coe, hSM']
    exact sub_add_cancel _ _

lemma kerZ_param {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) :
    ∃ c : Fin N → Fin (N - ρ) → ℤ,
      (∀ T : Fin (N - ρ) → ℂ, (∀ j, T j ≠ 0) →
        ∀ j : Fin ρ, ∏ i : Fin N, (∏ k : Fin (N - ρ), T k ^ (c i k)) ^ (M j i) = 1) ∧
      (∀ y : Fin N → ℂ, (∀ i, y i ≠ 0) → (∀ j : Fin ρ, ∏ i : Fin N, y i ^ (M j i) = 1) →
        ∃ T : Fin (N - ρ) → ℂ, (∀ k, T k ≠ 0) ∧
          ∀ i : Fin N, y i = ∏ k : Fin (N - ρ), T k ^ (c i k)) := by
  classical
  by_cases hρ : ρ ≤ N
  · let M' : Matrix (Fin ρ) (Fin N) ℤ := M
    obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin N) (Fin ρ) ℤ, M' * S = 1 := rowLat_split M' hρ hM
    obtain ⟨C, P, hMC, hCP⟩ := ker_split_matrix_aux M' S hρ hS
    exact ⟨fun i k => C i k,
      fun T hT j => prod_zpow_row_eq_one M' C hMC T hT j,
      fun y hy hy1 => param_of_split M' C S P hCP y hy hy1⟩
  · exfalso
    have h1 : Fintype.card (Fin ρ) ≤ Module.finrank ℚ (Fin N → ℚ) :=
      LinearIndependent.fintype_card_le_finrank hM.1
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h1
    omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.charEval_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluation formula for `charEval`: the character `charEval x` sends the group-algebra
element `q` to the sum over its support of `q.coeff w * ∏ j, (x j : ℂ) ^ (w j)`.
(Here `Laur m = AddMonoidAlgebra ℂ (Fin m → ℤ)` and `charEval x` is defined in
`Submission.Work.BW.subIdealDefs` via `AddMonoidAlgebra.lift`.) -/
lemma charEval_sum {m : ℕ} (x : Fin m → ℂˣ) (q : Laur m) :
    charEval x q = ∑ w ∈ q.coeff.support, q.coeff w * ∏ j, (x j : ℂ) ^ (w j) := by
  rw [charEval, AddMonoidAlgebra.lift_apply]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [smul_eq_mul]
  congr 1
  simp [Units.coeHom_apply, map_prod, Units.val_zpow_eq_zpow_val]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mono_char_linearIndependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The monomial character `x ↦ ∏ j, (x j : ℂ) ^ (w j)` of the torus `(ℂˣ)^m`, as a monoid
homomorphism into the multiplicative monoid `ℂ`.  (Here the target is the underlying
multiplicative monoid of `ℂ`; the values are always nonzero.) -/
noncomputable def monoChar (m : ℕ) (w : Fin m → ℤ) : (Fin m → ℂˣ) →* ℂ where
  toFun x := ∏ j, (x j : ℂ) ^ (w j)
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [Pi.mul_apply, Units.val_mul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [mul_zpow])

@[simp]
lemma monoChar_apply {m : ℕ} (w : Fin m → ℤ) (x : Fin m → ℂˣ) :
    monoChar m w x = ∏ j, (x j : ℂ) ^ (w j) := rfl

/-- `2 : ℂ` is not a root of unity, so the map `n ↦ 2 ^ n` on `ℤ` is injective. -/
lemma two_cpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [hcast] at h
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow] at h
  exact (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    (Complex.ofReal_injective h)

/-- The character index `w` is determined by the character: distinct `w` give distinct monomial
characters.  Evaluate at the torus point with `j`-th coordinate `2` and all others `1`. -/
lemma monoChar_injective (m : ℕ) : Function.Injective (monoChar m) := by
  intro w w' h
  funext i
  have hx : ∏ j, (((Function.update (1 : Fin m → ℂˣ) i (Units.mk0 (2 : ℂ) (by norm_num))) j : ℂ)
        ^ (w j))
      = ∏ j, (((Function.update (1 : Fin m → ℂˣ) i (Units.mk0 (2 : ℂ) (by norm_num))) j : ℂ)
        ^ (w' j)) := by
    simpa using DFunLike.congr_fun h
      (Function.update (1 : Fin m → ℂˣ) i (Units.mk0 (2 : ℂ) (by norm_num)))
  have e1 : ∏ j, (((Function.update (1 : Fin m → ℂˣ) i (Units.mk0 (2 : ℂ) (by norm_num))) j : ℂ)
        ^ (w j)) = (2 : ℂ) ^ (w i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [Function.update_of_ne hj]
      simp
    · intro hj
      exact absurd (Finset.mem_univ i) hj
  have e2 : ∏ j, (((Function.update (1 : Fin m → ℂˣ) i (Units.mk0 (2 : ℂ) (by norm_num))) j : ℂ)
        ^ (w' j)) = (2 : ℂ) ^ (w' i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [Function.update_of_ne hj]
      simp
    · intro hj
      exact absurd (Finset.mem_univ i) hj
  rw [e1, e2] at hx
  exact two_cpow_inj hx

/-- Linear independence of the monomial characters `x ↦ ∏ j, (x j : ℂ) ^ (w j)` on the
torus `(ℂˣ)^m` (indexed by `w : Fin m → ℤ`, with `zpow` exponents): a finite linear combination
of distinct such characters that vanishes at every torus point has all coefficients zero.
This is Dedekind's linear independence of characters applied to the monoid homs
`(Fin m → ℂˣ) →* ℂ`, `x ↦ ∏ j, (x j : ℂ) ^ (w j)`, together with the fact that distinct `w`
give distinct characters (e.g. evaluate at `x` with `x j = 2` and the other coordinates `1`). -/
lemma mono_char_linearIndependent {m : ℕ} (s : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℂ)
    (h : ∀ x : Fin m → ℂˣ, ∑ w ∈ s, c w * ∏ j, (x j : ℂ) ^ (w j) = 0) :
    ∀ w ∈ s, c w = 0 := by
  have hLI : LinearIndependent ℂ (fun w : Fin m → ℤ => ⇑(monoChar m w)) :=
    (linearIndependent_monoidHom (Fin m → ℂˣ) ℂ).comp (monoChar m) (monoChar_injective m)
  rw [linearIndependent_iff'] at hLI
  refine hLI s c ?_
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, monoChar_apply]
  exact h x

end Work.BW

end

/- SOURCE: Submission.Work.BW.EV_sep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Separation by the evaluation maps `EV a x`

`RingA m = (Laur m)[u] = (ℂ[ℤ^m])[u]` is the ring in which the restrictions of the
multihomogeneous polynomials to the closure `G'` live (see `Submission.Work.BW.subIdealDefs`):
`Laur m = ℂ[ℤ^m]` are the Laurent polynomials in the torus coordinates and `u` is the `G_a`
coordinate.  The evaluation maps
`EV a x : RingA m →+* ℂ`, `p ↦ p(u := a)(t_j := x_j)`,
for a point `a : ℂ` of the affine line and a torus point `x : Fin m → ℂˣ`, jointly separate
elements of `RingA m`: this is the lemma `EV_sep` below.

The proof has two halves.

* **Halving off the `u`-degree.**  Fix the torus point `x`.  The function
  `a ↦ EV a x b` is the value at `a` of the polynomial `b.map (charEval x) : ℂ[X]`, whose
  `n`-th coefficient is `charEval x (b.coeff n)`.  Since it vanishes at every `a : ℂ` and `ℂ` is
  infinite, `b.map (charEval x) = 0` (Mathlib: `Polynomial.funext`), hence
  `charEval x (b.coeff n) = 0` for every `n`.

* **Separating Laurent polynomials.**  The characters `ψ_w : x ↦ ∏_j (x_j)^{w_j}`
  (`w : Fin m → ℤ`) of the torus `(ℂˣ)^m` are distinct monoid homomorphisms into `ℂ`, hence
  linearly independent by Dedekind's theorem (Mathlib: `linearIndependent_monoidHom`); see
  `mono_char_linearIndependent`.  Together with the evaluation formula for `charEval`
  (`charEval_sum`) this shows `b.coeff n = 0` for all `n`, so `b = 0`.
-/

namespace Work.BW

/-- The evaluation maps `EV a x` (`a : ℂ`, `x : Fin m → ℂˣ`) separate the points of
`RingA m = (Laur m)[u]`: the only element killed by all of them is `0`. -/
lemma EV_sep {m : ℕ} (b : RingA m) (h : ∀ (a : ℂ) (x : Fin m → ℂˣ), EV a x b = 0) : b = 0 := by
  apply Polynomial.ext
  intro n
  -- For every torus point `x`, the `n`-th coefficient of `b` is killed by `charEval x`.
  have hq : ∀ x : Fin m → ℂˣ, charEval x (b.coeff n) = 0 := by
    intro x
    have key : Polynomial.map (charEval x : Laur m →+* ℂ) b = 0 := by
      apply Polynomial.funext
      intro a
      rw [Polynomial.eval_zero]
      have hr : ((charEval x : Laur m →+* ℂ)) (algebraMap ℂ (Laur m) a) = a := by
        rw [show ((charEval x : Laur m →+* ℂ)) (algebraMap ℂ (Laur m) a)
            = (charEval x) (algebraMap ℂ (Laur m) a) from rfl]
        rw [AlgHom.commutes]; simp
      have hstep : Polynomial.eval a (Polynomial.map (charEval x : Laur m →+* ℂ) b)
          = EV a x b := by
        rw [Polynomial.eval_map]
        conv_lhs => rw [← hr]
        rw [Polynomial.eval₂_at_apply]
        simp only [Work.BW.EV, RingHom.comp_apply, Polynomial.coe_evalRingHom]
      rw [hstep, h a x]
    have hcc := congrArg (fun p : Polynomial ℂ => p.coeff n) key
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcc
    exact hcc
  -- Linear independence of the torus characters upgrades this to `b.coeff n = 0`.
  have hLI := mono_char_linearIndependent (s := (b.coeff n).coeff.support)
    (c := fun w => (b.coeff n).coeff w)
    (fun x => by rw [← charEval_sum x (b.coeff n)]; exact hq x)
  apply AddMonoidAlgebra.ext
  show (b.coeff n).coeff = (0 : Laur m).coeff
  rw [AddMonoidAlgebra.coeff_zero]
  refine Finsupp.ext (fun w => ?_)
  by_cases hw : w ∈ (b.coeff n).coeff.support
  · simpa using hLI w hw
  · simpa using Finsupp.notMem_support_iff.mp hw

end Work.BW

end

/- SOURCE: Submission.Work.BW.isPrime_of_multiHom -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-
  Mathlib's graded primality criterion (`Ideal.IsHomogeneous.isPrime_iff`) is stated for a grading
  indexed by a linearly ordered cancellative additive monoid.  The multidegree monoid
  `Fin (N+1) →₀ ℕ` carries its lexicographic order only through the `Lex` synonym (which is
  definitionally the identity), and the instance arguments of `Ideal.IsHomogeneous` (`DecidableEq`
  and the `GradedRing` structure) are not proof-irrelevant, so their choice has to be pinned
  explicitly for the statements used here to agree with the statement of Mathlib's lemma: the
  `DecidableEq` has to be the one coming from the linear order, and the grading has to be
  `multigrade N` with that same `DecidableEq` (it is definitionally the weighted grading whose
  pieces are `homPiece N d`).
-/
lemma isPrime_of_multiHom {N : ℕ} (I : Ideal (MR N)) (hne : I ≠ ⊤) (hI : MultiHom N I)
    (h : ∀ f g : MR N, (∃ d, f ∈ homPiece N d) → (∃ d, g ∈ homPiece N d) →
      f * g ∈ I → f ∈ I ∨ g ∈ I) : I.IsPrime := by
  letI : LinearOrder (Lex (Fin (N + 1) →₀ ℕ)) := Finsupp.Lex.linearOrder
  letI : DecidableEq (Lex (Fin (N + 1) →₀ ℕ)) := LinearOrder.toDecidableEq
  letI : GradedRing (multigrade N) := MvPolynomial.weightedGradedAlgebra ℂ (mdegLex N)
  -- `I` is closed under the multihomogeneous components, i.e. it is a homogeneous ideal.
  have hIhom : I.IsHomogeneous (multigrade N) := by
    intro i p hp
    have key : (DirectSum.decompose (multigrade N) p i : MR N)
        = MvPolynomial.weightedHomogeneousComponent (mdeg N) (ofLex i) p :=
      MvPolynomial.weightedDecomposition.decompose'_apply ℂ (mdegLex N) p i
    rw [key]
    exact hI p hp (ofLex i)
  -- Hence the graded criterion applies.
  refine (Ideal.IsHomogeneous.isPrime_iff (𝒜 := multigrade N) hIhom).mpr ⟨hne, ?_⟩
  intro x y hx hy hxy
  obtain ⟨dx, hdx⟩ := hx
  obtain ⟨dy, hdy⟩ := hy
  exact h x y ⟨ofLex dx, hdx⟩ ⟨ofLex dy, hdy⟩ hxy

end Work.BW

end

/- SOURCE: Submission.Work.BW.subIdeal_isPrime -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `subIdeal_isPrime`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

===== DESIGN_B.md =====
# How `zero_estimate_stepwise` is split into nodes (phase 3, 2026-09-27)

**The statement of `zero_estimate_stepwise` does not change.** It matches the workspace text
byte for byte, and only its proof becomes an assembly.

## Files

* **Definitions.** New definitions are in `DefsB.lean` (no `placeholder`). Install it as
  `Submission/Work/BW/DefsB.lean`, importing `Submission.Work.BW.DefsMult`, in `namespace Work.BW`.
* **Nodes.** There are 19 statement files. Each ends in `:= by placeholder` and has no import or
  namespace lines.
* **What each node file holds.** Its doc comment gives the proof idea, the size in k lines, and
  the dependencies.

## Elaboration check

I ran one check on 3.144 with

* **Imports.** The file imported Mathlib, `DefsMult`, `subgroup_rayDeg`, `multiHom_assPrime`,
  `rayDeg_bot`, `rayHilb_poly`, `zeroest_defs` and `rayDeg_mono`.
* **Contents.** `DefsB`, then all 19 statements.
* **Result.** 19 `placeholder` warnings, no errors, and no name clashes with those modules.
* **Not imported.** `refined_bezout` has no olean yet, and `rayDim_lt_of_lt`'s olean is stale.
  The statements here only name those two nodes in doc comments, so importing them is not needed.

## Key simplification

Philippon's operators `δ^x_g` (4.1–4.2) are defined here as polynomial maps. There are no
analytic functions and no "components meeting G" quotients.
* **`transl g`.** A graded `aeval` substitution:
  * `X₀₁ ↦ X₀₁ + g₀X₀₀`;
  * `X_{i1} ↦ gᵢX_{i1}`.
* **`derH w`.** A multidegree-preserving invariant derivation:
  * `w₀X₀₀∂_{X₀₁} + ∑ wᵢX_{i1}∂_{X_{i1}}`.
* **Consequences.**
  * Prop 4.3 becomes an exact identity: `δ^tδ^{t'} = δ^{t+t'}`, and `τ` commutes with `δ`.
  * Prop 4.4 is true by definition, since `Hset` is phrased as ideal membership in `𝔓`.
* **Point sets.** The step point sets are `{sγ : s ≤ S}`, so the chain ideals are explicit
  (`chainIdeal A B`).

## DAG and sizes (k lines, DeepSeek)

| node | deps | size |
|---|---|---|
| **B1** `transl_basic` | — | 0.6–1 |
| **B1** `derH_basic` | — | 1.5–2.5 |
| **B1** `vanish_span` | derH_basic | 0.8–1.5 |
| **B1** `rayHilb_transl` | transl_basic | 0.4–0.8 |
| **B1** `mem_of_vanish_ZG` | transl_basic | 0.8–1.5 |
| **B1** `rayPoly_ne_zero_of_meetsG` | rayHilb_poly | 0.3–0.6 |
| **B2** `closedSub_jordan` | (expPoly_zeros-style independence) | 1.5–2.5 |
| **B2** `closedSub_torus` | Mathlib `linearIndependent_monoidHom` | 0.8–1.5 |
| **B2** `closedSub_structure` | B2a, B2b, ratSpan_saturation | 1.5–2.5 |
| **B2** `stab_closedSub` | transl_basic | 1–2 |
| **B3** `subIdeal_isPrime` | multiHom_subIdeal | 1–1.5 |
| **B3** `wuestholz_length` | derH_basic, subIdeal_isPrime | 2.5–4 |
| **§5.1** `chain_first_stable` | B1, multiHom_assPrime, rayDim_lt_of_lt, rayDeg_bot | 1–2 |
| **§5.1** `hset_contains_steps` | B1 | 0.4–0.8 |
| **§5.1** `hset_zero_cosets` | rayHilb_transl, rayDim_lt_of_lt, rayPoly_ne_zero_of_meetsG, multiHom_assPrime | 1–1.5 |
| **§5.1** `coset_minimalPrime` | mem_of_vanish_ZG, subIdeal_isPrime, B1 | 1.5–2.5 |
| **§5.1** `coset_length` | wuestholz_length, vanish_span, transl_basic | 0.6–1 |
| **§5.1** `stab_step` | all of the above in this table, refined_bezout, rayDeg_bot | 1.5–2.5 |
| **assembly** `zero_estimate_stepwise` | chain_first_stable, stab_step, subgroup_rayDeg | 0.6–1 |
| **total** | | **≈19–34k (central ≈25k)** |

**This is larger than the phase-2 estimate of 9–16k.** That estimate did not count the subgroup
classification B2, the cone Nullstellensatz step, or the §5.1 bookkeeping.

**Parallelism.**
* **Wave 1, can start now:** all of B1, B2 and B3, plus `hset_contains_steps`.
* **Wave 2:** `chain_first_stable`, `hset_zero_cosets`, `coset_minimalPrime` and `coset_length`.
* **Wave 3:** `stab_step`.
* **Wave 4:** the assembly.

## Notes for the owner (H32)

* **`pointwise_zero_dichotomy` / `expPoly_zeros` are not on this route.** `expPoly_zeros` (or its
  proof idea) is reusable in `closedSub_jordan`.
* **`B2` is split** into `closedSub_jordan`, `closedSub_torus` and `closedSub_structure`, with
  `stab_closedSub` separate. Each is ≤ 2.5k.
* **`hmax` hypotheses.** `stab_step` and `hset_zero_cosets` need "𝔓 is of maximal dimension among
  the minimal primes through `G`". `chain_first_stable` supplies it.
-/

namespace Work.BW

noncomputable section

set_option maxHeartbeats 1000000

set_option linter.unusedVariables false


/-- `subIdeal` is a multihomogeneous ideal.  (This is `Work.BW.multiHom_subIdeal`; it is proved
here because the module `Submission.Work.BW.subgroup_rayDeg` that carries it does not currently
build.) -/
lemma subIdeal_multiHom (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    MultiHom N (subIdeal N ρ ε M) := by
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    MvPolynomial.weightedGradedAlgebra ℂ (mdeg N)
  have hgen : ∀ x ∈ {F : MR N | (∃ d, F ∈ homPiece N d) ∧
      ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0},
      SetLike.IsHomogeneousElem (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) x := by
    rintro x ⟨⟨d, hd⟩, -⟩
    exact ⟨d, hd⟩
  have hI : (subIdeal N ρ ε M).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    Ideal.homogeneous_span (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) _ hgen
  intro p hp d
  exact (MvPolynomial.mem_iff_weightedHomogeneousComponent_mem ℂ (mdeg N) hI p).mp hp d

/-- Elements of `subIdeal` vanish at every point of `G'`. -/
lemma subIdeal_vanish {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) {y : Fin (N + 1) → ℂ}
    (hy : InSub N ρ ε M y) {F : MR N} (hF : F ∈ subIdeal N ρ ε M) :
    MvPolynomial.eval (conePt N y) F = 0 := by
  have hle : Ideal.span {G : MR N | (∃ d, G ∈ homPiece N d) ∧
      ∀ z, InSub N ρ ε M z → MvPolynomial.eval (conePt N z) G = 0} ≤
      RingHom.ker (MvPolynomial.eval (conePt N y)) := by
    rw [Ideal.span_le]
    rintro G ⟨-, hGy⟩
    exact hGy y hy
  exact hle hF

/-- `subIdeal` is a proper ideal (`1` does not vanish at the point `(0,1,…,1)` of `G'`). -/
lemma subIdeal_ne_top {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    subIdeal N ρ ε M ≠ ⊤ := by
  intro htop
  have hgone : InSub N ρ ε M (Fin.cons 0 (fun _ : Fin N => 1)) := by
    refine ⟨fun _ => ?_, fun i => ?_, fun j => ?_⟩
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]; exact one_ne_zero
    · refine Finset.prod_eq_one (fun i _ => ?_)
      rw [Fin.cons_succ, one_zpow]
  have h1 : (1 : MR N) ∈ subIdeal N ρ ε M := htop ▸ Submodule.mem_top
  have := subIdeal_vanish ε M hgone h1
  rw [map_one] at this
  exact one_ne_zero this

/-- For a multihomogeneous `F`, membership in `subIdeal` is exactly vanishing on `G'`. -/
lemma subIdeal_mem_iff {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) {d : Fin (N + 1) →₀ ℕ}
    {F : MR N} (hF : F ∈ homPiece N d) :
    F ∈ subIdeal N ρ ε M ↔ ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0 :=
  ⟨fun h y hy => subIdeal_vanish ε M hy h, fun h => Ideal.subset_span ⟨⟨d, hF⟩, h⟩⟩


/-- B3a. The ideal of the closure of a connected `G' = G_a^ε × ker 𝒵` (`𝒵` saturated) is prime.
Proof: test on multihomogeneous elements (graded prime criterion); parametrise `ker 𝒵 ≅ (ℂ^×)^{N-ρ}`
through a complement of the saturated `𝒵`, so restrictions to `G'` become Laurent polynomials in
an integral domain. Size 1–1.5k. -/
theorem subIdeal_isPrime {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) :
    (subIdeal N ρ ε M).IsPrime := by
  classical
  obtain ⟨c, hc_in, hc_surj⟩ := kerZ_param M hM
  refine isPrime_of_multiHom (subIdeal N ρ ε M) (subIdeal_ne_top ε M)
    (subIdeal_multiHom N ρ ε M) ?_
  -- (H): psi vanishes on all of subIdeal
  have hH : ∀ {F : MR N}, F ∈ subIdeal N ρ ε M → psiMap ε c F = 0 := by
    intro F hmem
    refine EV_sep _ (fun a x => ?_)
    rw [EV_psiMap]
    refine subIdeal_vanish ε M ?_ hmem
    refine ⟨fun hε => ?_, fun i => ?_, fun j => ?_⟩
    · rw [gammaPt, Fin.cons_zero]; simp [hε]
    · rw [gammaPt, Fin.cons_succ]
      exact Finset.prod_ne_zero_iff.mpr
        (fun j _ => zpow_ne_zero _ (by exact_mod_cast Units.ne_zero (x j)))
    · rw [gammaPt]
      have hx := hc_in (fun k => ((x k : ℂˣ) : ℂ))
        (fun k => by exact_mod_cast Units.ne_zero (x k)) j
      simpa only [Fin.cons_succ] using hx
  -- (E): for multihomogeneous F, psi F = 0 forces F into subIdeal
  have hE : ∀ {d : Fin (N + 1) →₀ ℕ} {F : MR N}, F ∈ homPiece N d → psiMap ε c F = 0 →
      F ∈ subIdeal N ρ ε M := by
    intro d F hF hpsi
    refine (subIdeal_mem_iff ε M hF).mpr ?_
    intro y hy
    obtain ⟨T, hTne, hTy⟩ :=
      hc_surj (fun i => y i.succ) (fun i => hy.2.1 i) (fun j => hy.2.2 j)
    set x : Fin (N - ρ) → ℂˣ := fun j => Units.mk0 (T j) (hTne j) with hxdef
    have hval : ∀ j, ((x j : ℂˣ) : ℂ) = T j := fun j => Units.val_mk0 _
    have hpoint : gammaPt ε c (y 0) (fun j => ((x j : ℂˣ) : ℂ)) = y := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rw [gammaPt, Fin.cons_zero]
        cases ε with
        | true => simp
        | false => exact (hy.1 rfl).symm
      · intro k
        rw [gammaPt, Fin.cons_succ]
        rw [show (∏ j : Fin (N - ρ), ((x j : ℂˣ) : ℂ) ^ (c k j))
              = ∏ j : Fin (N - ρ), (T j) ^ (c k j) from
            Finset.prod_congr rfl (fun j _ => by rw [hval j])]
        exact (hTy k).symm
    rw [← hpoint, ← EV_psiMap ε c (y 0) x, hpsi, map_zero]
  -- multihomogeneous product condition
  intro x y hx hy hxy
  obtain ⟨dx, hx⟩ := hx
  obtain ⟨dy, hy⟩ := hy
  have hmul : x * y ∈ homPiece N (dx + dy) := by
    rw [homPiece] at hx hy ⊢
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hx hy ⊢
    exact hx.mul hy
  have hprod : psiMap ε c (x * y) = 0 := hH hxy
  rw [map_mul] at hprod
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (hE hx h)
  · exact Or.inr (hE hy h)


end

end Work.BW

end

/- SOURCE: Submission.Work.BW.ZGbigAux.eval_scalePoint_mem -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.ZGbigAux

/-- If a multihomogeneous ideal `𝔓` vanishes at the cone point `x`, then it vanishes at
every torus-scaled point `(v ↦ st v.1 * x v)`.

Indeed, `𝔓` being multihomogeneous, every `G ∈ 𝔓` is the sum of its multihomogeneous
components, each of which lies in `𝔓` and hence vanishes at `x`; and each component is an
eigenvector of the scaling endomorphism, so it also vanishes at the scaled point
(`Work.BW.eval_scale_homPiece`). -/
theorem eval_scalePoint_mem {N : ℕ} (𝔓 : Ideal (Work.BW.MR N)) (hH : Work.BW.MultiHom N 𝔓)
    (st : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ)
    (hx : ∀ G ∈ 𝔓, MvPolynomial.eval x G = 0) :
    ∀ G ∈ 𝔓,
      MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => st v.1 * x v) G = 0 := by
  classical
  intro G hG
  have hfin : Function.HasFiniteSupport
      (fun m : Fin (N + 1) →₀ ℕ =>
        MvPolynomial.weightedHomogeneousComponent (Work.BW.mdeg N) m G) :=
    MvPolynomial.weightedHomogeneousComponent_finsupp G
  have hdecomp : G = ∑ m ∈ hfin.toFinset,
      MvPolynomial.weightedHomogeneousComponent (Work.BW.mdeg N) m G := by
    have h1 : (∑ᶠ m, MvPolynomial.weightedHomogeneousComponent (Work.BW.mdeg N) m G) = G :=
      MvPolynomial.sum_weightedHomogeneousComponent (Work.BW.mdeg N) G
    rw [finsum_eq_sum _ hfin] at h1
    exact h1.symm
  rw [hdecomp, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hc : MvPolynomial.weightedHomogeneousComponent (Work.BW.mdeg N) m G ∈ 𝔓 := hH G hG m
  have hmem : MvPolynomial.weightedHomogeneousComponent (Work.BW.mdeg N) m G ∈
      Work.BW.homPiece N m :=
    MvPolynomial.weightedHomogeneousComponent_mem (Work.BW.mdeg N) G m
  rw [Work.BW.eval_scale_homPiece m _ hmem st x, hx _ hc, mul_zero]

end Work.BW.ZGbigAux

end

/- SOURCE: Submission.Work.BW.ZG_bigGen_sub_Hset -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW block B, phase-4 fix). Your node is `ZG_bigGen_sub_Hset`. Definitions:
Submission.Work.BW.DefsB. PHASE4_FIXES.md gives the verdicts and the proof routes.

===== PHASE4_FIXES.md (excerpt) =====

### H186 on `mem_of_vanish_ZG`: "a cone point of Z(𝔓) scaled by arbitrary λ lands back in ZG 𝔓"

**The statement is true (the owner agrees). The route claim is false only in its literal
"arbitrary λ" form.**
* **What is true and needed.** Take `𝔓` multihomogeneous and a cone point `x ∈ Z(𝔓)` with `OnG x`.
  Scale **factor by factor** by the **nonzero** `λ_i = x(i,0)⁻¹`. Each multihomogeneous component
  `G_d` of an element of `𝔓` satisfies `G_d(λx) = λ^d G_d(x) = 0`. So `λx = conePt y` with
  `y_i = x(i,1)/x(i,0) ≠ 0`, and `y ∈ ZG 𝔓`.
* **What is false.** With `λ_i = 0` the scaled point leaves `G`. With different scalars on the two
  coordinates of one `P¹` factor, the claim fails: take `𝔓 = (X₀₁ − X₀₀)` and scale only `X₀₁`.
* Points with `¬OnG x` are killed by `Π = X₀₀∏X_{i0}X_{i1}`.

### H185 on `coset_minimalPrime`

2. `ZG p ⊆ Z_G(J') ⊆ H_V(0)`, by **`ZG_bigGen_sub_Hset`** (new; this is where `mem_of_vanish_ZG`
   enters). -/

namespace Work.BW

open MvPolynomial

/-! ## Auxiliary lemmas -/

/-- `List.foldr` of the constant identity function. -/
private lemma bwLocal740_list_foldr_id {α β : Type*} (l : List α) (b : β) :
    l.foldr (fun _ x => x) b = b := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons]; exact ih

/-- `applyH` at the zero multi-index is the identity. -/
private lemma bwLocal740_applyH_zero_pt {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (F : MR N) :
    applyH w (0 : Fin q → ℕ) F = F := by
  rw [applyH]
  have hf : (fun (m : Fin q) (Q : MR N) => (derH (w m))^[((0 : Fin q → ℕ) m)] Q)
      = fun _ Q => Q := by
    funext m Q
    simp
  rw [hf]
  exact bwLocal740_list_foldr_id _ _

/-- `gmul` is commutative. -/
private lemma bwLocal740_gmul_comm {N : ℕ} (a b : Fin (N + 1) → ℂ) : gmul a b = gmul b a := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [gmul, Fin.cons_zero]; ring
  · intro i; simp only [gmul, Fin.cons_succ]; ring

/-- A right fold of maps preserving a set stays in the set. -/
private lemma bwLocal740_foldr_mem {N : ℕ} {α : Type*} (f : α → MR N → MR N) (S : Set (MR N))
    (hf : ∀ a, ∀ x ∈ S, f a x ∈ S) (l : List α) {x : MR N} (hx : x ∈ S) :
    l.foldr f x ∈ S := by
  induction l with
  | nil => exact hx
  | cons a l ih => rw [List.foldr_cons]; exact hf a _ ih

/-- The multidegree `a • eᵢ + b • eᵢ` is `(a+b) • eᵢ`. -/
private lemma bwLocal740_smul_single_add {N : ℕ} (i : Fin (N + 1)) (a b : ℕ) :
    a • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ) + b • Finsupp.single i 1
      = Finsupp.single i (a + b) := by
  rw [← add_smul, Finsupp.smul_single]
  simp

/-- Pointwise application of `fsD`. -/
private lemma bwLocal740_fsD_apply {N : ℕ} (D : Fin (N + 1) → ℕ) (j : Fin (N + 1)) :
    (fsD D) j = D j :=
  congrFun (Finsupp.coe_equivFunOnFinite_symm D) j

/-- `fsD D` is the sum of the single multidegrees `D i • eᵢ`. -/
private lemma bwLocal740_sum_single_fsD {N : ℕ} (D : Fin (N + 1) → ℕ) :
    (∑ i : Fin (N + 1), Finsupp.single i (D i)) = fsD D := by
  apply Finsupp.ext
  intro j
  rw [bwLocal740_fsD_apply, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne (Ne.symm hb)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The homogenisation of `P` to multidegree `D` is multihomogeneous of multidegree `D`
(only true when `P` is of multidegree `≤ D`). -/
private lemma bwLocal740_homog_mem_homPiece {N : ℕ} (D : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i) :
    homog D P ∈ homPiece N (fsD D) := by
  rw [← bwLocal740_sum_single_fsD D, homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule, homog]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ ?_
  intro s hs
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ ?_
  intro i _
  have hs' : s i ≤ D i := (MvPolynomial.degreeOf_le_iff.mp (hdeg i)) s hs
  have h1 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i : Fin (N + 1)), (1 : Fin 2)) : MR N) ^ (s i))
      (s i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      ((MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i : Fin (N + 1)), (1 : Fin 2))).pow (s i))
  have h0 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i : Fin (N + 1)), (0 : Fin 2)) : MR N) ^ (D i - s i))
      ((D i - s i) • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      ((MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i : Fin (N + 1)), (0 : Fin 2))).pow (D i - s i))
  have hwt : s i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)
      + (D i - s i) • Finsupp.single i 1 = Finsupp.single i (D i) := by
    rw [bwLocal740_smul_single_add, Nat.add_sub_cancel' hs']
  have h := h1.mul h0
  rwa [hwt] at h

/-- `X_{0,0} ∂/∂X_{0,1}` maps a monomial to a monomial of the same multidegree. -/
private lemma bwLocal740_X00_pderiv01_monomial_isWH {N : ℕ} (m : (Fin (N + 1) × Fin 2) →₀ ℕ) (c : ℂ) :
    MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) *
        MvPolynomial.pderiv ((0 : Fin (N + 1)), (1 : Fin 2)) (MvPolynomial.monomial m c))
      (Finsupp.weight (mdeg N) m) := by
  by_cases h : m ((0 : Fin (N + 1)), (1 : Fin 2)) = 0
  · rw [MvPolynomial.pderiv_monomial, h, Nat.cast_zero, mul_zero,
      MvPolynomial.monomial_zero, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ (mdeg N) _
  · have hX : MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) =
        MvPolynomial.monomial (Finsupp.single ((0 : Fin (N + 1)), (0 : Fin 2)) 1) (1 : ℂ) := by
      simpa using (MvPolynomial.X_pow_eq_monomial (R := ℂ)
        (n := ((0 : Fin (N + 1)), (0 : Fin 2))) (e := 1))
    rw [MvPolynomial.pderiv_monomial, hX, MvPolynomial.monomial_mul, one_mul]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    have hwe : Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (0 : Fin 2)) 1) =
        Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1) := by
      rw [Finsupp.weight_single, Finsupp.weight_single]
      simp [mdeg]
    have h1 : Finsupp.weight (mdeg N)
          (m - Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)
        + Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)
        = Finsupp.weight (mdeg N) m := by
      rw [← map_add, Finsupp.sub_add_single_one_cancel h]
    rw [map_add, hwe, add_comm (Finsupp.weight (mdeg N)
      (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)), h1]

/-- `derH` is additive. -/
private lemma bwLocal740_derH_add {N : ℕ} (v : Fin (N + 1) → ℂ) (a b : MR N) :
    derH v (a + b) = derH v a + derH v b := by
  simp only [derH, map_add, mul_add, Finset.sum_add_distrib]
  abel

/-- The invariant derivation `derH v` preserves every multidegree piece. -/
private lemma bwLocal740_derH_mem_homPiece {N : ℕ} (v : Fin (N + 1) → ℂ) {d : Fin (N + 1) →₀ ℕ}
    {F : MR N} (hF : F ∈ homPiece N d) : derH v F ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hF ⊢
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [show derH v (0 : MR N) = 0 from by simp [derH]]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ (mdeg N) d
  | add p q hp hq ihp ihq =>
    rw [bwLocal740_derH_add]
    exact ihp.add ihq
  | monomial m c hm =>
    rw [← hm]
    simp only [derH, mul_assoc]
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
      exact bwLocal740_X00_pderiv01_monomial_isWH m c
    · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ ?_
      intro i _
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
      rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial]
      exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

/-- Iterated `derH` preserves every multidegree piece. -/
private lemma bwLocal740_derH_iterate_mem {N : ℕ} (v : Fin (N + 1) → ℂ) (k : ℕ)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    (derH v)^[k] F ∈ homPiece N d := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bwLocal740_derH_mem_homPiece v ih

/-- `applyH` preserves every multidegree piece. -/
private lemma bwLocal740_applyH_mem_homPiece {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    applyH w t F ∈ homPiece N d := by
  rw [applyH]
  exact bwLocal740_foldr_mem (fun m Q => (derH (w m))^[t m] Q) (homPiece N d : Set (MR N))
    (fun m x hx => bwLocal740_derH_iterate_mem (w m) (t m) hx) (List.finRange q) hF

/-- Every generator of Philippon's `I_r` is multihomogeneous of multidegree `D`. -/
private theorem bwLocal740_chainGen_mem_homPiece {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) {Q : MR N} (hQ : Q ∈ chainGen w θ D P A B) :
    Q ∈ homPiece N (fsD D) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hQ
  exact (transl_basic (ptTheta θ s) (ptTheta θ s)).2.2.2.1 (fsD D) _
    (bwLocal740_applyH_mem_homPiece w t (bwLocal740_homog_mem_homPiece D P hdeg))

/-- The product `X₀₀ ∏_{i ≥ 1} X_{i0} X_{i1}`, which vanishes at every point of `(P¹)^{N+1}`
having a vanishing coordinate. -/
private noncomputable def bwLocal740_PiP {N : ℕ} : MR N :=
  MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) *
    ∏ i : Fin N,
      (MvPolynomial.X ((i.succ : Fin (N + 1)), (0 : Fin 2)) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), (1 : Fin 2)))

/-- `Π` vanishes at points off the affine cone over `G`. -/
private lemma bwLocal740_eval_PiP_eq_zero_of_not_OnG {N : ℕ} {x : Fin (N + 1) × Fin 2 → ℂ}
    (hx : ¬ OnG N x) : MvPolynomial.eval x (bwLocal740_PiP (N := N)) = 0 := by
  have hprod : MvPolynomial.eval x (bwLocal740_PiP (N := N)) =
      x (0, 0) * ∏ i : Fin N, (x (i.succ, 0) * x (i.succ, 1)) := by
    simp only [bwLocal740_PiP, map_mul, map_prod, MvPolynomial.eval_X]
  rw [hprod]
  rcases eq_or_ne (x (0, 0)) 0 with h0 | h0
  · rw [h0, zero_mul]
  · have hg : ∃ i : Fin N, x (i.succ, 0) * x (i.succ, 1) = 0 := by
      by_contra h
      push_neg at h
      exact hx ⟨h0, fun i => mul_ne_zero_iff.mp (h i)⟩
    obtain ⟨i, hi⟩ := hg
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

/-- `Π` does not lie in a prime ideal meeting `G` on the cone. -/
private lemma bwLocal740_PiP_notMem_of_meetsG {N : ℕ} (𝔓 : Ideal (MR N)) (hG : MeetsG N 𝔓) :
    bwLocal740_PiP (N := N) ∉ 𝔓 := by
  obtain ⟨x, hxG, hxle⟩ := hG
  intro hP
  have hzero : MvPolynomial.eval x (bwLocal740_PiP (N := N)) = 0 := by
    have h1 : bwLocal740_PiP (N := N) ∈ ptIdeal N x := hxle hP
    rwa [ptIdeal, RingHom.mem_ker] at h1
  have hne : MvPolynomial.eval x (bwLocal740_PiP (N := N)) ≠ 0 := by
    have hprod : MvPolynomial.eval x (bwLocal740_PiP (N := N)) =
        x (0, 0) * ∏ i : Fin N, (x (i.succ, 0) * x (i.succ, 1)) := by
      simp only [bwLocal740_PiP, map_mul, map_prod, MvPolynomial.eval_X]
    rw [hprod]
    exact mul_ne_zero hxG.1
      (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hxG.2 i).1 (hxG.2 i).2)
  exact hne hzero

/-- B1e (Nullstellensatz on the cone, relative to `G`). A multihomogeneous `F` over a
multihomogeneous prime `𝔓` meeting `G`, vanishing at all cone points over `ZG 𝔓`, lies in `𝔓`. -/
private theorem bwLocal740_mem_of_vanish_ZG_aux {N : ℕ} (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime)
    (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓) (F : MR N) (hFh : ∃ d, F ∈ homPiece N d)
    (hFv : ∀ v ∈ ZG 𝔓, MvPolynomial.eval (conePt N v) F = 0) : F ∈ 𝔓 := by
  haveI : 𝔓.IsPrime := h𝔓
  have hvan : bwLocal740_PiP (N := N) * F ∈ 𝔓 := by
    have hmem : bwLocal740_PiP (N := N) * F ∈
        MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ 𝔓) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.aeval_eq_eval]
      by_cases hxG : OnG N x
      · obtain ⟨dF, hFmem⟩ := hFh
        have hx0 : ∀ i : Fin (N + 1), x (i, 0) ≠ 0 := by
          intro i
          obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
          · exact hxG.1
          · exact (hxG.2 j).1
        have hcone : ∀ v : Fin (N + 1) × Fin 2,
            conePt N (fun i : Fin (N + 1) => x (i, 1) / x (i, 0)) v
              = (x (v.1, 0))⁻¹ * x v := by
          intro v
          obtain ⟨i, b⟩ := v
          fin_cases b <;> simp [conePt, div_eq_inv_mul, inv_mul_cancel₀ (hx0 i)]
        have hxval : ∀ H ∈ 𝔓, MvPolynomial.eval x H = 0 := by
          intro H hHmem
          have h := (MvPolynomial.mem_zeroLocus_iff.mp hx) H hHmem
          simpa [MvPolynomial.aeval_eq_eval] using h
        have hyvZG : (fun i : Fin (N + 1) => x (i, 1) / x (i, 0)) ∈ ZG 𝔓 := by
          refine ⟨fun i => div_ne_zero (hxG.2 i).2 (hxG.2 i).1, ?_⟩
          intro G hGmem
          have hfun : conePt N (fun i : Fin (N + 1) => x (i, 1) / x (i, 0)) =
              fun v : Fin (N + 1) × Fin 2 => (x (v.1, 0))⁻¹ * x v := funext hcone
          rw [hfun]
          exact ZGbigAux.eval_scalePoint_mem 𝔓 hH (fun i : Fin (N + 1) => (x (i, 0))⁻¹)
            x hxval G hGmem
        have hx_eq : x = fun v : Fin (N + 1) × Fin 2 =>
            x (v.1, 0) * conePt N (fun i : Fin (N + 1) => x (i, 1) / x (i, 0)) v := by
          funext v
          rw [hcone v, ← mul_assoc, mul_inv_cancel₀ (hx0 v.1), one_mul]
        rw [MvPolynomial.eval_mul, hx_eq,
          eval_scale_homPiece dF F hFmem (fun i : Fin (N + 1) => x (i, 0))
            (conePt N (fun i : Fin (N + 1) => x (i, 1) / x (i, 0))),
          hFv (fun i : Fin (N + 1) => x (i, 1) / x (i, 0)) hyvZG, mul_zero, mul_zero]
      · rw [MvPolynomial.eval_mul, bwLocal740_eval_PiP_eq_zero_of_not_OnG hxG, zero_mul]
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) 𝔓] at hmem
  rcases h𝔓.mem_or_mem hvan with h | h
  · exact absurd h (bwLocal740_PiP_notMem_of_meetsG 𝔓 hG)
  · exact h

/-- Phase 4 helper for `coset_minimalPrime` (`Z(J') ∩ G ⊆ H_V(0)`, the density step H185 asked
for). If every generator `τ_v Q` of `J'` vanishes at the cone point over `y ∈ G`, then for each
`Q ∈ chainGen` the multihomogeneous `τ_y Q` vanishes on the cone points over `ZG 𝔓`, so
`τ_y Q ∈ 𝔓` by `mem_of_vanish_ZG` (this is where Zariski density of `ZG 𝔓` enters); pass to the
span since `τ_y` is a ring map. Size 0.5–0.8k. -/
theorem ZG_bigGen_sub_Hset {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A B : ℕ) (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓)
    (y : Fin (N + 1) → ℂ) (hy : InG y)
    (h : ∀ F ∈ bigGen w θ D P A B 𝔓, MvPolynomial.eval (conePt N y) F = 0) :
    y ∈ Hset w 𝔓 (chainIdeal w θ D P A B) 0 := by
  refine ⟨hy, ?_⟩
  intro F hF t ht
  refine vanish_span w y 0 𝔓 (chainGen w θ D P A B) ?_ F hF t ht
  intro Q hQ t ht
  have ht0 : t = 0 := by
    funext k
    exact Nat.eq_zero_of_le_zero
      (le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ k)) ht)
  rw [ht0, bwLocal740_applyH_zero_pt]
  refine bwLocal740_mem_of_vanish_ZG_aux 𝔓 h𝔓 hH hG (transl y Q) ⟨fsD D, ?_⟩ ?_
  · exact (transl_basic y y).2.2.2.1 (fsD D) Q (bwLocal740_chainGen_mem_homPiece w θ D P A B hdeg hQ)
  · intro v hv
    have hbig : transl v Q ∈ bigGen w θ D P A B 𝔓 := ⟨v, hv, Q, hQ, rfl⟩
    have h1 : MvPolynomial.eval (conePt N v) (transl y Q) =
        MvPolynomial.eval (conePt N (gmul y v)) Q := by
      rw [(transl_basic y y).1 (conePt N v) Q, (transl_basic y y).2.1 v]
    have h2 : MvPolynomial.eval (conePt N y) (transl v Q) =
        MvPolynomial.eval (conePt N (gmul v y)) Q := by
      rw [(transl_basic v v).1 (conePt N y) Q, (transl_basic v v).2.1 y]
    rw [h1, bwLocal740_gmul_comm y v, ← h2]
    exact h (transl v Q) hbig

end Work.BW

end

/- SOURCE: Submission.Work.BW.prodX_mem_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- A product of `X_{i1}`-powers times `X_{i0}`-powers over the rows `i ≥ 1` is multihomogeneous
of multidegree the sum of the per-factor degrees `a i • e_{i+1} + b i • e_{i+1}`. -/
theorem prodX_mem_homPiece {N : ℕ} (a b : Fin N → ℕ) :
    (∏ i : Fin N, MvPolynomial.X ((i.succ : Fin (N + 1)), 1) ^ (a i) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), 0) ^ (b i)) ∈
      homPiece N (∑ i : Fin N, (a i • Finsupp.single (i.succ : Fin (N + 1)) 1
        + b i • Finsupp.single (i.succ : Fin (N + 1)) 1)) := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun i : Fin N => (MvPolynomial.X ((i.succ : Fin (N + 1)), 1) ^ (a i) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), 0) ^ (b i) : MR N))
    (fun i : Fin N => a i • Finsupp.single (i.succ : Fin (N + 1)) 1
        + b i • Finsupp.single (i.succ : Fin (N + 1)) 1) ?_
  intro i _
  have hX1 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i.succ : Fin (N + 1)), 1) : MR N) ^ (a i))
      (a i • (Finsupp.single (i.succ : Fin (N + 1)) 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i.succ : Fin (N + 1)), 1)).pow (a i)
  have hX0 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i.succ : Fin (N + 1)), 0) : MR N) ^ (b i))
      (b i • (Finsupp.single (i.succ : Fin (N + 1)) 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i.succ : Fin (N + 1)), 0)).pow (b i)
  exact hX1.mul hX0

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_prodX_conePt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluating the product of `X_{i1}^{a i} X_{i0}^{b i}` (`i ≥ 1`) at the cone point over the
affine point `y` gives `∏ i, y_{i+1}^{a i}` (the `X_{i0}` factors evaluate to `1`). -/
theorem eval_prodX_conePt {N : ℕ} (a b : Fin N → ℕ) (y : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (conePt N y)
      (∏ i : Fin N, MvPolynomial.X ((i.succ : Fin (N + 1)), 1) ^ (a i) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), 0) ^ (b i))
      = ∏ i : Fin N, (y i.succ) ^ (a i) := by
  simp [conePt]

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_zpow_eq_prod_toNat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Lattice condition, split into nonnegative parts: if `y i ≠ 0` for all `i` and
`∏ i, (y i) ^ (z i) = 1` (integer exponents), then the products with the exponents replaced by
their nonnegative parts `(z i).toNat` and `(-(z i)).toNat` agree. -/
theorem prod_zpow_eq_prod_toNat {N : ℕ} (z : Fin N → ℤ) (y : Fin N → ℂ) (hy : ∀ i, y i ≠ 0)
    (h : ∏ i, (y i) ^ (z i) = 1) :
    ∏ i, (y i) ^ ((z i).toNat) = ∏ i, (y i) ^ (((-(z i))).toNat) := by
  -- `(z i).toNat = z i + ((-(z i)).toNat)` as integers, so each power splits multiplicatively.
  have hz : ∀ i, ((z i).toNat : ℤ) = z i + ((-(z i)).toNat : ℤ) := by
    intro i
    have := Int.toNat_sub_toNat_neg (z i)
    omega
  have key : ∀ i, (y i) ^ ((z i).toNat) = (y i) ^ (z i) * (y i) ^ (((-(z i))).toNat) := by
    intro i
    rw [← zpow_natCast (y i) ((z i).toNat), hz i, zpow_add₀ (hy i), zpow_natCast]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, h, one_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.InSub_of_subIdeal -/
section


-- Auxiliary facts about the homogenised binomials of the rows of `M`:

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW block B, phase-4 fix). Your node is `InSub_of_subIdeal`. Definitions: Submission.Work.BW.DefsB. PHASE4_FIXES.md below gives the verdicts and the proof routes (the coset_minimalPrime full proof via mem_of_vanish_ZG plus the helpers; coset_length = wuestholz_length transported by τ_σ, applied directly with no ρ case split). Import siblings; do not reprove them. If a previous owner's partial file exists at ~/snapshots/bw-coset-0927/<name>.lean, you may reuse it (its statement lacked hdeg).

===== PHASE4_FIXES.md =====
# Phase 4: verdicts on the owners' bw3 defect reports (2026-09-27)

**Summary.** None of the four reports shows a false statement. They do expose one real gap of
mine: `coset_minimalPrime` and `coset_length` lack `hdeg`. That fix only adds a hypothesis. I also
add 5 helper nodes that fill routing gaps in `stab_step`, `coset_minimalPrime` and `coset_length`.

**Sources.**
* The live statements in 3.144 `Submission/Work/BW/*.lean`.
* The probes in `probes/0927-1905/`.

**Owners** (from `enqueue.py --status`):

| probe | node |
|---|---|
| H183 | `coset_length` |
| H185 | `coset_minimalPrime` |
| H186 | `mem_of_vanish_ZG` |
| H187 | `stab_step` |

**Elaboration check.** `bw3/fix/*.lean` was tested on 3.144 against `import Submission.Work.BW.DefsB`,

errors, and no name clashes with the workspace.

## Verdicts

### H187 on `hset_zero_cosets`: "covers H_V(0) by stabG, not by a finite-index G′"

**As designed, not a defect.**
* The statement and its doc comment agree: both say "cosets of the stabiliser".
* The finite-index `G'` enters through `closedSub_structure`. The design already had `stab_step`
  combine the two covers.
* The live file is being proved along exactly that line (`hsc_*` aux, the `Φ g` minimal-prime
  argument).

**To make it explicit** I added **`hset_zero_subcosets`**, which composes the two covers
(0.2–0.4k).

### H187 on `coset_length`: "states `primLen J (cosetIdeal σ)` but `wuestholz_length` is about `primLen J (subIdeal)`"

**As designed, not a defect.**
* `coset_length` is the translate of `wuestholz_length` by the ring automorphism `τ_σ`. H183's child
  `primLen_ringEquiv` is exactly that transport step.
* `τ_σ` carries `cosetIdeal σ = τ_{σ⁻¹}(I(G'))` to `I(G')` and `J'` to `τ_σ J'`. It preserves
  `primLen` and minimal primes, and it commutes with `applyH`.

### H187 on `refined_bezout`: "`primLen.toNat` vs `ℕ`"

**A real gap for `stab_step`, but not a false statement.**
* `stab_step` needs `C ≤ primLen` in `ℕ∞` to give `C ≤ primLen.toNat`. That requires
  `primLen ≠ ⊤` at minimal primes. It is true: the localisation at a minimal prime is Artinian.
* **Fix: new node `primLen_ne_top`** (0.4–0.8k).

### H187: "MeetsG / MultiHom hypotheses unused, an unmotivated inequality"

**Not a defect.** Every such hypothesis is used:
* `hset_zero_cosets`:
  * `MeetsG 𝔓` makes each translate `τ_{g⁻¹}𝔓` pass through `G`, so that `rayDim_lt_of_lt` and
    `hmax` apply;
  * `MultiHom I` makes the minimal primes multihomogeneous.
* `coset_*`: `MultiHom 𝔓` and `MeetsG 𝔓` are exactly the hypotheses of `mem_of_vanish_ZG`.

`stab_step` has no `MultiHom` hypothesis. Its `MeetsG` feeds `hset_zero_cosets` and the
`dim G' ≤ dim 𝔓` step: pick `v ∈ ZG 𝔓`, then `v ⋆ G' ⊆ V`.

### H186 on `mem_of_vanish_ZG`: "a cone point of Z(𝔓) scaled by arbitrary λ lands back in ZG 𝔓"

**The statement is true (the owner agrees). The route claim is false only in its literal
"arbitrary λ" form.**
* **What is true and needed.** Take `𝔓` multihomogeneous and a cone point `x ∈ Z(𝔓)` with `OnG x`.
  Scale **factor by factor** by the **nonzero** `λ_i = x(i,0)⁻¹`. Each multihomogeneous component
  `G_d` of an element of `𝔓` satisfies `G_d(λx) = λ^d G_d(x) = 0`. So `λx = conePt y` with
  `y_i = x(i,1)/x(i,0) ≠ 0`, and `y ∈ ZG 𝔓`.
* **What is false.** With `λ_i = 0` the scaled point leaves `G`. With different scalars on the two
  coordinates of one `P¹` factor, the claim fails: take `𝔓 = (X₀₁ − X₀₀)` and scale only `X₀₁`.
* Points with `¬OnG x` are killed by `Π = X₀₀∏X_{i0}X_{i1}`.

**No statement change.** Advice: scale by the specific `x(i,0)⁻¹` per factor.

### H185 on `coset_minimalPrime`: "the isolation claim is false; Zariski density of ZG 𝔓 in Z(𝔓) is needed"

**The isolation claim is true. The density it needs is exactly `mem_of_vanish_ZG`**
(`𝔓 = I(ZG 𝔓)` for a multihomogeneous prime through `G`).

Proof. Take a prime `q` with `J' ≤ q ≤ cosetIdeal σ`.
1. Choose a minimal prime `p` of `J'` with `p ≤ q`. It is multihomogeneous and passes through `G`.
2. `ZG p ⊆ Z_G(J') ⊆ H_V(0)`, by **`ZG_bigGen_sub_Hset`** (new; this is where `mem_of_vanish_ZG`
   enters). `H_V(0)` lies in `⋃_k f_k G'` by `hcov`.
3. Suppose `p` contains no `cosetIdeal f_k`. Pick multihomogeneous `F_k ∈ cosetIdeal f_k \ p`. Then
   `∏F_k` vanishes on the cone points over `ZG p`, so `∏F_k ∈ p` by `mem_of_vanish_ZG`. This
   contradicts primality.
4. Hence `cosetIdeal f_k ≤ p ≤ cosetIdeal σ` for some `k`. So `σG'` lies in the zero set in `G` of
   `cosetIdeal f_k`, which is `f_k G'` by **`InSub_of_subIdeal`** (new: cosets are closed in `G`).
   So `σG' = f_kG'`, and `p = q = cosetIdeal σ`.
5. `J' ≤ cosetIdeal σ` uses **`gmul_mem_ZG_of_stab`** (new: `V ⋆ G_V = V`) and `σ ∈ H_V(0)`.

**The real defect found here is mine.** The route applies `mem_of_vanish_ZG` to `τ_y Q`, which
must be multihomogeneous. `homog D P` is multihomogeneous only when `degreeOf i P ≤ D i`, and
`coset_minimalPrime` did not assume that. **Fix: add `hdeg`.**
* This only adds a hypothesis, so any partial proof stays valid.
* `stab_step` has `hdeg` and passes it on.
* I found no counterexample to the old statement. The fix is needed for the route, not for truth.

### H183 on `coset_length`: "the general 0<ρ<N case needs `wuestholz_length` to fire, which needs cosetIdeal minimal over J′"

**Not a defect.** Minimality is the hypothesis `hmin` of `coset_length`, which `coset_minimalPrime`
supplies in `stab_step`. No case split on `ρ` is needed. Transport by `τ_σ` and apply
`wuestholz_length` directly:
* `hJ`: the automorphism `τ_σ` maps `minimalPrimes J'` to `minimalPrimes (τ_σ J')`, and
  `τ_σ(cosetIdeal σ) = subIdeal`.
* `hT`:
  1. On a generator, `applyH t (τ_σ τ_v Q) = τ_{σv}(δ^t Q)`. It vanishes at `conePt u` for
     `u ∈ G'`, because `v u ∈ ZG 𝔓` (`gmul_mem_ZG_of_stab`) and `σ ∈ H_V(T)`. Being
     multihomogeneous (**needs `hdeg`**), it lies in `subIdeal`.
  2. Pass to the span with `vanish_span` (`g = gone`, `𝔓 := subIdeal`).

**Fix: add `hdeg`** (same reason and same remarks as for `coset_minimalPrime`).

## Does §5.1 still assemble `zero_estimate_stepwise`?

**Yes.** The statement of `zero_estimate_stepwise` and those of `stab_step`, `chain_first_stable`,
`hset_contains_steps`, `hset_zero_cosets`, `wuestholz_length` and `mem_of_vanish_ZG` are unchanged.
In `stab_step`:
1. **`G'`:** `stab_closedSub` and `closedSub_structure` give `G'` and the cover `Fg`.
2. **Covering `H_V(0)`:** `hset_zero_cosets` gives the cover `Fs`; `hset_zero_subcosets` composes
   the two into the `hcov` input.
3. **Step points:** `hset_contains_steps` puts `ptTheta θ s ∈ H_V(T) ⊆ H_V(0)` for `s ≤ S`.
4. **Per coset class** (with `hdeg`):
   * `coset_minimalPrime` shows `cosetIdeal σ` is a minimal prime of `J'`;
   * `coset_length` gives length `≥ C(T+ℓ,ℓ)`;
   * `primLen_ne_top` converts that to `toNat`;
   * `rayHilb_transl` gives `rayDeg = rayDeg(subIdeal)`.
5. **Distinctness:** distinct classes of `{0..S}γ` mod `G'` give distinct coset ideals (by
   `InSub_of_subIdeal`), `cardMod` of them in all.
6. **Bound:** `refined_bezout` on `bigGen` (in `homPiece (fsD D)` by `derH_basic`/`transl_basic`),
   restricted to this subfamily, plus `rayDeg_bot`.
7. **Dimension:** `dim G' ≤ dim 𝔓` from `v ⋆ G' ⊆ V`, `rayHilb` monotonicity and `rayHilb_transl`.

## Node actions for the lead

**Re-dispatch** (add the hypothesis in place; existing partial proofs stay valid):
* `coset_minimalPrime`: adds `(hdeg : ∀ i, P.degreeOf i ≤ D i)` after `P`.
* `coset_length`: adds the same.

**New nodes** (dispatch; each is small):

| node | size (k lines) | serves |
|---|---|---|
| `primLen_ne_top` | 0.4–0.8 | `stab_step` |
| `hset_zero_subcosets` | 0.2–0.4 | `stab_step` |
| `InSub_of_subIdeal` | 0.5–1 | `coset_minimalPrime`, `stab_step` |
| `gmul_mem_ZG_of_stab` | 0.2–0.4 | `coset_minimalPrime`, `coset_length` |
| `ZG_bigGen_sub_Hset` | 0.5–0.8 | `coset_minimalPrime` |

**Unchanged:** `hset_zero_cosets`, `mem_of_vanish_ZG`, `stab_step`, `wuestholz_length`,
`refined_bezout`, `zero_estimate_stepwise`.
-/

namespace Work.BW

/-- Phase 4 helper for `coset_minimalPrime` (cosets are closed in `G`). A point of `G` at whose
cone point every element of `I(G')` vanishes lies in `G'`: use `X₀₁ ∈ I(G')` when `ε = false`, and
the homogenised binomials `∏ X_{i1}^{M⁺} X_{i0}^{M⁻} − ∏ X_{i1}^{M⁻} X_{i0}^{M⁺}` for the rows of `M`.
Size 0.5–1k. -/
theorem InSub_of_subIdeal {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (y : Fin (N + 1) → ℂ)
    (hy : InG y) (h : ∀ F ∈ subIdeal N ρ ε M, MvPolynomial.eval (conePt N y) F = 0) :
    InSub N ρ ε M y := by
  classical
  -- Every `F ∈ subIdeal` vanishes on `G'`, so the multihomogeneous generators detected by
  -- `X₀₁` (when `ε = false`) and the homogenised binomials of the rows of `M` cut out `G'`
  -- inside `G`.
  refine ⟨?_, hy, ?_⟩
  · -- `ε = false`: `X₀₁` vanishes on `G'`, hence at `conePt y`
    intro hε
    have hX : MvPolynomial.X (((0 : Fin (N + 1)), 1) : Fin (N + 1) × Fin 2) ∈
        subIdeal N ρ ε M := by
      refine Ideal.subset_span ⟨?_, ?_⟩
      · exact ⟨Finsupp.single (0 : Fin (N + 1)) 1,
          MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) _⟩
      · intro y' hy'
        rw [MvPolynomial.eval_X]
        simp [conePt, hy'.1 hε]
    have h0 := h _ hX
    rw [MvPolynomial.eval_X] at h0
    simpa [conePt] using h0
  · -- lattice condition: the homogenised binomial
    -- `∏ X_{i1}^{M⁺} X_{i0}^{M⁻} − ∏ X_{i1}^{M⁻} X_{i0}^{M⁺}` of the row `j`
    intro j
    set P1 : MR N := ∏ i : Fin N,
      MvPolynomial.X ((i.succ : Fin (N + 1)), 1) ^ ((M j i).toNat) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), 0) ^ (((-(M j i))).toNat) with hP1def
    set P2 : MR N := ∏ i : Fin N,
      MvPolynomial.X ((i.succ : Fin (N + 1)), 1) ^ (((-(M j i))).toNat) *
        MvPolynomial.X ((i.succ : Fin (N + 1)), 0) ^ ((M j i).toNat) with hP2def
    have hbin : P1 - P2 ∈ subIdeal N ρ ε M := by
      refine Ideal.subset_span ⟨?_, ?_⟩
      · -- multihomogeneity: both products have the same multidegree
        refine ⟨∑ i : Fin N, ((M j i).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1
            + (-(M j i)).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1), ?_⟩
        have h1 : P1 ∈ homPiece N (∑ i : Fin N,
            ((M j i).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1
              + (-(M j i)).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1)) := by
          rw [hP1def]; exact prodX_mem_homPiece _ _
        have h2 : P2 ∈ homPiece N (∑ i : Fin N,
            ((-(M j i)).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1
              + (M j i).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1)) := by
          rw [hP2def]; exact prodX_mem_homPiece _ _
        have hdeg : (∑ i : Fin N, ((M j i).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1
              + (-(M j i)).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1))
            = (∑ i : Fin N, ((-(M j i)).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1
              + (M j i).toNat • Finsupp.single (i.succ : Fin (N + 1)) 1)) :=
          Finset.sum_congr rfl fun i _ => add_comm _ _
        rw [← hdeg] at h2
        exact Submodule.sub_mem (homPiece N _) h1 h2
      · -- the binomial vanishes at the cone point over any point of `G'`
        intro y' hy'
        have e1 : MvPolynomial.eval (conePt N y') P1
            = ∏ i : Fin N, (y' i.succ) ^ ((M j i).toNat) := by
          rw [hP1def]; exact eval_prodX_conePt _ _ _
        have e2 : MvPolynomial.eval (conePt N y') P2
            = ∏ i : Fin N, (y' i.succ) ^ (((-(M j i))).toNat) := by
          rw [hP2def]; exact eval_prodX_conePt _ _ _
        have heq := prod_zpow_eq_prod_toNat (fun i => M j i) (fun i => y' i.succ)
          (fun i => hy'.2.1 i) (hy'.2.2 j)
        rw [MvPolynomial.eval_sub, e1, e2, heq, sub_self]
    -- evaluating the binomial at `conePt y` gives `∏ y_{i+1}^{M⁺} = ∏ y_{i+1}^{M⁻}`
    have hz : MvPolynomial.eval (conePt N y) (P1 - P2) = 0 := h _ hbin
    have e1 : MvPolynomial.eval (conePt N y) P1
        = ∏ i : Fin N, (y i.succ) ^ ((M j i).toNat) := by
      rw [hP1def]; exact eval_prodX_conePt _ _ _
    have e2 : MvPolynomial.eval (conePt N y) P2
        = ∏ i : Fin N, (y i.succ) ^ (((-(M j i))).toNat) := by
      rw [hP2def]; exact eval_prodX_conePt _ _ _
    have hnum : ∏ i : Fin N, (y i.succ) ^ ((M j i).toNat)
        = ∏ i : Fin N, (y i.succ) ^ (((-(M j i))).toNat) := by
      rw [MvPolynomial.eval_sub, e1, e2, sub_eq_zero] at hz
      exact hz
    -- split `M j i = M⁺ - M⁻` and cancel the `M⁻`-product (`y` is nonzero on the torus)
    have hkey : ∀ i : Fin N, (y i.succ) ^ (M j i)
        = (y i.succ) ^ ((M j i).toNat) / (y i.succ) ^ (((-(M j i))).toNat) := by
      intro i
      have h1 : (((M j i).toNat : ℤ)) - ((((-(M j i))).toNat : ℤ)) = M j i :=
        Int.toNat_sub_toNat_neg (M j i)
      calc (y i.succ) ^ (M j i)
          = (y i.succ) ^ (((M j i).toNat : ℤ) - ((((-(M j i))).toNat : ℤ))) := by rw [h1]
        _ = (y i.succ) ^ (((M j i).toNat : ℤ)) / (y i.succ) ^ ((((-(M j i))).toNat : ℤ)) :=
            zpow_sub₀ (hy i) _ _
        _ = (y i.succ) ^ ((M j i).toNat) / (y i.succ) ^ (((-(M j i))).toNat) := by
            rw [zpow_natCast, zpow_natCast]
    have hprod : ∏ i : Fin N, (y i.succ) ^ (M j i)
        = (∏ i : Fin N, (y i.succ) ^ ((M j i).toNat))
          / (∏ i : Fin N, (y i.succ) ^ (((-(M j i))).toNat)) := by
      rw [← Finset.prod_div_distrib]
      exact (Finset.prod_congr rfl fun i _ => (hkey i).symm).symm
    rw [hprod, hnum]
    exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i))

end Work.BW

end

/- SOURCE: Submission.Work.BW.gmul_mem_ZG_of_stab -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Phase 4 helper for `coset_minimalPrime` and `coset_length` (`V ⋆ G_V = V`). If `v ∈ ZG 𝔓` and
`u ∈ stabG 𝔓` then `v u ∈ ZG 𝔓`: for `F ∈ 𝔓`, `F(v u) = (τ_u F)(v)` and `τ_u F ∈ map τ_u 𝔓 = 𝔓`
(`transl_basic`, commutativity of `gmul`). Size 0.2–0.4k. -/
theorem gmul_mem_ZG_of_stab {N : ℕ} (𝔓 : Ideal (MR N)) (v u : Fin (N + 1) → ℂ)
    (hv : v ∈ ZG 𝔓) (hu : u ∈ stabG 𝔓) : gmul v u ∈ ZG 𝔓 := by
  obtain ⟨hvG, hvF⟩ := hv
  obtain ⟨huG, huF⟩ := hu
  refine ⟨?_, ?_⟩
  · -- `InG` is closed under the group law.
    intro i
    simp only [gmul, Fin.cons_succ]
    exact mul_ne_zero (hvG i) (huG i)
  · -- `F ↦ F ∘ conePt` turns the group law into the translation action.
    intro F hF
    have htu : transl u F ∈ 𝔓 := by
      have h : transl u F ∈ Ideal.map (transl u) 𝔓 := Ideal.mem_map_of_mem _ hF
      rwa [huF] at h
    have h1 := (transl_basic u v).1 (conePt N v) F
    have h2 := (transl_basic u v).2.1 v
    have hzero : MvPolynomial.eval (conePt N (gmul u v)) F = 0 := by
      rw [← h2, ← h1]
      exact hvF (transl u F) htu
    have hcomm : gmul u v = gmul v u := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [gmul, Fin.cons_zero]; ring
      · intro i; simp only [gmul, Fin.cons_succ]; ring
    rwa [hcomm] at hzero

end Work.BW

end

/- SOURCE: Submission.Work.BW.ZGbigAux.chainGen_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Every generator of Philippon's chain ideal `I_r` is multihomogeneous of multidegree `D`

`chainGen w θ D P A B` is the set of generators `τ_{sγ} δ^t P^h` (`s ≤ A`, `|t| ≤ B`) of
Philippon's ideal `I_r` (BW §5.1).  This file proves `chainGen_homPiece`: each of these generators
lies in the multidegree-`fsD D` piece `homPiece N (fsD D)` of the homogeneous coordinate ring
`MR N` of `(P¹)^{N+1}`, i.e. every generator is multihomogeneous of the *single* multidegree `D`.

The three ingredients are

* `bwLocal746_homog_mem_homPiece`: the homogenisation `P^h` of `P` to multidegree `D` is multihomogeneous of
  multidegree `D`, as soon as `degreeOf i P ≤ D i` for all `i` (so that the truncated subtractions
  `D i - s i` really complete the exponent `s i` to `D i`);
* `bwLocal746_applyH_mem_homPiece`: the iterated invariant derivations `δ^t = ∏_k (derH (w k))^{t k}`
  preserve every multidegree piece.  This is where the `G_a`-direction `X_{0,0} ∂_{0,1}` needs
  care: `derH v` is a sum of terms `X_{i,0} ∂_{i,1}` and `X_{i+1,1} ∂_{i+1,1}`, i.e. of a
  derivative that drops the weight `e_i` of the factor `i` followed by the multiplication by a
  variable of exactly that weight, so the multidegree is restored;
* `transl_basic` (already in the library): the translation `τ_{sγ}` preserves every multidegree
  piece.
-/

namespace Work.BW.ZGbigAux

/-- A right fold of maps preserving a set stays in the set. -/
private lemma bwLocal746_foldr_mem {N : ℕ} {α : Type*} (f : α → MR N → MR N) (S : Set (MR N))
    (hf : ∀ a, ∀ x ∈ S, f a x ∈ S) (l : List α) {x : MR N} (hx : x ∈ S) :
    l.foldr f x ∈ S := by
  induction l with
  | nil => exact hx
  | cons a l ih => rw [List.foldr_cons]; exact hf a _ ih

/-- The multidegree `a • eᵢ + b • eᵢ` is `(a+b) • eᵢ`. -/
private lemma bwLocal746_smul_single_add {N : ℕ} (i : Fin (N + 1)) (a b : ℕ) :
    a • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ) + b • Finsupp.single i 1
      = Finsupp.single i (a + b) := by
  rw [← add_smul, Finsupp.smul_single]
  simp

/-- Pointwise application of `fsD`. -/
private lemma bwLocal746_fsD_apply {N : ℕ} (D : Fin (N + 1) → ℕ) (j : Fin (N + 1)) :
    (fsD D) j = D j :=
  congrFun (Finsupp.coe_equivFunOnFinite_symm D) j

/-- `fsD D` is the sum of the single multidegrees `D i • eᵢ`. -/
private lemma bwLocal746_sum_single_fsD {N : ℕ} (D : Fin (N + 1) → ℕ) :
    (∑ i : Fin (N + 1), Finsupp.single i (D i)) = fsD D := by
  apply Finsupp.ext
  intro j
  rw [bwLocal746_fsD_apply, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne (Ne.symm hb)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The homogenisation of `P` to multidegree `D` is multihomogeneous of multidegree `D` (only
true when `P` is of multidegree `≤ D`). -/
private lemma bwLocal746_homog_mem_homPiece {N : ℕ} (D : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i) :
    homog D P ∈ homPiece N (fsD D) := by
  rw [← bwLocal746_sum_single_fsD D, homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule, homog]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ ?_
  intro s hs
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ ?_
  intro i _
  have hs' : s i ≤ D i := (MvPolynomial.degreeOf_le_iff.mp (hdeg i)) s hs
  have h1 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i : Fin (N + 1)), (1 : Fin 2)) : MR N) ^ (s i))
      (s i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      ((MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i : Fin (N + 1)), (1 : Fin 2))).pow (s i))
  have h0 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.X ((i : Fin (N + 1)), (0 : Fin 2)) : MR N) ^ (D i - s i))
      ((D i - s i) • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
    simpa [mdeg] using
      ((MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N)
        ((i : Fin (N + 1)), (0 : Fin 2))).pow (D i - s i))
  have hwt : s i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)
      + (D i - s i) • Finsupp.single i 1 = Finsupp.single i (D i) := by
    rw [bwLocal746_smul_single_add, Nat.add_sub_cancel' hs']
  have h := h1.mul h0
  rwa [hwt] at h

/-- `X_{0,0} ∂/∂X_{0,1}` maps a monomial to a monomial of the same multidegree: the two variables
of the `0`-th `P¹` factor carry the same weight, so the derivative `∂/∂X_{0,1}` drops the weight
`e_0` and the multiplication by `X_{0,0}` adds it back. -/
private lemma bwLocal746_X00_pderiv01_monomial_isWH {N : ℕ} (m : (Fin (N + 1) × Fin 2) →₀ ℕ) (c : ℂ) :
    MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) *
        MvPolynomial.pderiv ((0 : Fin (N + 1)), (1 : Fin 2)) (MvPolynomial.monomial m c))
      (Finsupp.weight (mdeg N) m) := by
  by_cases h : m ((0 : Fin (N + 1)), (1 : Fin 2)) = 0
  · rw [MvPolynomial.pderiv_monomial, h, Nat.cast_zero, mul_zero,
      MvPolynomial.monomial_zero, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ (mdeg N) _
  · have hX : MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) =
        MvPolynomial.monomial (Finsupp.single ((0 : Fin (N + 1)), (0 : Fin 2)) 1) (1 : ℂ) := by
      simpa using (MvPolynomial.X_pow_eq_monomial (R := ℂ)
        (n := ((0 : Fin (N + 1)), (0 : Fin 2))) (e := 1))
    rw [MvPolynomial.pderiv_monomial, hX, MvPolynomial.monomial_mul, one_mul]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    have hwe : Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (0 : Fin 2)) 1) =
        Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1) := by
      rw [Finsupp.weight_single, Finsupp.weight_single]
      simp [mdeg]
    have h1 : Finsupp.weight (mdeg N)
          (m - Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)
        + Finsupp.weight (mdeg N) (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)
        = Finsupp.weight (mdeg N) m := by
      rw [← map_add, Finsupp.sub_add_single_one_cancel h]
    rw [map_add, hwe, add_comm (Finsupp.weight (mdeg N)
      (Finsupp.single ((0 : Fin (N + 1)), (1 : Fin 2)) 1)), h1]

/-- `derH` is additive. -/
private lemma bwLocal746_derH_add {N : ℕ} (v : Fin (N + 1) → ℂ) (a b : MR N) :
    derH v (a + b) = derH v a + derH v b := by
  simp only [derH, map_add, mul_add, Finset.sum_add_distrib]
  abel

/-- The invariant derivation `derH v` preserves every multidegree piece. -/
private lemma bwLocal746_derH_mem_homPiece {N : ℕ} (v : Fin (N + 1) → ℂ) {d : Fin (N + 1) →₀ ℕ}
    {F : MR N} (hF : F ∈ homPiece N d) : derH v F ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hF ⊢
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [show derH v (0 : MR N) = 0 from by simp [derH]]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ (mdeg N) d
  | add p q hp hq ihp ihq =>
    rw [bwLocal746_derH_add]
    exact ihp.add ihq
  | monomial m c hm =>
    rw [← hm]
    simp only [derH, mul_assoc]
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
      exact bwLocal746_X00_pderiv01_monomial_isWH m c
    · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ ?_
      intro i _
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
      rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial]
      exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

/-- Iterated `derH` preserves every multidegree piece. -/
private lemma bwLocal746_derH_iterate_mem {N : ℕ} (v : Fin (N + 1) → ℂ) (k : ℕ)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    (derH v)^[k] F ∈ homPiece N d := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bwLocal746_derH_mem_homPiece v ih

/-- `applyH` preserves every multidegree piece. -/
private lemma bwLocal746_applyH_mem_homPiece {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    applyH w t F ∈ homPiece N d := by
  rw [applyH]
  exact bwLocal746_foldr_mem (fun m Q => (derH (w m))^[t m] Q) (homPiece N d : Set (MR N))
    (fun m x hx => bwLocal746_derH_iterate_mem (w m) (t m) hx) (List.finRange q) hF

/-- Every generator of Philippon's `I_r` is multihomogeneous of multidegree `D`. -/
theorem chainGen_homPiece {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A B : ℕ) {Q : Work.BW.MR N} (hQ : Q ∈ Work.BW.chainGen w θ D P A B) :
    Q ∈ Work.BW.homPiece N (Work.BW.fsD D) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hQ
  exact (transl_basic (ptTheta θ s) (ptTheta θ s)).2.2.2.1 (fsD D) _
    (bwLocal746_applyH_mem_homPiece w t (bwLocal746_homog_mem_homPiece D P hdeg))

end Work.BW.ZGbigAux

end

/- SOURCE: Submission.Work.BW.coset_ZG_cosetIdeal -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Every element of `I(G') = subIdeal N ρ ε M` vanishes at the cone point over a point of `G'`. -/
theorem eval_conePt_eq_zero_of_mem_subIdeal {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    {y : Fin (N + 1) → ℂ} (hy : InSub N ρ ε M y) {F : MR N}
    (hF : F ∈ subIdeal N ρ ε M) :
    MvPolynomial.eval (conePt N y) F = 0 := by
  have hle : subIdeal N ρ ε M ≤ RingHom.ker (MvPolynomial.eval (conePt N y)) := by
    rw [subIdeal]
    refine Ideal.span_le.mpr ?_
    rintro Q ⟨-, hQ⟩
    exact RingHom.mem_ker.mpr (hQ y hy)
  exact RingHom.mem_ker.mp (hle hF)

/-- The `G`-points of the zero set of the coset ideal `τ_{f⁻¹}(I(G'))` are exactly the coset
`f · G'`. -/
theorem coset_ZG_cosetIdeal {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    (f : Fin (N + 1) → ℂ) (hf : InG f) :
    ZG (cosetIdeal f ε M) = gmul f '' subSet N ρ ε M := by
  ext v
  constructor
  · intro hv
    rw [ZG] at hv
    obtain ⟨hvG, hv0⟩ := hv
    refine ⟨gmul (ginv f) v, ?_, ?_⟩
    · refine InSub_of_subIdeal ε M (gmul (ginv f) v)
        (hsc_inG_gmul (hsc_inG_ginv hf) hvG) ?_
      intro F hF
      have hF' : transl (ginv f) F ∈ cosetIdeal f ε M := by
        rw [cosetIdeal]
        exact Ideal.mem_map_of_mem _ hF
      have h0 := hv0 _ hF'
      rw [hsc_eval_transl, hsc_coneAct_conePt] at h0
      exact h0
    · rw [← hsc_gmul_assoc, hsc_gmul_ginv_right f hf, hsc_gmul_gone_left]
  · rintro ⟨y, hy, hgy⟩
    rw [← hgy]
    rw [subSet] at hy
    rw [ZG]
    refine ⟨hsc_inG_gmul hf hy.2.1, ?_⟩
    have hle : cosetIdeal f ε M ≤
        RingHom.ker (MvPolynomial.eval (conePt N (gmul f y))) := by
      rw [cosetIdeal, Ideal.map_le_iff_le_comap]
      intro F hF
      show MvPolynomial.eval (conePt N (gmul f y)) (transl (ginv f) F) = 0
      rw [hsc_eval_transl, hsc_coneAct_conePt]
      have hgy' : gmul (ginv f) (gmul f y) = y := by
        rw [← hsc_gmul_assoc, hsc_gmul_ginv_left f hf, hsc_gmul_gone_left]
      rw [hgy']
      exact eval_conePt_eq_zero_of_mem_subIdeal ε M hy hF
    intro F hF
    exact RingHom.mem_ker.mp (hle hF)

end Work.BW

end

/- SOURCE: Submission.Work.BW.coset_minimalPrime -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Work.BW

section CmpAux

variable {N : ℕ}

theorem cmp_InSub_gone {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    InSub N ρ ε M (gone N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _; simp [gone]
  · intro i; simp [gone]
  · intro j; simp [gone]

theorem cmp_InSub_InG {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ} {y : Fin (N + 1) → ℂ}
    (h : InSub N ρ ε M y) : InG y := h.2.1

theorem cmp_inv_zpow_mul_zpow (a : ℂ) (ha : a ≠ 0) (n : ℤ) : (a⁻¹ : ℂ) ^ n * a ^ n = 1 := by
  have key := congrArg (fun z : ℂˣ => (z : ℂ)) (inv_zpow (Units.mk0 a ha) n)
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val] at key
  rw [key]
  exact inv_mul_cancel₀ (zpow_ne_zero n ha)

theorem cmp_InSub_gmul {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ}
    {a b : Fin (N + 1) → ℂ} (ha : InSub N ρ ε M a) (hb : InSub N ρ ε M b) :
    InSub N ρ ε M (gmul a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hε
    rw [gmul, Fin.cons_zero, ha.1 hε, hb.1 hε, add_zero]
  · intro i
    rw [gmul, Fin.cons_succ]
    exact mul_ne_zero (ha.2.1 i) (hb.2.1 i)
  · intro j
    rw [show (∏ i : Fin N, (gmul a b i.succ) ^ (M j i))
        = ∏ i : Fin N, (a i.succ) ^ (M j i) * (b i.succ) ^ (M j i) from
      Finset.prod_congr rfl fun i _ => by rw [gmul, Fin.cons_succ, mul_zpow]]
    rw [Finset.prod_mul_distrib, ha.2.2 j, hb.2.2 j, one_mul]

theorem cmp_InSub_ginv {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ} {a : Fin (N + 1) → ℂ}
    (ha : InSub N ρ ε M a) : InSub N ρ ε M (ginv a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hε
    rw [ginv, Fin.cons_zero, ha.1 hε, neg_zero]
  · intro i
    rw [ginv, Fin.cons_succ]
    exact inv_ne_zero (ha.2.1 i)
  · intro j
    have hne : ∀ i : Fin N, a i.succ ≠ 0 := fun i => ha.2.1 i
    rw [show (∏ i : Fin N, (ginv a i.succ) ^ (M j i))
        = ∏ i : Fin N, ((a i.succ)⁻¹) ^ (M j i) from
      Finset.prod_congr rfl fun i _ => by rw [ginv, Fin.cons_succ]]
    have h1 : (∏ i : Fin N, ((a i.succ)⁻¹) ^ (M j i)) *
        (∏ i : Fin N, (a i.succ) ^ (M j i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => cmp_inv_zpow_mul_zpow _ (hne i) _
    rwa [ha.2.2 j, mul_one] at h1

/-- A point of the coset `f ⋆ G'` that lies in `G` forces `f ∈ G`. -/
theorem cmp_InG_of_mem_coset {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    {f y : Fin (N + 1) → ℂ} (hy : InG y) (h : y ∈ gmul f '' subSet N ρ ε M) : InG f := by
  obtain ⟨u, hu, rfl⟩ := h
  intro i
  have hu' : u i.succ ≠ 0 := hu.2.1 i
  have hy' : f i.succ * u i.succ ≠ 0 := by simpa [gmul, Fin.cons_succ] using hy i
  intro hf
  exact hy' (by rw [hf, zero_mul])

/-- Elements of `subIdeal` vanish at the cone points over `G'`. -/
theorem cmp_subIdeal_vanish {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (F : MR N)
    (hF : F ∈ subIdeal N ρ ε M) (y : Fin (N + 1) → ℂ) (hy : InSub N ρ ε M y) :
    MvPolynomial.eval (conePt N y) F = 0 := by
  change F ∈ RingHom.ker (MvPolynomial.eval (conePt N y))
  rw [subIdeal] at hF
  exact Ideal.span_le.mpr (fun G hG => hG.2 y hy) hF

/-- An ideal generated by multihomogeneous elements is multihomogeneous. -/
theorem cmp_multiHom_span (S : Set (MR N)) (hS : ∀ x ∈ S, ∃ d, x ∈ homPiece N d) :
    MultiHom N (Ideal.span S) := by
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    MvPolynomial.weightedGradedAlgebra ℂ (mdeg N)
  have hgen : ∀ x ∈ S,
      SetLike.IsHomogeneousElem (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) x :=
    fun x hx => hS x hx
  have hI : (Ideal.span S).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    Ideal.homogeneous_span _ _ hgen
  intro p hp d
  exact (MvPolynomial.mem_iff_weightedHomogeneousComponent_mem ℂ (mdeg N) hI p).mp hp d

/-- `J' = (τ_v Q : v ∈ Z(𝔓) ∩ G, Q ∈ chainGen)` is multihomogeneous. -/
theorem cmp_multiHomJ {q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A B : ℕ) (𝔓 : Ideal (MR N)) :
    MultiHom N (Ideal.span (bigGen w θ D P A B 𝔓)) :=
  cmp_multiHom_span _
    (fun x hx => by
      obtain ⟨v, hv, Q, hQ, rfl⟩ := hx
      exact ⟨fsD D, hsc_transl_homPiece v (fsD D)
        (ZGbigAux.chainGen_homPiece w θ D P hdeg A B hQ)⟩)

/-- `Z` is antitone on ideals. -/
theorem cmp_ZG_mono {𝔓 𝔔 : Ideal (MR N)} (h : 𝔓 ≤ 𝔔) : ZG 𝔔 ⊆ ZG 𝔓 :=
  fun _ hy => ⟨hy.1, fun F hF => hy.2 F (h hF)⟩

/-- Passing from the coset `f ⋆ G'` to another point of the same coset does not change it. -/
theorem cmp_subSet_mul_image {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    (f u₀ : Fin (N + 1) → ℂ) (hu₀ : InSub N ρ ε M u₀) :
    gmul f '' subSet N ρ ε M = gmul (gmul f u₀) '' subSet N ρ ε M := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨gmul (ginv u₀) y, cmp_InSub_gmul (cmp_InSub_ginv hu₀) hy,
      (hsc_gmul_assoc f u₀ (gmul (ginv u₀) y)).trans
        (congrArg (gmul f) (hsc_gmul_inv_cancel (a := u₀) (b := y) hu₀.2.1))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨gmul u₀ y, cmp_InSub_gmul hu₀ hy, (hsc_gmul_assoc f u₀ y).symm⟩

/-- **Product argument.** If `p` is a minimal prime of `J'` meeting `G`, and the `G`-points
`Z(p) ∩ G` of `p` are covered by finitely many cosets `f ⋆ G'` (`f ∈ F`), then `p` already
contains one of the corresponding coset ideals `τ_{f⁻¹} I(G')`.

Proof: assume the contrary; choose for each `f` a multihomogeneous generator `g f ∈ τ_{f⁻¹}I(G')`
outside `p`; the product `G` of the `g f` is multihomogeneous and vanishes at every point of
`Z(p) ∩ G` (such a point lies in some coset `f ⋆ G'`, where the factor `g f` vanishes), so
`G ∈ p` by `mem_of_vanish_ZG`, contradicting primality. -/
theorem cmp_exists_le {q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A B : ℕ) (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓)
    (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (F : Finset (Fin (N + 1) → ℂ))
    (hcov : Hset w 𝔓 (chainIdeal w θ D P A B) 0 ⊆ ⋃ f ∈ F, gmul f '' subSet N ρ ε M)
    (p : Ideal (MR N)) (hp : p ∈ (Ideal.span (bigGen w θ D P A B 𝔓)).minimalPrimes)
    (hpG : MeetsG N p) :
    ∃ f ∈ F, cosetIdeal f ε M ≤ p := by
  classical
  have hp_prime : p.IsPrime := hp.isPrime
  haveI : p.IsPrime := hp_prime
  have hJ'le : Ideal.span (bigGen w θ D P A B 𝔓) ≤ p := hp.le
  have hMH_p : MultiHom N p :=
    hsc_multiHom_minimalPrimes (cmp_multiHomJ w θ D P hdeg A B 𝔓) hp
  by_contra hcon
  have hcon' : ∀ f ∈ F, ¬ cosetIdeal f ε M ≤ p := by
    intro f hf hle
    exact hcon ⟨f, hf, hle⟩
  set S : Set (MR N) :=
    {Q : MR N | (∃ d, Q ∈ homPiece N d) ∧
      ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) Q = 0} with hSdef
  have hsub_eq : subIdeal N ρ ε M = Ideal.span S := by rw [subIdeal, hSdef]
  -- one homogeneous generator of each `cosetIdeal f` avoids `p`
  have hmain : ∀ f : Fin (N + 1) → ℂ, f ∈ F → ∃ Q ∈ S, transl (ginv f) Q ∉ p := by
    intro f hf
    by_contra h
    have h' : ∀ Q ∈ S, transl (ginv f) Q ∈ p := by
      intro Q hQ
      by_contra hQp
      exact h ⟨Q, hQ, hQp⟩
    exact hcon' f hf (by
      rw [cosetIdeal, hsub_eq, Ideal.map_span]
      exact Ideal.span_le.mpr (fun x hx => by
        obtain ⟨Q, hQ, rfl⟩ := hx
        exact h' Q hQ))
  have hchoice : ∀ f : Fin (N + 1) → ℂ, ∃ (Q : MR N) (d : Fin (N + 1) →₀ ℕ),
      (f ∈ F → Q ∈ S) ∧ (f ∈ F → Q ∈ homPiece N d) ∧ (f ∈ F → transl (ginv f) Q ∉ p) := by
    intro f
    by_cases hf : f ∈ F
    · obtain ⟨Q, hQS, hQp⟩ := hmain f hf
      obtain ⟨d, hd⟩ := hQS.1
      exact ⟨Q, d, (fun _ => hQS), (fun _ => hd), (fun _ => hQp)⟩
    · exact ⟨0, 0, (fun h => absurd h hf), (fun h => absurd h hf), (fun h => absurd h hf)⟩
  choose Qf dg hQfS hQfhom hQfp using hchoice
  set g : (Fin (N + 1) → ℂ) → MR N := fun f => transl (ginv f) (Qf f) with hgdef
  have hg_mem : ∀ f, f ∈ F → g f ∈ cosetIdeal f ε M := by
    intro f hf
    rw [hgdef, cosetIdeal]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hsub_eq]
    exact Ideal.subset_span (hQfS f hf)
  have hg_notp : ∀ f, f ∈ F → g f ∉ p := by
    intro f hf
    rw [hgdef]
    exact hQfp f hf
  have hg_hom : ∀ f, f ∈ F → g f ∈ homPiece N (dg f) := by
    intro f hf
    rw [hgdef]
    exact hsc_transl_homPiece (ginv f) (dg f) (hQfhom f hf)
  set G : MR N := ∏ f ∈ F, g f with hGdef
  have hG_notp : G ∉ p := by
    intro hmem
    rw [hGdef] at hmem
    obtain ⟨f, hf, hfp⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
    exact hg_notp f hf hfp
  have hG_hom : ∃ d, G ∈ homPiece N d := by
    refine ⟨∑ f ∈ F, dg f, ?_⟩
    rw [hGdef, homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.IsWeightedHomogeneous.prod F g dg (fun f hf => hg_hom f hf)
  have hG_vanish : ∀ v ∈ ZG p, MvPolynomial.eval (conePt N v) G = 0 := by
    intro v hv
    obtain ⟨hvG, hv0⟩ := hv
    have hvHset : v ∈ Hset w 𝔓 (chainIdeal w θ D P A B) 0 :=
      ZG_bigGen_sub_Hset w θ D P hdeg A B 𝔓 h𝔓 hH hG v hvG
        (fun Q hQ => hv0 Q (hJ'le (Ideal.subset_span hQ)))
    have hmem := hcov hvHset
    simp only [Set.mem_iUnion, Set.mem_image] at hmem
    obtain ⟨f, hfF, y, hyS, hgy⟩ := hmem
    have hyG : InSub N ρ ε M y := hyS
    have hfG : InG f := by
      intro i
      have hyne : y i.succ ≠ 0 := hyG.2.1 i
      have hvne : v i.succ ≠ 0 := hvG i
      have hcoord : f i.succ * y i.succ = v i.succ := by
        have h := congrFun hgy i.succ
        simpa [gmul] using h
      intro hzero
      rw [hzero, zero_mul] at hcoord
      exact hvne hcoord.symm
    have hvZG : v ∈ ZG (cosetIdeal f ε M) := by
      rw [coset_ZG_cosetIdeal ε M f hfG]
      exact ⟨y, hyS, hgy⟩
    have hgf : MvPolynomial.eval (conePt N v) (g f) = 0 := hvZG.2 (g f) (hg_mem f hfF)
    rw [hGdef, map_prod]
    exact Finset.prod_eq_zero hfF hgf
  exact hG_notp (mem_of_vanish_ZG p hp_prime hMH_p hpG G hG_hom hG_vanish)

end CmpAux

/-- §5.1(c), components of `J'`. With `G' ⊆ stabG 𝔓` and `H_V(0)` covered by the finitely many
`G'`-cosets indexed by `F`, the closure of the coset `σ ⋆ G'` (`σ ∈ H_V(0)`) is an isolated
component of `J' = (τ_v F : F ∈ chainGen, v ∈ Z(𝔓) ∩ G)`: its ideal `cosetIdeal σ ε M = τ_{σ⁻¹}I(G')`
is a minimal prime of `J'`.

Proof. `cosetIdeal σ ε M` is prime (`subIdeal_isPrime` transported along `τ_σ`) and contains `J'`
(each generator `τ_v Q` is `τ_{σ⁻¹}(τ_σ τ_v Q)` with `τ_σ τ_v Q ∈ I(G')`, because `v ⋆ u ∈ Z(𝔓)` for
`u ∈ G' ⊆ stabG 𝔓` while `τ_σ Q ∈ 𝔓` as `σ ∈ H_V(0)`). For the minimality, let `p ⊇ J'` be a prime
contained in `cosetIdeal σ ε M`, choose a minimal prime `p' ⊆ p` of `J'` and argue with `p'`: it is
multihomogeneous (`multiHom_assPrime`) and meets `G` (through `σ ⋆ G'`), so `Z(p') ⊆ H_V(0)`
(`ZG_bigGen_sub_HSet`); the product argument `cmp_exists_le` produces `f ∈ F` with
`cosetIdeal f ≤ p'`, whence `Z(p') = σ ⋆ G'` (`coset_ZG_cosetIdeal` for the closure of a coset, plus
the fact that the coset of `σ` is the coset of `f`), and `mem_of_vanish_ZG` applied to
multihomogeneous elements of `cosetIdeal σ ε M` yields `cosetIdeal σ ≤ p'`. Hence
`cosetIdeal σ = p' = p`. -/

theorem coset_minimalPrime {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i) (A B : ℕ) (𝔓 : Ideal (MR N))
    (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (hsub : subSet N ρ ε M ⊆ stabG 𝔓)
    (F : Finset (Fin (N + 1) → ℂ))
    (hcov : Hset w 𝔓 (chainIdeal w θ D P A B) 0 ⊆ ⋃ f ∈ F, gmul f '' subSet N ρ ε M)
    (σ : Fin (N + 1) → ℂ) (hσ : σ ∈ Hset w 𝔓 (chainIdeal w θ D P A B) 0) :
    cosetIdeal σ ε M ∈ (Ideal.span (bigGen w θ D P A B 𝔓)).minimalPrimes := by
  classical
  have hσG : InG σ := hσ.1
  have hsurj : Function.Surjective (transl (ginv σ)) := hsc_transl_ginv_surj hσG
  have hgone : InSub N ρ ε M (gone N) := cmp_InSub_gone ε M
  have hMultiJ : MultiHom N (Ideal.span (bigGen w θ D P A B 𝔓)) :=
    cmp_multiHomJ w θ D P hdeg A B 𝔓
  -- `q = cosetIdeal σ ε M` is prime, by transport of `subIdeal_isPrime`
  have hqprime : (cosetIdeal σ ε M).IsPrime := by
    rw [cosetIdeal]
    exact hsc_map_ginv_isPrime hσG (subIdeal_isPrime ε M hM)
  -- `J' ≤ q`: each generator `τ_v Q` is `τ_{σ⁻¹}(τ_σ τ_v Q)` with `τ_σ τ_v Q ∈ I(G')`
  have hJq : Ideal.span (bigGen w θ D P A B 𝔓) ≤ cosetIdeal σ ε M := by
    rw [Ideal.span_le, cosetIdeal]
    rintro F ⟨v, hv, Q, hQ, rfl⟩
    change (transl v) Q ∈ Ideal.map (transl (ginv σ)) (subIdeal N ρ ε M)
    rw [Ideal.mem_map_iff_of_surjective (transl (ginv σ)) hsurj]
    refine ⟨transl σ (transl v Q), ?_, hsc_transl_inv hσG _⟩
    refine Ideal.subset_span ⟨⟨fsD D, ?_⟩, ?_⟩
    · exact hsc_transl_homPiece σ (fsD D)
        (hsc_transl_homPiece v (fsD D) (ZGbigAux.chainGen_homPiece w θ D P hdeg A B hQ))
    · intro y hy
      have hkey : MvPolynomial.eval (conePt N y) (transl σ (transl v Q))
          = MvPolynomial.eval (conePt N (gmul v y)) (transl σ Q) := by
        rw [hsc_eval_transl σ (conePt N y) (transl v Q), hsc_coneAct_conePt σ y,
          hsc_eval_transl v (conePt N (gmul σ y)) Q, hsc_coneAct_conePt v (gmul σ y),
          hsc_eval_transl σ (conePt N (gmul v y)) Q, hsc_coneAct_conePt σ (gmul v y)]
        rw [show gmul v (gmul σ y) = gmul σ (gmul v y) from by
          rw [← hsc_gmul_assoc v σ y, hsc_gmul_comm v σ, hsc_gmul_assoc σ v y]]
      rw [hkey]
      exact (gmul_mem_ZG_of_stab 𝔓 v y hv (hsub hy)).2 (transl σ Q)
        (hsc_Hset_transl_mem hσ (Ideal.subset_span hQ))
  -- `q` meets `G`, at the cone point over `σ`
  have hqG : MeetsG N (cosetIdeal σ ε M) := by
    refine ⟨conePt N σ, ⟨by simp [conePt],
      fun i => ⟨by simp [conePt], by simpa [conePt] using hσG i⟩⟩, ?_⟩
    intro H hH
    change H ∈ Ideal.map (transl (ginv σ)) (subIdeal N ρ ε M) at hH
    rw [Ideal.mem_map_iff_of_surjective (transl (ginv σ)) hsurj] at hH
    obtain ⟨H', hH'mem, rfl⟩ := hH
    rw [ptIdeal, RingHom.mem_ker, hsc_eval_transl, hsc_coneAct_conePt,
      hsc_gmul_ginv_left σ hσG]
    exact cmp_subIdeal_vanish ε M H' hH'mem (gone N) hgone
  -- `σ · G' ⊆ Z(q)`
  have hmemZGq : ∀ u, InSub N ρ ε M u → gmul σ u ∈ ZG (cosetIdeal σ ε M) := by
    intro u hu
    refine ⟨hsc_inG_gmul hσG hu.2.1, ?_⟩
    intro H hH
    change H ∈ Ideal.map (transl (ginv σ)) (subIdeal N ρ ε M) at hH
    rw [Ideal.mem_map_iff_of_surjective (transl (ginv σ)) hsurj] at hH
    obtain ⟨H', hH'mem, rfl⟩ := hH
    rw [hsc_eval_transl, hsc_coneAct_conePt]
    have hassoc : gmul (ginv σ) (gmul σ u) = u := by
      rw [← hsc_gmul_assoc, hsc_gmul_ginv_left σ hσG, hsc_gmul_gone_left]
    rw [hassoc]
    exact cmp_subIdeal_vanish ε M H' hH'mem u hu
  have hσZGq : σ ∈ ZG (cosetIdeal σ ε M) := by
    have h := hmemZGq (gone N) hgone
    rwa [hsc_gmul_gone_right] at h
  -- minimality
  refine ⟨⟨hqprime, hJq⟩, ?_⟩
  intro y hy hyq
  obtain ⟨hyprime, hJy⟩ := hy
  haveI : y.IsPrime := hyprime
  obtain ⟨p, hpmin, hpy⟩ :=
    Ideal.exists_minimalPrimes_le (I := Ideal.span (bigGen w θ D P A B 𝔓)) hJy
  have hpprime : p.IsPrime := hpmin.isPrime
  have hpMultiHom : MultiHom N p := hsc_multiHom_minimalPrimes hMultiJ hpmin
  have hpG : MeetsG N p := hsc_meetsG_mono (le_trans hpy hyq) hqG
  -- restrict the given cover of `H_V(0)` to its points of `G`
  set F' : Finset (Fin (N + 1) → ℂ) := F.filter (fun f => InG f) with hF'def
  have hcov' : Hset w 𝔓 (chainIdeal w θ D P A B) 0 ⊆ ⋃ f ∈ F', gmul f '' subSet N ρ ε M := by
    intro g hg
    obtain ⟨f, hfF, hgf⟩ := Set.mem_iUnion₂.mp (hcov hg)
    exact Set.mem_iUnion₂.mpr
      ⟨f, Finset.mem_filter.mpr ⟨hfF, cmp_InG_of_mem_coset ε M hg.1 hgf⟩, hgf⟩
  obtain ⟨f, hfF', hfcoset⟩ :=
    cmp_exists_le w θ D P hdeg A B 𝔓 h𝔓 hH hG ε M hM F' hcov' p hpmin hpG
  have hfInG : InG f := (Finset.mem_filter.mp hfF').2
  -- `Z(p) ∩ G = σ ⋆ G'`
  have hZGf : ZG (cosetIdeal f ε M) = gmul f '' subSet N ρ ε M :=
    coset_ZG_cosetIdeal ε M f hfInG
  have hZGp_sub : ZG p ⊆ gmul f '' subSet N ρ ε M := by
    rw [← hZGf]
    exact cmp_ZG_mono hfcoset
  have hσZGp : σ ∈ ZG p := (cmp_ZG_mono hpy) ((cmp_ZG_mono hyq) hσZGq)
  obtain ⟨u₀, hu₀, hσeq⟩ := hZGp_sub hσZGp
  have hcoseteq : gmul f '' subSet N ρ ε M = gmul σ '' subSet N ρ ε M := by
    rw [← hσeq]
    exact cmp_subSet_mul_image ε M f u₀ hu₀
  have hZGp : ZG p = gmul σ '' subSet N ρ ε M := by
    refine le_antisymm ?_ ?_
    · rw [← hcoseteq]; exact hZGp_sub
    · rintro z ⟨u, hu, rfl⟩
      exact (cmp_ZG_mono hpy) ((cmp_ZG_mono hyq) (hmemZGq u hu))
  -- `q ≤ p`, again by `mem_of_vanish_ZG`
  have hqp : cosetIdeal σ ε M ≤ p := by
    intro X hX
    change X ∈ Ideal.map (transl (ginv σ)) (subIdeal N ρ ε M) at hX
    rw [Ideal.mem_map_iff_of_surjective (transl (ginv σ)) hsurj] at hX
    obtain ⟨H, hHmem, rfl⟩ := hX
    have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) (φ := H)
    have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) H
    rw [finsum_eq_sum _ hfin] at hsum
    have hMultiSub : MultiHom N (subIdeal N ρ ε M) := cmp_multiHom_span _ (fun x hx => hx.1)
    have hterm : ∀ d ∈ hfin.toFinset,
        transl (ginv σ) (MvPolynomial.weightedHomogeneousComponent (mdeg N) d H) ∈ p := by
      intro d hd
      refine mem_of_vanish_ZG p hpprime hpMultiHom hpG
        (transl (ginv σ) (MvPolynomial.weightedHomogeneousComponent (mdeg N) d H))
        ⟨d, hsc_transl_homPiece (ginv σ) d
          (MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) H d)⟩ ?_
      intro z hz
      rw [hZGp] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [hsc_eval_transl, hsc_coneAct_conePt]
      have hassoc : gmul (ginv σ) (gmul σ u) = u := by
        rw [← hsc_gmul_assoc, hsc_gmul_ginv_left σ hσG, hsc_gmul_gone_left]
      rw [hassoc]
      exact cmp_subIdeal_vanish ε M _ (hMultiSub H hHmem d) u hu
    rw [← hsum, map_sum]
    exact Submodule.sum_mem _ hterm
  exact le_trans hqp hpy

end Work.BW

end

/- SOURCE: Submission.Work.BW.wuestholzDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Definitions for the Wüstholz multiplicity estimate (`Work.BW.wuestholz_length`).

The generators of the ideal `𝔓 = subIdeal N ρ ε M` of the connected subgroup
`G' = G_a^ε × ker 𝒵` are, up to units,
* the homogenised character equations `χ^{M_j} - 1` (`j : Fin ρ`), and
* `X₀₁` when `ε = false`.

For a derivation `derH w` one has `derH w (χ^{M_j}-1) = (M_j · w) · unitMon M j`, where
`unitMon M j = ∏ X_{i1}^{M⁺} X_{i0}^{M⁻}` is a unit in the local ring at `𝔓`.  These are the
ingredients of Philippon's 4.6–4.7 (`δ_i u_j ≡ δ_{ij}`), which is what the Wüstholz length
bound `C(T+ℓ,ℓ) ≤ primLen J 𝔓` is built from. -/

namespace Work.BW

/-- The unit monomial `∏ i, X_{i.succ,1}^{M i⁺} X_{i.succ,0}^{M i⁻}` attached to the row `M j`. -/
noncomputable def unitMon {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) : MR N :=
  ∏ i : Fin N,
    MvPolynomial.X ((i.succ, (1 : Fin 2))) ^ (M j i).toNat *
      MvPolynomial.X ((i.succ, (0 : Fin 2))) ^ (-(M j i)).toNat

/-- The complementary monomial `∏ i, X_{i.succ,0}^{M i⁺} X_{i.succ,1}^{M i⁻}`. -/
noncomputable def dualMon {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) : MR N :=
  ∏ i : Fin N,
    MvPolynomial.X ((i.succ, (0 : Fin 2))) ^ (M j i).toNat *
      MvPolynomial.X ((i.succ, (1 : Fin 2))) ^ (-(M j i)).toNat

/-- The multihomogeneous equation `χ^{M_j} - 1` of `ker 𝒵`, homogenised. -/
noncomputable def homogChi {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) : MR N :=
  unitMon M j - dualMon M j

/-- The linear form attached to the `j`-th generator: `M_j · v` for `j : Fin ρ`, and the
`G_a`-coordinate `v 0` for the last index `ρ` (the generator `X₀₁`, used when `ε = false`). -/
noncomputable def chiFun {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (v : Fin (N + 1) → ℂ) :
    Fin (ρ + 1) → ℂ :=
  fun j => if h : (j : ℕ) < ρ then ∑ i : Fin N, (M ⟨j, h⟩ i : ℂ) * v i.succ else v 0

/-- The monomial multiplying `chiFun` in `derH w (uGen M ε j)`: the unit monomial `unitMon`
for `j : Fin ρ`, and `0` (when `ε = true`) or `X₀₀` (when `ε = false`) for the last index. -/
noncomputable def chiMon {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) :
    Fin (ρ + 1) → MR N :=
  fun j => if h : (j : ℕ) < ρ then unitMon M ⟨j, h⟩
    else if ε then 0 else MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2)))

/-- The generators of `𝔓` used in the Wüstholz argument: the homogenised `χ^{M_j} - 1`
(`j : Fin ρ`), and `X₀₁` for the last index (when `ε = false`; `0` when `ε = true`). -/
noncomputable def uGen {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) : Fin (ρ + 1) → MR N :=
  fun j => if h : (j : ℕ) < ρ then homogChi M ⟨j, h⟩
    else if ε then 0 else MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2)))

/-- Composition of a family of operators according to a multi-index:
`applyL Λ α = Λ 0^{α 0} ∘ Λ 1^{α 1} ∘ ⋯` (the same `foldr` convention as `applyH`). -/
noncomputable def applyL {R : Type*} {ℓ : ℕ} (Λ : Fin ℓ → R → R) (α : Fin ℓ → ℕ) (x : R) : R :=
  (List.finRange ℓ).foldr (fun i q => (Λ i)^[α i] q) x

/-- The "weighted degree-`τ` part" `∑_{|β| = τ} C β · ∏ u i ^ (β i)`. -/
noncomputable def weightedSum {R : Type*} [CommSemiring R] {ℓ : ℕ} (u : Fin ℓ → R) (τ : ℕ)
    (C : (Fin ℓ → ℕ) → R) : R :=
  ∑ β ∈ (Fintype.piFinset (fun _ : Fin ℓ => Finset.range (τ + 1))).filter
      (fun β => ∑ i, β i = τ), C β * ∏ i, u i ^ (β i)


/-- The constant-coefficient derivation `∑ k, c i k • derH (w k)` (the operator `Λ i` of the
Wüstholz argument). -/
noncomputable def opOf {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) (F : MR N) : MR N :=
  ∑ k, c i k • derH (w k) F

end Work.BW

namespace Work.BW

/-- The monomial `∏ i, u i ^ β i`. -/
noncomputable def monoPow {R : Type*} [CommMonoid R] {ℓ : ℕ} (u : Fin ℓ → R)
    (β : Fin ℓ → ℕ) : R :=
  ∏ i, u i ^ β i

/-- The multi-indices `β : Fin ℓ → ℕ` of total degree `τ` and entries `≤ τ`. -/
noncomputable def weightFinset (ℓ τ : ℕ) : Finset (Fin ℓ → ℕ) :=
  (Fintype.piFinset (fun _ : Fin ℓ => Finset.range (τ + 1))).filter (fun β => ∑ i, β i = τ)

lemma weightedSum_eq {R : Type*} [CommSemiring R] {ℓ : ℕ} (u : Fin ℓ → R) (τ : ℕ)
    (C : (Fin ℓ → ℕ) → R) :
    weightedSum u τ C = ∑ β ∈ weightFinset ℓ τ, C β * monoPow u β := rfl

/-- The index type of the generators of `𝔓` used in the Wüstholz argument: the `ρ` character
equations, plus the `G_a`-coordinate when `ε = false`. -/
abbrev uIdx (ρ : ℕ) (ε : Bool) : Type := Fin (ρ + (if ε then 0 else 1))

/-- The usable indices, viewed inside `Fin (ρ+1)`. -/
def uIdxEmb {ρ : ℕ} {ε : Bool} (j : uIdx ρ ε) : Fin (ρ + 1) :=
  ⟨j.1, lt_of_lt_of_le j.2 (by split <;> omega)⟩

/-- The matrix of linear forms `chiFun M (w k) j` attached to the generators. -/
noncomputable def chiMat {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (M : Fin ρ → Fin N → ℤ)
    (ε : Bool) : Matrix (uIdx ρ ε) (Fin q) ℂ :=
  Matrix.of (fun j k => chiFun M (w k) (uIdxEmb j))


end Work.BW

end

/- SOURCE: Submission.Work.BW.derH_derivation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! # `derH` is a derivation with constant coefficients

`derH w` is the homogeneous (multidegree-preserving) invariant derivation
`w₀ X₀₀ ∂_{X₀₁} + ∑ᵢ wᵢ X_{i1} ∂_{X_{i1}}` of `(P¹)^{N+1}`, and `applyH w t` is the
composition of its iterates. This file proves that `derH` is additive, satisfies Leibniz,
is `ℂ`-linear, kills `1`, is (as a derivation) independent of the parameter `w` so that any
two commute, and that consequently `derH (w k)` raises the `k`-th exponent of `applyH`.

The proof packages `derH w` as a genuine `Derivation ℂ (MR N) (MR N)` (a `ℂ`-sum of the
`ℂ`-linear derivations `C (w j) * X (bwLocal750_mulV j) • pderiv (j,1)`), which gives additivity,
Leibniz and `ℂ`-linearity for free; commutativity is a finite check against the generators
`X u`, and the shift identity follows from the fold structure of `applyH`. -/

open MvPolynomial (C X pderiv)

/-- The variable by which `derH v` multiplies in the direction `(j,1)`: `X_{00}` for `j = 0`
(a translation along the `G_a` factor) and `X_{j1}` otherwise. -/
private def bwLocal750_mulV {N : ℕ} (j : Fin (N + 1)) : Fin (N + 1) × Fin 2 :=
  if j = 0 then (0, 0) else (j, 1)

/-- `derH v` written as a single sum over `Fin (N+1)`. -/
private lemma bwLocal750_derH_eq_sum {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    derH v F = ∑ j : Fin (N + 1), C (v j) * X (bwLocal750_mulV j) * pderiv (j, 1) F := by
  rw [derH, Fin.sum_univ_succ]
  simp only [bwLocal750_mulV, ite_true, Fin.succ_ne_zero]
  simp

/-- Value of `derH v` on a coordinate variable. -/
private lemma bwLocal750_derH_X {N : ℕ} (v : Fin (N + 1) → ℂ) (u : Fin (N + 1) × Fin 2) :
    derH v (X u) = if u.2 = 1 then C (v u.1) * X (bwLocal750_mulV u.1) else 0 := by
  obtain ⟨j0, b⟩ := u
  rw [bwLocal750_derH_eq_sum]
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

private lemma bwLocal750_derH_X_mulV {N : ℕ} (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    derH v (X (bwLocal750_mulV j)) = if j = 0 then 0 else C (v j) * X (bwLocal750_mulV j) := by
  rw [bwLocal750_derH_X]
  by_cases hj : j = 0
  · subst hj; simp [bwLocal750_mulV]
  · simp [bwLocal750_mulV, hj]

private lemma bwLocal750_derH_zero {N : ℕ} (v : Fin (N + 1) → ℂ) : derH v 0 = 0 := by simp [derH]

private lemma bwLocal750_derH_C_mul {N : ℕ} (v : Fin (N + 1) → ℂ) (c : ℂ) (F : MR N) :
    derH v (C c * F) = C c * derH v F := by
  simp only [derH, MvPolynomial.pderiv_C_mul]
  rw [mul_add, Finset.mul_sum]
  ring_nf

/-- `derH v` as a genuine derivation. -/
private noncomputable def bwLocal750_derHd {N : ℕ} (v : Fin (N + 1) → ℂ) :
    Derivation ℂ (MR N) (MR N) :=
  ∑ j : Fin (N + 1), (C (v j) * X (bwLocal750_mulV j)) • pderiv (j, 1)

private lemma bwLocal750_sum_deriv_apply {N : ℕ} (s : Finset (Fin (N + 1)))
    (D : Fin (N + 1) → Derivation ℂ (MR N) (MR N)) (F : MR N) :
    (∑ i ∈ s, D i) F = ∑ i ∈ s, D i F := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private lemma bwLocal750_derHd_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    bwLocal750_derHd v F = derH v F := by
  rw [bwLocal750_derH_eq_sum, bwLocal750_derHd, bwLocal750_sum_deriv_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.smul_apply, smul_eq_mul]

private lemma bwLocal750_derH_leibniz {N : ℕ} (v : Fin (N + 1) → ℂ) (a b : MR N) :
    derH v (a * b) = derH v a * b + a * derH v b := by
  rw [← bwLocal750_derHd_apply, ← bwLocal750_derHd_apply, ← bwLocal750_derHd_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma bwLocal750_derH_add {N : ℕ} (v : Fin (N + 1) → ℂ) (F G : MR N) :
    derH v (F + G) = derH v F + derH v G := by
  rw [← bwLocal750_derHd_apply, ← bwLocal750_derHd_apply, ← bwLocal750_derHd_apply, Derivation.map_add]

private lemma bwLocal750_derH_comm {N : ℕ} (v v' : Fin (N + 1) → ℂ) (F : MR N) :
    derH v (derH v' F) = derH v' (derH v F) := by
  have h : ⁅bwLocal750_derHd v, bwLocal750_derHd v'⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro u
    simp only [Derivation.commutator_apply, bwLocal750_derHd_apply, Derivation.zero_apply]
    by_cases h2 : u.2 = 1
    · by_cases h1 : u.1 = 0
      · rw [bwLocal750_derH_X v' u, bwLocal750_derH_X v u, if_pos h2, if_pos h2, bwLocal750_derH_C_mul, bwLocal750_derH_C_mul,
          bwLocal750_derH_X_mulV, bwLocal750_derH_X_mulV, if_pos h1, if_pos h1]
        simp
      · rw [bwLocal750_derH_X v' u, bwLocal750_derH_X v u, if_pos h2, if_pos h2, bwLocal750_derH_C_mul, bwLocal750_derH_C_mul,
          bwLocal750_derH_X_mulV, bwLocal750_derH_X_mulV, if_neg h1, if_neg h1]
        ring
    · rw [bwLocal750_derH_X v' u, bwLocal750_derH_X v u, if_neg h2, if_neg h2, bwLocal750_derH_zero, bwLocal750_derH_zero]
      ring
  have h2 : derH v (derH v' F) - derH v' (derH v F) = 0 := by
    have hh := Derivation.commutator_apply (D1 := bwLocal750_derHd v) (D2 := bwLocal750_derHd v') F
    rw [h, Derivation.zero_apply, bwLocal750_derHd_apply, bwLocal750_derHd_apply, bwLocal750_derHd_apply, bwLocal750_derHd_apply] at hh
    exact hh.symm
  exact sub_eq_zero.mp h2

/-- `derH v` is `ℂ`-linear (for the `MR N`-module structure induced by its `ℂ`-algebra
structure). -/
private lemma bwLocal750_derH_smul {N : ℕ} (v : Fin (N + 1) → ℂ) (c : ℂ) (F : MR N) :
    derH v (c • F) = c • derH v F := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, bwLocal750_derH_C_mul]

/-- `derH v` kills `1`. -/
private lemma bwLocal750_derH_one {N : ℕ} (v : Fin (N + 1) → ℂ) : derH v (1 : MR N) = 0 := by
  simp [derH]

/-! ### The fold structure of `applyH` -/

private lemma bwLocal750_derH_iterate_add {N : ℕ} (v : Fin (N + 1) → ℂ) (k : ℕ) (F G : MR N) :
    (derH v)^[k] (F + G) = (derH v)^[k] F + (derH v)^[k] G := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply']; rw [ih, bwLocal750_derH_add]

private lemma bwLocal750_derH_pow_comm {N : ℕ} (v v' : Fin (N + 1) → ℂ)
    (hcomm : ∀ F, derH v (derH v' F) = derH v' (derH v F)) (k : ℕ) (F : MR N) :
    derH v ((derH v')^[k] F) = (derH v')^[k] (derH v F) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]

/-- The composition of the derivations `derH (w m)` with multiplicities `t m`, over a list
`l` (the definitional unfolding of `applyH` for `l = List.finRange q`). -/
private noncomputable def bwLocal750_apFold {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F : MR N) : MR N :=
  l.foldr (fun m Q => (derH (w m))^[t m] Q) F

private lemma bwLocal750_applyH_eq_apFold {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    (F : MR N) : applyH w t F = bwLocal750_apFold w (List.finRange q) t F := rfl

private lemma bwLocal750_apFold_cons {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (m : Fin q)
    (l : List (Fin q)) (t : Fin q → ℕ) (F : MR N) :
    bwLocal750_apFold w (m :: l) t F = (derH (w m))^[t m] (bwLocal750_apFold w l t F) := rfl

private lemma bwLocal750_apFold_congr {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    {u v : Fin q → ℕ} (h : ∀ m ∈ l, u m = v m) (F : MR N) :
    bwLocal750_apFold w l u F = bwLocal750_apFold w l v F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [bwLocal750_apFold_cons]
    rw [h m (by simp), ih (fun j hj => h j (by simp [hj]))]

private lemma bwLocal750_apFold_eq_self {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F : MR N) (h : ∀ m ∈ l, t m = 0) : bwLocal750_apFold w l t F = F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [bwLocal750_apFold_cons]
    rw [h m (by simp), ih (fun j hj => h j (by simp [hj]))]
    simp

private lemma bwLocal750_apFold_add {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F G : MR N) :
    bwLocal750_apFold w l t (F + G) = bwLocal750_apFold w l t F + bwLocal750_apFold w l t G := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [bwLocal750_apFold_cons, ih, bwLocal750_derH_iterate_add]

private lemma bwLocal750_apFold_derH_comm {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    {m : Fin q} (hm : m ∉ l) (t : Fin q → ℕ) (F : MR N) :
    derH (w m) (bwLocal750_apFold w l t F) = bwLocal750_apFold w l t (derH (w m) F) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hm' : m ∉ l := fun h => hm (List.mem_cons_of_mem j h)
    have hmj : m ≠ j := fun h => hm (h ▸ List.mem_cons_self)
    simp only [bwLocal750_apFold_cons]
    rw [bwLocal750_derH_pow_comm (w m) (w j) (fun F => bwLocal750_derH_comm _ _ F) (t j) (bwLocal750_apFold w l t F), ih hm']

private lemma bwLocal750_apFold_derH_iterate_comm {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ)
    (l : List (Fin q)) {m : Fin q} (hm : m ∉ l) (t : Fin q → ℕ) (k : ℕ) (F : MR N) :
    (derH (w m))^[k] (bwLocal750_apFold w l t F) = bwLocal750_apFold w l t ((derH (w m))^[k] F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, bwLocal750_apFold_derH_comm w l hm]

private lemma bwLocal750_apFold_comp {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (hl : l.Nodup) (t t' : Fin q → ℕ) (F : MR N) :
    bwLocal750_apFold w l t (bwLocal750_apFold w l t' F) = bwLocal750_apFold w l (t + t') F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hml : m ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    simp only [bwLocal750_apFold_cons, Pi.add_apply]
    rw [← bwLocal750_apFold_derH_iterate_comm w l hml t (t' m), ← Function.iterate_add_apply, ih hl']

private lemma bwLocal750_apFold_single {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (hl : l.Nodup) {m : Fin q} (hm : m ∈ l) (F : MR N) :
    bwLocal750_apFold w l (Pi.single m 1) F = derH (w m) F := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    simp only [bwLocal750_apFold_cons]
    by_cases hjm : j = m
    · subst hjm
      rw [Pi.single_eq_same]
      rw [bwLocal750_apFold_eq_self w l (Pi.single j 1) F (fun k hk => by
        rw [Pi.single_eq_of_ne (by intro h; exact hj (h ▸ hk))])]
      simp
    · rw [Pi.single_eq_of_ne (by intro h; exact hjm h)]
      simp only [Function.iterate_zero_apply]
      exact ih hl' (by rcases List.mem_cons.mp hm with h | h
                       · exact absurd h.symm hjm
                       · exact h)

/-- The formal derivatives compose: `applyH w t ∘ applyH w t' = applyH w (t + t')`. -/
private lemma bwLocal750_applyH_compose {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t t' : Fin q → ℕ)
    (F : MR N) : applyH w t (applyH w t' F) = applyH w (t + t') F := by
  rw [bwLocal750_applyH_eq_apFold, bwLocal750_applyH_eq_apFold, bwLocal750_applyH_eq_apFold,
    bwLocal750_apFold_comp w (List.finRange q) (List.nodup_finRange q)]

private lemma bwLocal750_applyH_single {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (m : Fin q) (F : MR N) :
    applyH w (Pi.single m 1) F = derH (w m) F := by
  rw [bwLocal750_applyH_eq_apFold]
  exact bwLocal750_apFold_single w (List.finRange q) (List.nodup_finRange q) (List.mem_finRange m) F

/-- `derH` (the homogeneous invariant derivation `w₀X₀₀∂_{X₀₁} + ∑ wᵢX_{i1}∂_{X_{i1}}`) is a
derivation with constant coefficients: additive, Leibniz, `ℂ`-linear, kills `1`, and any two
`derH`'s commute; consequently `derH (w k)` shifts `applyH w t` by `e_k`. -/
theorem derH_derivation {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) :
    (∀ (i : Fin q) (F G : MR N), derH (w i) (F * G) = derH (w i) F * G + F * derH (w i) G) ∧
    (∀ (i : Fin q) (F G : MR N), derH (w i) (F + G) = derH (w i) F + derH (w i) G) ∧
    (∀ (i : Fin q) (c : ℂ) (F : MR N), derH (w i) (c • F) = c • derH (w i) F) ∧
    (∀ i : Fin q, derH (w i) 1 = 0) ∧
    (∀ (i j : Fin q) (F : MR N), derH (w i) (derH (w j) F) = derH (w j) (derH (w i) F)) ∧
    (∀ (t : Fin q → ℕ) (k : Fin q) (F : MR N),
      derH (w k) (applyH w t F) = applyH w (t + Pi.single k 1) F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i F G; exact bwLocal750_derH_leibniz (w i) F G
  · intro i F G; exact bwLocal750_derH_add (w i) F G
  · intro i c F; exact bwLocal750_derH_smul (w i) c F
  · intro i; exact bwLocal750_derH_one (w i)
  · intro i j F; exact bwLocal750_derH_comm (w i) (w j) F
  · intro t k F
    rw [← bwLocal750_applyH_single w k (applyH w t F), bwLocal750_applyH_compose, add_comm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ellW_eq_rank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Linear-algebra core of `ellW_eq_rank`.  For a finite family `w` of vectors and a finite
family `L` of linear forms, the codimension of `span w ∩ ⋂ᵢ ker Lᵢ` inside `span w` is the
rank of the matrix `(Lᵢ (w k))`. -/
theorem finrank_span_sub_infi_ker_eq_rank
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (w : ι → V) (L : ι' → V →ₗ[K] K) :
    Module.finrank K (Submodule.span K (Set.range w)) -
        Module.finrank K ((Submodule.span K (Set.range w) ⊓ ⨅ i : ι', LinearMap.ker (L i) :
          Submodule K V)) =
      (Matrix.of (fun (i : ι') (k : ι) => L i (w k))).rank := by
  classical
  set W : Submodule K V := Submodule.span K (Set.range w) with hW
  have hker_pi : LinearMap.ker (LinearMap.pi L) = ⨅ i : ι', LinearMap.ker (L i) :=
    LinearMap.ker_pi L
  have hker_g : LinearMap.ker (LinearMap.pi L ∘ₛₗ W.subtype) =
      Submodule.comap W.subtype (LinearMap.ker (LinearMap.pi L)) := LinearMap.ker_comp _ _
  have hmap : Submodule.map W.subtype (LinearMap.ker (LinearMap.pi L ∘ₛₗ W.subtype)) =
      W ⊓ ⨅ i : ι', LinearMap.ker (L i) := by
    rw [hker_g, Submodule.map_comap_subtype, hker_pi]
  have hfin : Module.finrank K (LinearMap.ker (LinearMap.pi L ∘ₛₗ W.subtype)) =
      Module.finrank K ((W ⊓ ⨅ i : ι', LinearMap.ker (L i) : Submodule K V)) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hran := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi L ∘ₛₗ W.subtype)
  have hsub : Module.finrank K W -
      Module.finrank K ((W ⊓ ⨅ i : ι', LinearMap.ker (L i) : Submodule K V)) =
      Module.finrank K (LinearMap.range (LinearMap.pi L ∘ₛₗ W.subtype)) := by
    rw [← hfin]
    omega
  have hrange : LinearMap.range (LinearMap.pi L ∘ₛₗ W.subtype) =
      Submodule.span K (Set.range (Matrix.of (fun (i : ι') (k : ι) => L i (w k))).col) := by
    have himg : (LinearMap.pi L) '' Set.range w =
        Set.range (Matrix.of (fun (i : ι') (k : ι) => L i (w k))).col := by
      ext z
      constructor
      · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨w k, ⟨k, rfl⟩, rfl⟩
    rw [LinearMap.range_comp, Submodule.range_subtype, hW, Submodule.map_span, himg]
  rw [hsub, hrange]
  exact (Matrix.rank_eq_finrank_span_cols _).symm

/-- Value of `chiFun` on the `j`-th row of `M` (the `castSucc` indices). -/
lemma chiFun_castSucc {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (v : Fin (N + 1) → ℂ) (i : Fin ρ) :
    chiFun M v i.castSucc = ∑ k : Fin N, (M i k : ℂ) * v k.succ := by
  have hi : ((i.castSucc : Fin (ρ + 1)) : ℕ) < ρ := by rw [Fin.val_castSucc]; exact i.isLt
  have hidx : (⟨(i.castSucc : Fin (ρ + 1)), hi⟩ : Fin ρ) = i := Fin.ext rfl
  simp only [chiFun]
  rw [dif_pos hi, hidx]

/-- Value of `chiFun` on the last index (the `G_a`-coordinate). -/
lemma chiFun_last {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (v : Fin (N + 1) → ℂ) :
    chiFun M v (Fin.last ρ) = v 0 := by
  have h : ¬ (((Fin.last ρ : Fin (ρ + 1)) : ℕ) < ρ) := by simp
  simp only [chiFun]
  rw [dif_neg h]

/-- `ℓ = dim W − dim (W ∩ Lie G')` is the rank of the matrix of the linear forms cutting out
`Lie G'`: the `ρ` character rows when `ε = true`, together with the `G_a`-coordinate when
`ε = false`. -/
theorem ellW_eq_rank {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (M : Fin ρ → Fin N → ℤ) :
    (ellW w true M =
        (Matrix.of (fun (j : Fin ρ) (k : Fin q) => ∑ i : Fin N, (M j i : ℂ) * w k i.succ)).rank) ∧
    (ellW w false M =
        (Matrix.of (fun (j : Fin (ρ + 1)) (k : Fin q) => chiFun M (w k) j)).rank) := by
  let L : Fin ρ → (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ := fun j =>
    ∑ i : Fin N, (M j i : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ
  let L' : Fin (ρ + 1) → (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ :=
    Fin.lastCases (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) 0) (fun i => L i)
  have hLval : ∀ (j : Fin ρ) (k : Fin q),
      L j (w k) = ∑ i : Fin N, (M j i : ℂ) * w k i.succ := by
    intro j k
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hcast : ∀ i : Fin ρ, L' i.castSucc = L i := by
    intro i
    simp only [L', Fin.lastCases_castSucc]
  have hlast : L' (Fin.last ρ) =
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) 0 := by
    simp only [L', Fin.lastCases_last]
  have hL'val : ∀ (j : Fin (ρ + 1)) (k : Fin q), L' j (w k) = chiFun M (w k) j := by
    intro j k
    refine Fin.lastCases ?_ ?_ j
    · rw [hlast, chiFun_last]
      simp only [LinearMap.proj_apply]
    · intro i
      rw [hcast i, hLval i k, chiFun_castSucc]
  constructor
  · have hlie : lieSub N ρ true M = ⨅ j : Fin ρ, LinearMap.ker (L j) := by
      simp only [lieSub, ite_true, top_inf_eq, L]
    rw [ellW, hlie, finrank_span_sub_infi_ker_eq_rank w L]
    congr 1
    funext j k
    exact hLval j k
  · have hsplit : (⨅ j : Fin (ρ + 1), LinearMap.ker (L' j)) =
        (⨅ j : Fin ρ, LinearMap.ker (L' j.castSucc)) ⊓ LinearMap.ker (L' (Fin.last ρ)) := by
      ext v
      simp only [Submodule.mem_iInf, Submodule.mem_inf, Fin.forall_fin_succ']
    have hInf : (⨅ j : Fin ρ, LinearMap.ker (L' j.castSucc)) =
        (⨅ j : Fin ρ, LinearMap.ker (L j)) := by
      rw [show (fun j : Fin ρ => LinearMap.ker (L' j.castSucc)) =
          (fun j : Fin ρ => LinearMap.ker (L j)) from funext fun j => by rw [hcast j]]
    have hlie : lieSub N ρ false M = ⨅ j : Fin (ρ + 1), LinearMap.ker (L' j) := by
      rw [hsplit, hInf, hlast]
      simp only [lieSub, L, Bool.false_eq_true, ite_false]
      rw [inf_comm]
    rw [ellW, hlie, finrank_span_sub_infi_ker_eq_rank w L']
    congr 1
    funext j k
    exact hL'val j k

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_weight_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The number of monomials of degree `≤ T` in `ℓ` variables

Multi-indices `β : Fin ℓ → ℕ` with `∑ i, β i ≤ T` index the monomials of degree at most `T`
in `ℓ` indeterminates.  This file proves that there are exactly `C(T + ℓ, ℓ)` of them.

The proof is a stars-and-bars bijection: adding the slack variable `T - ∑ i, β i` exhibits the
set of such `β` as the set of functions `Fin (ℓ+1) → ℕ` summing to `T`, whose cardinality is the
binomial coefficient by `Finset.card_finsuppAntidiag_nat_eq_choose`.
-/

namespace Work.BW

open _root_.Finset

/-- Stars and bars: the number of functions `Fin k → ℕ` with `∑ i, f i = n` is
`(k + n - 1).choose n`.  This is `Finset.card_finsuppAntidiag_nat_eq_choose` transported across
the finite-support equivalence `Finsupp.equivFunOnFinite`. -/
private theorem bwLocal752_card_piAntidiag_univ {k n : ℕ} :
    (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).card = (k + n - 1).choose n := by
  have h1 : (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).card
      = ((Finset.univ : Finset (Fin k)).finsuppAntidiag n).card := by
    refine Finset.card_equiv (Finsupp.equivFunOnFinite.symm) ?_
    intro f
    simp only [Finset.mem_piAntidiag, Finset.mem_finsuppAntidiag,
      Finsupp.coe_equivFunOnFinite_symm, Finset.mem_univ, subset_univ, imp_true_iff, and_true]
  rw [h1, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]

/-- The multi-indices `β : Fin ℓ → ℕ` with `∑ i, β i ≤ T` are in bijection with the functions
`Fin (ℓ+1) → ℕ` summing to `T`: the bijection appends the slack variable `T - ∑ i, β i`
(`Fin.cons`), with inverse given by the tail `Fin.tail`.  The extra constraint
`β i < T + 1` is implied by `∑ i, β i ≤ T`. -/
private theorem bwLocal752_card_piFinset_filter_sum_le (ℓ T : ℕ) :
    ((Fintype.piFinset (fun _ : Fin ℓ => Finset.range (T + 1))).filter
      (fun β : Fin ℓ → ℕ => ∑ i, β i ≤ T)).card
      = (Finset.piAntidiag (Finset.univ : Finset (Fin (ℓ + 1))) T).card := by
  classical
  refine Finset.card_bij' (fun β _ => Fin.cons (T - ∑ i, β i) β) (fun g _ => Fin.tail g)
    ?_ ?_ ?_ ?_
  · -- the appended slack makes the sum equal `T`
    intro β hβ
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    have hβle : ∑ i, β i ≤ T := (Finset.mem_filter.mp hβ).2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · -- a function summing to `T` has tail summing to `≤ T`, with entries `< T + 1`
    intro g hg
    have hg' : ∑ i : Fin (ℓ + 1), g i = T := (Finset.mem_piAntidiag.mp hg).1
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff,
      Fin.tail]
    constructor
    · intro i
      calc g i.succ ≤ ∑ j : Fin (ℓ + 1), g j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i.succ)
        _ = T := hg'
    · have hsplit : (∑ i : Fin (ℓ + 1), g i) = g 0 + ∑ i : Fin ℓ, g i.succ :=
        Fin.sum_univ_succ g
      omega
  · -- `Fin.tail ∘ Fin.cons` is the identity
    intro β hβ
    exact Fin.tail_cons _ _
  · -- `Fin.cons ∘ Fin.tail` is the identity, since the slack is the forgotten first entry
    intro g hg
    have hg' : ∑ i : Fin (ℓ + 1), g i = T := (Finset.mem_piAntidiag.mp hg).1
    have h : T - ∑ i : Fin ℓ, Fin.tail g i = g 0 := by
      have hsplit : (∑ i : Fin (ℓ + 1), g i) = g 0 + ∑ i : Fin ℓ, g i.succ :=
        Fin.sum_univ_succ g
      have htail : (∑ i : Fin ℓ, Fin.tail g i) = ∑ i : Fin ℓ, g i.succ :=
        Finset.sum_congr rfl (fun i _ => by simp only [Fin.tail])
      rw [htail]
      omega
    rw [h, Fin.cons_self_tail]

/-- The monomials of degree `≤ T` in `ℓ` variables: there are `C(T+ℓ,ℓ)` multi-indices
`β : Fin ℓ → ℕ` with `∑ βᵢ ≤ T`. -/
theorem card_weight_le {ℓ T : ℕ} :
    ((Fintype.piFinset (fun _ : Fin ℓ => Finset.range (T + 1))).filter
      (fun β : Fin ℓ → ℕ => ∑ i, β i ≤ T)).card = (T + ℓ).choose ℓ := by
  rw [bwLocal752_card_piFinset_filter_sum_le ℓ T, bwLocal752_card_piAntidiag_univ (k := ℓ + 1) (n := T)]
  have h : ℓ + 1 + T - 1 = T + ℓ := by omega
  rw [h]
  exact Nat.choose_symm_add

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyL_compose -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Recursion for `applyL` at index `0`: peeling off the first index of `Fin (m+1)`. -/
lemma applyL_succ {R : Type*} {m : ℕ} (Λ : Fin (m + 1) → R → R) (α : Fin (m + 1) → ℕ)
    (x : R) :
    applyL Λ α x =
      (Λ 0)^[α 0] (applyL (fun j : Fin m => Λ j.succ) (fun j : Fin m => α j.succ) x) := by
  simp only [applyL, List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- A function `f` commuting with every `Λ j` for `j ∈ l` commutes with the `foldr`-composition
of the iterates `(Λ j)^[α j]` over `l`. -/
lemma foldr_commute {R : Type*} {ℓ : ℕ} (Λ : Fin ℓ → R → R) (α : Fin ℓ → ℕ)
    (f : R → R) (hf : ∀ j : Fin ℓ, Function.Commute f (Λ j))
    (l : List (Fin ℓ)) (x : R) :
    f ((l.foldr (fun j q => (Λ j)^[α j] q)) x) =
      (l.foldr (fun j q => (Λ j)^[α j] q)) (f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j t ih =>
      simp only [List.foldr_cons]
      have h := (hf j).iterate_right (α j) (List.foldr (fun j q => (Λ j)^[α j] q) x t)
      rw [ih x] at h
      exact h

/-- Folding over a `Nodup` list whose exponents are `1` at `i` and `0` elsewhere picks out the
single operator `Λ i`. -/
lemma foldr_single_exp {R : Type*} {ι : Type*} [DecidableEq ι] (Λ : ι → R → R) (i : ι)
    (l : List ι) (hnd : l.Nodup) (x : R) :
    (l.foldr (fun j q => (Λ j)^[(Pi.single i 1 : ι → ℕ) j] q) x) =
      if i ∈ l then Λ i x else x := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha, hnd_t⟩ := hnd
      rw [List.foldr_cons]
      by_cases h : a = i
      · subst h
        rw [Pi.single_eq_same, Function.iterate_one]
        rw [ih hnd_t x]
        simp [ha]
      · have h' : ¬i = a := fun hh => h hh.symm
        rw [Pi.single_eq_of_ne h, Function.iterate_zero]
        rw [ih hnd_t x]
        simp [h']

/-- `applyL` is additive in the multi-index: `Λ^{α+β} = Λ^α ∘ Λ^β`. -/
lemma applyL_add {R : Type*} [CommRing R] (ℓ : ℕ) (Λ : Fin ℓ → R → R)
    (hcomm : ∀ (i j : Fin ℓ) (x : R), Λ i (Λ j x) = Λ j (Λ i x)) (α β : Fin ℓ → ℕ) (x : R) :
    applyL Λ (α + β) x = applyL Λ α (applyL Λ β x) := by
  induction ℓ with
  | zero => simp [applyL]
  | succ m ih =>
      rw [applyL_succ Λ (α + β) x, applyL_succ Λ α (applyL Λ β x), applyL_succ Λ β x]
      rw [Pi.add_apply,
        show (fun j : Fin m => (α + β) j.succ) =
            (fun j : Fin m => α j.succ) + (fun j : Fin m => β j.succ)
          from by funext j; simp [Pi.add_apply]]
      rw [ih (fun j : Fin m => Λ j.succ) (fun i j x => hcomm i.succ j.succ x)
            (fun j => α j.succ) (fun j => β j.succ)]
      rw [Function.iterate_add_apply]
      congr 1
      have hcomm2 : Function.Commute ((Λ 0)^[β 0])
          (applyL (fun j : Fin m => Λ j.succ) (fun j => α j.succ)) := by
        intro y
        simp only [applyL]
        exact foldr_commute (fun j : Fin m => Λ j.succ) (fun j => α j.succ) ((Λ 0)^[β 0])
          (fun j => Function.Commute.iterate_left (hcomm 0 j.succ) (β 0)) (List.finRange m) y
      exact hcomm2 _

/-- The multi-index `Pi.single i 1` selects the single operator `Λ i`. -/
lemma applyL_single {R : Type*} {ℓ : ℕ} (Λ : Fin ℓ → R → R) (i : Fin ℓ) (x : R) :
    applyL Λ (Pi.single i 1) x = Λ i x := by
  unfold applyL
  rw [foldr_single_exp Λ i (List.finRange ℓ) (List.nodup_finRange ℓ) x]
  simp [List.mem_finRange]

/-- `applyL Λ α` is the composition `Λ 0^{α 0} ∘ Λ 1^{α 1} ∘ ⋯`; for pairwise commuting
operators the composition is additive in `α`, the single-index case is `Λ i`, and multiplying
`applyL Λ α` on the left by `Λ i` raises `α i` by one. -/
theorem applyL_compose {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hcomm : ∀ (i j : Fin ℓ) (x : R), Λ i (Λ j x) = Λ j (Λ i x)) :
    (∀ (α β : Fin ℓ → ℕ) (x : R), applyL Λ (α + β) x = applyL Λ α (applyL Λ β x)) ∧
    (∀ (i : Fin ℓ) (x : R), applyL Λ (Pi.single i 1) x = Λ i x) ∧
    (∀ (α : Fin ℓ → ℕ) (i : Fin ℓ) (x : R),
      applyL Λ (α + Pi.single i 1) x = Λ i (applyL Λ α x)) ∧
    (∀ (α : Fin ℓ → ℕ) (i : Fin ℓ) (x : R),
      applyL Λ (α + Pi.single i 1) x = applyL Λ α (Λ i x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β x
    exact applyL_add ℓ Λ hcomm α β x
  · intro i x
    exact applyL_single Λ i x
  · intro α i x
    rw [add_comm α (Pi.single i 1)]
    rw [applyL_add ℓ Λ hcomm (Pi.single i 1) α x]
    rw [applyL_single Λ i (applyL Λ α x)]
  · intro α i x
    rw [applyL_add ℓ Λ hcomm α (Pi.single i 1) x]
    rw [applyL_single Λ i x]

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyL_pow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

namespace Work.BW

/-- One derivation lowers the power of an ideal by one: `Λ (𝔓^(m+1)) ⊆ 𝔓^m`.
Each Leibniz term in an `(m+1)`-fold product leaves `m` factors inside `𝔓`. -/
private lemma bwLocal754_leibniz_pow {R : Type*} [CommRing R] (Λ : R → R)
    (hadd : ∀ x y, Λ (x + y) = Λ x + Λ y) (hleib : ∀ x y, Λ (x * y) = Λ x * y + x * Λ y)
    (I : Ideal R) : ∀ m x, x ∈ I ^ (m + 1) → Λ x ∈ I ^ m := by
  intro m
  induction m with
  | zero =>
      intro x hx
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ m ih =>
    intro x hx
    show Λ x ∈ I ^ (m + 1)
    have hx' : x ∈ I ^ (m + 1) * I := by
      have h : I ^ (m + 1) * I = I ^ (m + 1 + 1) := (pow_succ I (m + 1)).symm
      rw [h]
      exact hx
    exact Submodule.mul_induction_on (R := R) (A := R) (M := I ^ (m + 1)) (N := I)
      (C := fun x => Λ x ∈ I ^ (m + 1)) hx'
      (fun a ha b hb => by
        rw [hleib]
        apply Ideal.add_mem
        · rw [pow_succ]
          exact Submodule.mul_mem_mul (ih a ha) hb
        · exact Ideal.mul_mem_right (Λ b) (I ^ (m + 1)) ha)
      (fun x y hx hy => by rw [hadd]; exact Ideal.add_mem _ hx hy)

/-- Iterating a derivation `a` times lowers the power by `a` (with truncated subtraction,
so the statement is vacuous once the power is exhausted). -/
private lemma bwLocal754_iterate_mem {R : Type*} [CommRing R] (Λ : R → R)
    (hadd : ∀ x y, Λ (x + y) = Λ x + Λ y) (hleib : ∀ x y, Λ (x * y) = Λ x * y + x * Λ y)
    (I : Ideal R) : ∀ (a m : ℕ) (x : R), x ∈ I ^ m → (Λ^[a]) x ∈ I ^ (m - a) := by
  intro a
  induction a with
  | zero => intro m x hx; simpa using hx
  | succ a ih =>
    intro m x hx
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    | succ m' =>
        have h1 : (Λ^[a]) (Λ x) ∈ I ^ (m' - a) :=
          ih m' (Λ x) (bwLocal754_leibniz_pow Λ hadd hleib I m' x hx)
        have he : Nat.succ m' - Nat.succ a = m' - a := by omega
        rwa [he]

/-- A left fold of iterated derivations over a list of indices lowers the power of `I`
by the total weight `∑_{i ∈ s} α i`. -/
private lemma bwLocal754_foldr_mem {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (I : Ideal R) (α : Fin ℓ → ℕ) :
    ∀ (s : List (Fin ℓ)) (m : ℕ) (x : R), x ∈ I ^ m →
      s.foldr (fun i q => (Λ i)^[α i] q) x ∈ I ^ (m - (s.map α).sum) := by
  intro s
  induction s with
  | nil => intro m x hx; simpa using hx
  | cons i t ih =>
      intro m x hx
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      have h1 : t.foldr (fun i q => (Λ i)^[α i] q) x ∈ I ^ (m - (t.map α).sum) := ih m x hx
      have h2 := bwLocal754_iterate_mem (Λ i) (hadd i) (hleib i) I (α i) (m - (t.map α).sum)
        (t.foldr (fun i q => (Λ i)^[α i] q) x) h1
      have he : m - (α i + (t.map α).sum) = (m - (t.map α).sum) - α i := by omega
      rwa [he]

/-- The weight of `List.finRange ℓ` is the corresponding `Finset` sum. -/
private lemma bwLocal754_finRange_sum (ℓ : ℕ) (α : Fin ℓ → ℕ) :
    ((List.finRange ℓ).map α).sum = ∑ i, α i := by
  have := List.sum_toFinset (f := α) (l := List.finRange ℓ) (List.nodup_finRange ℓ)
  rw [List.toFinset_finRange] at this
  exact this.symm

/-- A composition of `k = ∑ αᵢ` derivations maps the `m`-th power of an ideal into the
`(m-k)`-th power: each Leibniz term leaves an undifferentiated factor. -/
theorem applyL_pow_le {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (𝔓 : Ideal R) {m : ℕ} (α : Fin ℓ → ℕ) (hα : ∑ i, α i ≤ m) :
    ∀ x ∈ 𝔓 ^ m, applyL Λ α x ∈ 𝔓 ^ (m - ∑ i, α i) := by
  intro x hx
  have h := bwLocal754_foldr_mem Λ hadd hleib 𝔓 α (List.finRange ℓ) m x hx
  have hsum : ((List.finRange ℓ).map α).sum = ∑ i, α i := bwLocal754_finRange_sum ℓ α
  change (List.finRange ℓ).foldr (fun i q => (Λ i)^[α i] q) x ∈ 𝔓 ^ (m - ∑ i, α i)
  rw [hsum] at h
  exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_minor -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A matrix of rank `ℓ` has an invertible `ℓ × ℓ` minor, exhibited as a pair of embeddings of
`Fin ℓ` into the row and column index sets. -/
theorem exists_minor {𝕜 : Type*} [Field 𝕜] {n q ℓ : ℕ} (A : Matrix (Fin n) (Fin q) 𝕜)
    (h : A.rank = ℓ) :
    ∃ (Ji : Fin ℓ ↪ Fin n) (Ki : Fin ℓ ↪ Fin q), (A.submatrix Ji Ki).det ≠ 0 := by
  classical
  -- The rank of `A` is the dimension of the span of its rows.
  have hspan : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range A.row)) = ℓ := by
    rw [← Matrix.rank_eq_finrank_span_row A, h]
  -- Extract `ℓ` linearly independent rows.
  obtain ⟨I, hIcard, hIind⟩ := exists_finset_card_finrank_linearIndepOn (v := A.row) hspan
  -- The corresponding rows of the row-selected submatrix are linearly independent.
  have hli : LinearIndependent 𝕜 (A.row ∘ (I.orderEmbOfFin hIcard : Fin ℓ → Fin n)) := by
    have hmain : LinearIndependent 𝕜
        ((fun x : ↥I => A.row (x : Fin n)) ∘ (I.orderIsoOfFin hIcard : Fin ℓ → ↥I)) :=
      hIind.comp (I.orderIsoOfFin hIcard) (I.orderIsoOfFin hIcard).injective
    have key : (A.row ∘ (I.orderEmbOfFin hIcard : Fin ℓ → Fin n))
        = ((fun x : ↥I => A.row (x : Fin n)) ∘ (I.orderIsoOfFin hIcard : Fin ℓ → ↥I)) := by
      funext i
      exact congrArg A.row (Finset.coe_orderIsoOfFin_apply I hIcard i).symm
    rw [key]
    exact hmain
  have hrows : LinearIndependent 𝕜 (A.submatrix (I.orderEmbOfFin hIcard) id).row := by
    have hrow : (A.submatrix (I.orderEmbOfFin hIcard) id).row
        = A.row ∘ (I.orderEmbOfFin hIcard : Fin ℓ → Fin n) := rfl
    rw [hrow]
    exact hli
  -- Now find `ℓ` columns of this `ℓ × q` matrix giving a nonvanishing minor.
  obtain ⟨J, hJcard, hJdet⟩ :=
    exists_det_submatrix_ne_zero (A.submatrix (I.orderEmbOfFin hIcard) id) hrows
  refine ⟨(I.orderEmbOfFin hIcard).toEmbedding, (J.orderEmbOfFin hJcard).toEmbedding, ?_⟩
  have hsub : (A.submatrix (I.orderEmbOfFin hIcard) id).submatrix id (J.orderEmbOfFin hJcard)
      = A.submatrix (I.orderEmbOfFin hIcard) (J.orderEmbOfFin hJcard) := by
    ext i j
    rfl
  rwa [hsub] at hJdet

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyL_mem_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `ℂ`-span of the `applyH w t x` with `∑ k, t k ≤ n`. -/
private noncomputable abbrev bwLocal756_spanH {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (x : MR N) (n : ℕ) : Submodule ℂ (MR N) :=
  Submodule.span ℂ {y : MR N | ∃ t : Fin q → ℕ, (∑ k, t k ≤ n) ∧ y = applyH w t x}

/-- Additivity of `derH w` in the polynomial argument. -/
private lemma bwLocal756_bw_derH_add {N : ℕ} (w : Fin (N + 1) → ℂ) (F G : MR N) :
    derH w (F + G) = derH w F + derH w G :=
  (derH_derivation (N := N) (q := 1) (fun _ : Fin 1 => w)).2.1 0 F G

/-- `ℂ`-homogeneity of `derH w` in the polynomial argument. -/
private lemma bwLocal756_bw_derH_smul {N : ℕ} (w : Fin (N + 1) → ℂ) (a : ℂ) (F : MR N) :
    derH w (a • F) = a • derH w F :=
  (derH_derivation (N := N) (q := 1) (fun _ : Fin 1 => w)).2.2.1 0 a F

/-- `derH w 0 = 0`. -/
private lemma bwLocal756_bw_derH_zero {N : ℕ} (w : Fin (N + 1) → ℂ) : derH w 0 = 0 := by
  simp [derH]

/-- `derH w` commutes with finite sums. -/
private lemma bwLocal756_bw_derH_sum {N : ℕ} (w : Fin (N + 1) → ℂ) {ι : Type*} (s : Finset ι)
    (f : ι → MR N) : derH w (∑ i ∈ s, f i) = ∑ i ∈ s, derH w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact bwLocal756_bw_derH_zero w
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, bwLocal756_bw_derH_add, ih]

/-- Additivity of the constant-coefficient operator `opOf w c i`. -/
private lemma bwLocal756_bw_opOf_add {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) (F G : MR N) : opOf w c i (F + G) = opOf w c i F + opOf w c i G := by
  unfold opOf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [bwLocal756_bw_derH_add, smul_add]

/-- `ℂ`-homogeneity of the constant-coefficient operator `opOf w c i`. -/
private lemma bwLocal756_bw_opOf_smul {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) (a : ℂ) (F : MR N) : opOf w c i (a • F) = a • opOf w c i F := by
  unfold opOf
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [bwLocal756_bw_derH_smul, smul_comm]

/-- `opOf w c i 0 = 0`. -/
private lemma bwLocal756_bw_opOf_zero {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) : opOf w c i 0 = 0 := by
  unfold opOf
  simp [bwLocal756_bw_derH_zero]

/-- `opOf` applied to `applyH w t F`, for the re-indexed family `a ↦ w (K a)`:
Leibniz along the individual derivations `derH (w (K a))`. -/
private lemma bwLocal756_bw_opOf_applyH {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin ℓ → ℂ)
    (K : Fin ℓ → Fin q) (i : Fin ℓ) (t : Fin q → ℕ) (F : MR N) :
    opOf (fun a : Fin ℓ => w (K a)) c i (applyH w t F)
      = ∑ a : Fin ℓ, c i a • applyH w (t + Pi.single (K a) 1) F := by
  unfold opOf
  exact Finset.sum_congr rfl fun a _ => by
    rw [(derH_derivation (N := N) (q := q) w).2.2.2.2.2 t (K a) F]

/-- Two constant-coefficient operators `opOf` (built from the same re-indexed family of
derivations) commute. -/
private lemma bwLocal756_bw_opOf_comm {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (K : Fin ℓ → Fin q)
    (c : Fin ℓ → Fin ℓ → ℂ) (i j : Fin ℓ) (y : MR N) :
    opOf (fun a : Fin ℓ => w (K a)) c i (opOf (fun a : Fin ℓ => w (K a)) c j y)
      = opOf (fun a : Fin ℓ => w (K a)) c j (opOf (fun a : Fin ℓ => w (K a)) c i y) := by
  simp only [opOf, bwLocal756_bw_derH_sum, bwLocal756_bw_derH_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [(derH_derivation (N := N) (q := q) w).2.2.2.2.1 (K a) (K b) y]
  module

/-- The total weight of `t + e_k` is `∑ t + 1`. -/
private lemma bwLocal756_bw_sum_add_single {q : ℕ} (t : Fin q → ℕ) (k : Fin q) :
    ∑ i, (t + (Pi.single k (1 : ℕ) : Fin q → ℕ)) i = ∑ i, t i + 1 := by
  have hsingle : (∑ i, (Pi.single k (1 : ℕ) : Fin q → ℕ) i) = 1 := by
    have hstep : ∀ b : Fin q, b ≠ k → (Pi.single k (1 : ℕ) : Fin q → ℕ) b = 0 :=
      fun b hb => Pi.single_eq_of_ne (M := fun _ : Fin q => ℕ) hb (1 : ℕ)
    calc (∑ i, (Pi.single k (1 : ℕ) : Fin q → ℕ) i)
        = (Pi.single k (1 : ℕ) : Fin q → ℕ) k := Fintype.sum_eq_single k hstep
      _ = 1 := Pi.single_eq_same (M := fun _ : Fin q => ℕ) k 1
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, hsingle]

/-- The operator `Λ i = opOf (fun a => w (K a)) c i` maps the span of the `applyH w t x`,
`∑ t ≤ n`, into the span of the `applyH w t x`, `∑ t ≤ n + 1`. -/
private lemma bwLocal756_bw_opOf_mem_spanH {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ)
    (c : Fin ℓ → Fin ℓ → ℂ) (K : Fin ℓ → Fin q) (i : Fin ℓ) (x : MR N) (n : ℕ) {y : MR N}
    (hy : y ∈ bwLocal756_spanH w x n) :
    opOf (fun a : Fin ℓ => w (K a)) c i y ∈ bwLocal756_spanH w x (n + 1) := by
  refine Submodule.span_induction
    (p := fun z _ => opOf (fun a : Fin ℓ => w (K a)) c i z ∈ bwLocal756_spanH w x (n + 1))
    ?_ ?_ ?_ ?_ hy
  · rintro z ⟨t, ht, rfl⟩
    rw [bwLocal756_bw_opOf_applyH]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨t + Pi.single (K a) 1, ?_, rfl⟩
    rw [bwLocal756_bw_sum_add_single]
    omega
  · rw [bwLocal756_bw_opOf_zero]; exact Submodule.zero_mem _
  · intro u v hu hv hpu hpv
    rw [bwLocal756_bw_opOf_add]; exact Submodule.add_mem _ hpu hpv
  · intro a u hu hpu
    rw [bwLocal756_bw_opOf_smul]; exact Submodule.smul_mem _ _ hpu

/-- A composition `applyL Λ α` of the constant-coefficient derivations
`Λ i = ∑ a, c i a • derH (w (K a))` maps `x` into the `ℂ`-span of the `applyH w t x` with
`∑ t ≤ ∑ α`.  Proof: induction on `∑ α`; if `α ≠ 0` pick `i` with `α i ≠ 0`, write
`α = α' + Pi.single i 1` with `α' := Function.update α i (α i - 1)` (so `∑ α' = ∑ α - 1`), use
`(applyL_compose _ hcomm).2.2.1` to peel `Λ i`, the induction hypothesis for `α'`, and the fact
that `Λ i = opOf (fun a => w (K a)) c i` maps `applyH w t y` (with `∑ t ≤ n-1`) to
`∑ a, c i a • applyH w (t + Pi.single (K a) 1) y` (Leibniz along `derH`), each summand having
`∑ (t + e) = ∑ t + 1 ≤ n`. -/
theorem applyL_mem_span {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin ℓ → ℂ)
    (K : Fin ℓ → Fin q) (x : MR N) (α : Fin ℓ → ℕ) :
    applyL (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) α x ∈
      Submodule.span ℂ
        {y : MR N | ∃ t : Fin q → ℕ, (∑ k, t k ≤ ∑ i, α i) ∧ y = applyH w t x} := by
  have hcomm : ∀ (i j : Fin ℓ) (y : MR N),
      opOf (fun a : Fin ℓ => w (K a)) c i (opOf (fun a : Fin ℓ => w (K a)) c j y)
        = opOf (fun a : Fin ℓ => w (K a)) c j (opOf (fun a : Fin ℓ => w (K a)) c i y) :=
    fun i j y => bwLocal756_bw_opOf_comm w K c i j y
  suffices hmain : ∀ n : ℕ, ∀ α : Fin ℓ → ℕ, (∑ i, α i) = n → ∀ x : MR N,
      applyL (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) α x ∈ bwLocal756_spanH w x n by
    exact hmain _ α rfl x
  intro n
  induction n with
  | zero =>
    intro α hα x
    have hα0 : α = 0 := by
      funext j
      simp only [Pi.zero_apply]
      have h1 : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
      omega
    rw [hα0]
    refine Submodule.subset_span ⟨0, ?_, ?_⟩
    · simp
    · simp [applyL, applyH]
  | succ n ih =>
    intro α hα x
    have hpos : 0 < ∑ j, α j := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hi1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr hi
    have hpt : ∀ j, Function.update α i (α i - 1) j + (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) j = α j := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Pi.single_eq_same (M := fun _ : Fin ℓ => ℕ)]
        omega
      · rw [Function.update_of_ne hj,
          Pi.single_eq_of_ne (M := fun _ : Fin ℓ => ℕ) hj (1 : ℕ), add_zero]
    obtain ⟨α', hα'add, hα'sum⟩ :
        ∃ α' : Fin ℓ → ℕ, α' + Pi.single i 1 = α ∧ (∑ j, α' j) = n := by
      refine ⟨Function.update α i (α i - 1), ?_, ?_⟩
      · funext j; simpa only [Pi.add_apply] using hpt j
      · have hsingle : (∑ j, (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) j) = 1 := by
          have hstep : ∀ b : Fin ℓ, b ≠ i → (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) b = 0 :=
            fun b hb => Pi.single_eq_of_ne (M := fun _ : Fin ℓ => ℕ) hb (1 : ℕ)
          calc (∑ j, (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) j)
              = (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) i := Fintype.sum_eq_single i hstep
            _ = 1 := Pi.single_eq_same (M := fun _ : Fin ℓ => ℕ) i 1
        have h2 : (∑ j, Function.update α i (α i - 1) j) +
            (∑ j, (Pi.single i (1 : ℕ) : Fin ℓ → ℕ) j) = ∑ j, α j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hpt j
        have h1 : (∑ j, Function.update α i (α i - 1) j) + 1 = ∑ j, α j := by
          rwa [hsingle] at h2
        omega
    rw [← hα'add,
      (applyL_compose (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) hcomm).2.2.1
        α' i x]
    have hmem' : applyL (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) α' x ∈
        bwLocal756_spanH w x n := ih α' hα'sum x
    exact bwLocal756_bw_opOf_mem_spanH w c K i x n hmem'

end Work.BW

end

/- SOURCE: Submission.Work.BW.coheight_ge_of_indep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open _root_.Finset

/-! ### Auxiliary lemmas

We collect here the elementary ingredients of the argument: monomials in powers of an ideal,
the coefficients of an element of a finitely generated ideal, a telescoping lemma for chains
of `Order.coheight` bounds, and the stars-and-bars count of monomials of degree `≤ T`.
-/

/-- A monomial `∏ i, u i ^ (β i)` of degree `∑ i, β i` in elements of an ideal `𝔓` lies in the
corresponding power `𝔓 ^ (∑ i, β i)`. -/
lemma monoPow_mem_pow {R : Type*} [CommRing R] {ℓ : ℕ} {u : Fin ℓ → R} {𝔓 : Ideal R}
    (hu : ∀ i, u i ∈ 𝔓) (β : Fin ℓ → ℕ) : monoPow u β ∈ 𝔓 ^ (∑ i, β i) := by
  have key : ∀ s : Finset (Fin ℓ), (∏ i ∈ s, u i ^ β i) ∈ 𝔓 ^ (∑ i ∈ s, β i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Ideal.IsTwoSided.pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hu a) (β a)) ih
  simpa [monoPow] using key Finset.univ

/-- Every element of the ideal spanned by the image of a finite set `P` under `f` is a finite
`R`-linear combination of the values of `f` on `P`, indexed by `P` itself. -/
lemma exists_coeff_of_mem_span_image {R : Type*} [CommRing R] {ι : Type*} (P : Finset ι)
    (f : ι → R) {x : R} (hx : x ∈ Ideal.span (f '' (P : Set ι))) :
    ∃ c : ι → R, x = ∑ i ∈ P, c i * f i := by
  classical
  induction P using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    rw [Finset.sum_empty]
    have hle : Ideal.span (f '' (↑(∅ : Finset ι) : Set ι)) ≤ ⊥ := by
      rw [Finset.coe_empty, Set.image_empty]
      simp
    have hx0 : x ∈ (⊥ : Ideal R) := hle hx
    simpa using hx0
  | insert a P ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq] at hx
    have hle : Ideal.span (insert (f a) (f '' (↑P : Set ι)))
        ≤ Ideal.span {f a} ⊔ Ideal.span (f '' (↑P : Set ι)) := by
      refine Ideal.span_le.mpr ?_
      intro y hy
      rw [Set.mem_insert_iff] at hy
      rcases hy with hy | hy
      · rw [hy]
        exact Submodule.mem_sup_left (Ideal.subset_span (by simp))
      · exact Submodule.mem_sup_right (Ideal.subset_span hy)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hle hx)
    obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton' (x := y) (y := f a)).mp hy
    obtain ⟨c, hc⟩ := ih hz
    refine ⟨fun i => if i = a then w else c i, ?_⟩
    have hval : (fun i => if i = a then w else c i) a * f a = w * f a := by simp
    have hsumP : (∑ i ∈ P, (fun i => if i = a then w else c i) i * f i)
        = ∑ i ∈ P, c i * f i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp [hne]
    rw [Finset.sum_insert ha, hval, hsumP, ← hc, hw]
    exact hyz.symm

/-- Telescoping a chain of coheight bounds: if `coheight (F τ) + N τ ≤ coheight (F (τ+1))` for
every `τ ≤ T`, then `coheight (F 0) + ∑_{τ ≤ T} N τ ≤ coheight (F (T+1))`. -/
lemma coheight_chain_range {α : Type*} [Preorder α] (F : ℕ → α) (N : ℕ → ℕ) (T : ℕ)
    (h : ∀ τ, τ ≤ T → Order.coheight (F τ) + (N τ : ℕ∞) ≤ Order.coheight (F (τ + 1))) :
    Order.coheight (F 0) + (((∑ τ ∈ Finset.range (T + 1), N τ) : ℕ) : ℕ∞) ≤
      Order.coheight (F (T + 1)) := by
  induction T with
  | zero => simpa [Finset.sum_range_one] using h 0 le_rfl
  | succ T ih =>
    have hih := ih (fun τ hτ => h τ (le_trans hτ (by omega : T ≤ T + 1)))
    have hlast := h (T + 1) le_rfl
    rw [Finset.sum_range_succ, Nat.cast_add, ← add_assoc]
    exact le_trans (add_le_add hih le_rfl) hlast

/-- `weightFinset ℓ τ` is the degree-`τ` fibre of the set of multi-indices of degree `≤ T`. -/
private lemma bwLocal757_weightFinset_eq_filter_aux {ℓ T τ : ℕ} (hτ : τ ≤ T) :
    weightFinset ℓ τ =
      ((Fintype.piFinset (fun _ : Fin ℓ => Finset.range (T + 1))).filter
        (fun β : Fin ℓ → ℕ => ∑ i, β i ≤ T)).filter (fun β : Fin ℓ → ℕ => ∑ i, β i = τ) := by
  ext β
  simp only [weightFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i => by have := h1 i; omega, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i => ?_, h3⟩
    have hle : β i ≤ ∑ j, β j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- The multi-indices of degree exactly `τ` (`τ ≤ T`) partition those of degree `≤ T`, so the
sum of their cardinalities is the binomial coefficient `C(T+ℓ, ℓ)`. -/
theorem sum_weightFinset_card {ℓ T : ℕ} :
    (∑ τ ∈ Finset.range (T + 1), (weightFinset ℓ τ).card) = (T + ℓ).choose ℓ := by
  classical
  rw [← card_weight_le (ℓ := ℓ) (T := T)]
  have hmaps : Set.MapsTo (fun β : Fin ℓ → ℕ => ∑ i, β i)
      (↑((Fintype.piFinset (fun _ : Fin ℓ => Finset.range (T + 1))).filter
        (fun β : Fin ℓ → ℕ => ∑ i, β i ≤ T)) : Set (Fin ℓ → ℕ))
      (↑(Finset.range (T + 1))) := by
    intro β hβ
    have hle : ∑ i, β i ≤ T := (Finset.mem_filter.mp hβ).2
    have hmem : ∑ i, β i ∈ Finset.range (T + 1) := by
      rw [Finset.mem_range]
      omega
    simpa using hmem
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  have hτT : τ ≤ T := by
    have := Finset.mem_range.mp hτ
    omega
  rw [← bwLocal757_weightFinset_eq_filter_aux (T := T) hτT]

/-! ### The chain of ideals

`cohF J u τ = J + (monoPow u β : |β| ≥ τ)` is the chain along which the independence hypothesis
gives successive coincrements of the coheight.  `cohG A u P = A + (monoPow u β : β ∈ P)` is the
intermediate ideal obtained by adjoining the monomials of a finite set `P` one at a time. -/

/-- The ideal `F_τ = J + (monoPow u β : ∑ βᵢ ≥ τ)`. -/
noncomputable def cohF {R : Type*} [CommRing R] {ℓ : ℕ} (J : Ideal R) (u : Fin ℓ → R) (τ : ℕ) :
    Ideal R :=
  J ⊔ Ideal.span ((fun β : Fin ℓ → ℕ => monoPow u β) '' {β : Fin ℓ → ℕ | τ ≤ ∑ i, β i})

/-- `cohG A u P = A + (monoPow u β : β ∈ P)`. -/
noncomputable def cohG {R : Type*} [CommRing R] {ℓ : ℕ} (A : Ideal R) (u : Fin ℓ → R)
    (P : Finset (Fin ℓ → ℕ)) : Ideal R :=
  A ⊔ Ideal.span ((fun β : Fin ℓ → ℕ => monoPow u β) '' (P : Set (Fin ℓ → ℕ)))

lemma le_cohF {R : Type*} [CommRing R] {ℓ : ℕ} (J : Ideal R) (u : Fin ℓ → R) (τ : ℕ) :
    J ≤ cohF J u τ := le_sup_left

lemma cohF_anti {R : Type*} [CommRing R] {ℓ : ℕ} (J : Ideal R) (u : Fin ℓ → R) {τ σ : ℕ}
    (h : τ ≤ σ) : cohF J u σ ≤ cohF J u τ :=
  sup_le_sup_left (Ideal.span_mono (Set.image_mono (fun _ hβ => le_trans h hβ))) J

lemma cohF_le_add_pow {R : Type*} [CommRing R] {ℓ : ℕ} (J 𝔓 : Ideal R) (u : Fin ℓ → R)
    (hu : ∀ i, u i ∈ 𝔓) (τ : ℕ) : cohF J u τ ≤ J + 𝔓 ^ τ := by
  rw [Ideal.add_eq_sup]
  refine sup_le le_sup_left ?_
  refine Ideal.span_le.mpr ?_
  rintro x ⟨β, hβ, rfl⟩
  exact Submodule.mem_sup_right (Ideal.pow_le_pow_right hβ (monoPow_mem_pow hu β))

lemma cohF_zero {R : Type*} [CommRing R] {ℓ : ℕ} (J : Ideal R) (u : Fin ℓ → R) :
    cohF J u 0 = ⊤ := by
  have hmem : (1 : R) ∈
      Ideal.span ((fun β : Fin ℓ → ℕ => monoPow u β) '' {β : Fin ℓ → ℕ | 0 ≤ ∑ i, β i}) :=
    Ideal.subset_span ⟨0, by simp, by simp [monoPow]⟩
  have hsp : Ideal.span ((fun β : Fin ℓ → ℕ => monoPow u β) ''
      {β : Fin ℓ → ℕ | 0 ≤ ∑ i, β i}) = ⊤ := (Ideal.eq_top_iff_one _).mpr hmem
  rw [cohF, hsp, sup_top_eq]

lemma cohG_insert {R : Type*} [CommRing R] {ℓ : ℕ} {A : Ideal R} {u : Fin ℓ → R}
    {P : Finset (Fin ℓ → ℕ)} {a : Fin ℓ → ℕ} (_ha : a ∉ P) :
    cohG A u (insert a P) = cohG A u P ⊔ Ideal.span {monoPow u a} := by
  simp only [cohG, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
  ac_rfl

/-! ### The main theorem -/

/-- The chain behind Wüstholz's multiplicity estimate. Let `J ≤ 𝔓` be ideals, `u₁,…,u_ℓ ∈ 𝔓`
and suppose that modulo `J + 𝔓^{τ+1}` the degree-`τ` monomials in the `uᵢ` are independent over
`R` in the following sense: if `∑_{|β|=τ} C β · u^β ∈ J + 𝔓^{τ+1}` then `C α ∈ 𝔓` for every `α`
of degree `τ` (`τ ≤ T`). Then `J` has coheight at least the number `C(T+ℓ,ℓ)` of monomials of
degree `≤ T`.

Proof sketch. Put `F_τ := J + Ideal.span (monoPow u β : |β| ≥ τ)` for `τ = 1..T+1`, so
`F_{T+1} ⊆ … ⊆ F_1 ≤ 𝔓 < ⊤` and `J ≤ F_{T+1} ≤ F_1`.
* Strictness. For `P ⊆ weightFinset ℓ τ`, the ideal `G(P) := F_{τ+1} + Ideal.span (monoPow u β : β ∈ P)`
satisfies `G(P) < G(P ∪ {β})` for `β ∈ weightFinset ℓ τ \ P`: the supports of the two ideals
differ by `monoPow u β`, and if `monoPow u β ∈ G(P)` then writing that membership as
`monoPow u β - ∑_{γ∈P} c γ * monoPow u γ = f ∈ F_{τ+1} ⊆ J + 𝔓^{τ+1}` exhibits the left side as
`∑_{|α|=τ} C α * monoPow u α` with `C β = 1`, so the hypothesis gives `1 ∈ 𝔓`, contradiction.
(Similarly `G(weightFinset ℓ 0) = ⊤` at `τ = 0`, using `F_1 ≤ 𝔓 < ⊤`.)
* Finset induction over `P` using `Order.coheight_add_one_le` (a strict inclusion of ideals
gives `coheight y + 1 ≤ coheight x`) yields, at `P = ∅`,
`coheight F_{τ+1} ≥ coheight F_τ + #(weightFinset ℓ τ)` for every `τ ≤ T`, and the `τ = 0` case
gives `coheight ⊤ + 1 ≤ coheight F_1`, i.e. `1 ≤ coheight F_1`.
* Chaining these `T+1` inequalities from `F_{T+1}` up to `F_1` and using
`∑_{τ ≤ T} #(weightFinset ℓ τ) = (T+ℓ).choose ℓ` (`card_weight_le`, counting the multi-indices of
degree `≤ T`) and `coheight F_1 ≤ coheight J` (from `J ≤ F_1`) gives the claim. -/
theorem coheight_ge_of_indep {R : Type*} [CommRing R] {ℓ T : ℕ} (J 𝔓 : Ideal R) (u : Fin ℓ → R)
    (hJ𝔓 : J ≤ 𝔓) (h𝔓top : 𝔓 ≠ ⊤) (hu : ∀ i, u i ∈ 𝔓)
    (hind : ∀ τ : ℕ, τ ≤ T → ∀ C : (Fin ℓ → ℕ) → R,
      (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β) ∈ J + 𝔓 ^ (τ + 1) →
      ∀ α ∈ weightFinset ℓ τ, C α ∈ 𝔓) :
    (((T + ℓ).choose ℓ : ℕ) : ℕ∞) ≤ Order.coheight J := by
  classical
  -- The hypothesis `J ≤ 𝔓` is not needed by the argument below: the chain `cohF J u τ` is
  -- compared with `𝔓` only through `cohF_le_add_pow`, and the base of the chain is
  -- `cohF J u 0 = ⊤`.  We record it here for reference (it says the whole chain lives below `𝔓`).
  have _hJ𝔓 : J ≤ 𝔓 := hJ𝔓
  -- ### Generalisation of the independence hypothesis to arbitrary finite sets of coefficients
  have hindS : ∀ (τ : ℕ), τ ≤ T → ∀ S : Finset (Fin ℓ → ℕ), S ⊆ weightFinset ℓ τ →
      ∀ C : (Fin ℓ → ℕ) → R,
      (∑ β ∈ S, C β * monoPow u β) ∈ J + 𝔓 ^ (τ + 1) → ∀ α ∈ S, C α ∈ 𝔓 := by
    intro τ hτ S hS C hC α hα
    have hsum : (∑ β ∈ S, C β * monoPow u β)
        = ∑ β ∈ weightFinset ℓ τ, (if β ∈ S then C β else 0) * monoPow u β := by
      rw [← Finset.sum_subset hS (fun x _ hxS => by simp [hxS])]
      exact Finset.sum_congr rfl (fun x hx => by simp [hx])
    rw [hsum] at hC
    have hβ := hind τ hτ (fun β => if β ∈ S then C β else 0) hC α (hS hα)
    simpa [hα] using hβ
  -- ### Strictness of the chain `G P < G (insert β P)`
  have hstrict : ∀ (τ : ℕ), τ ≤ T → ∀ P : Finset (Fin ℓ → ℕ), P ⊆ weightFinset ℓ τ →
      ∀ β ∈ weightFinset ℓ τ, β ∉ P →
      cohG (cohF J u (τ + 1)) u P < cohG (cohF J u (τ + 1)) u (insert β P) := by
    intro τ hτ P hP β hβ hβP
    rw [cohG_insert hβP]
    refine lt_of_le_of_ne le_sup_left (fun heq => ?_)
    -- `monoPow u β` lies in `G P`: split it as `f + s` with `f ∈ F_{τ+1}`, `s` a `P`-combination
    have hm : monoPow u β ∈ cohG (cohF J u (τ + 1)) u P := by
      rw [heq]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self (monoPow u β))
    obtain ⟨f, hf, s, hs, hfs⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c, hc⟩ := exists_coeff_of_mem_span_image P (fun γ => monoPow u γ) hs
    -- `monoPow u β - s = f ∈ F_{τ+1} ≤ J + 𝔓^{τ+1}`
    have hmem : monoPow u β - s ∈ J + 𝔓 ^ (τ + 1) := by
      have hfs' : monoPow u β - s = f := by rw [← hfs]; abel
      rw [hfs']
      exact cohF_le_add_pow J 𝔓 u hu (τ + 1) hf
    -- exhibit the difference as a `weightFinset ℓ τ`-combination with coefficient `1` at `β`
    set d : (Fin ℓ → ℕ) → R :=
      fun γ => if γ = β then 1 else if γ ∈ P then -(c γ) else 0 with hd
    have hdβ : d β = 1 := by simp [hd]
    have hdP : ∀ γ ∈ P, d γ = -(c γ) := by
      intro γ hγ
      have hne : γ ≠ β := fun h => hβP (h ▸ hγ)
      simp [hd, hne, hγ]
    have hsumd : (∑ γ ∈ insert β P, d γ * monoPow u γ) = monoPow u β - s := by
      rw [Finset.sum_insert hβP, hdβ, one_mul]
      have hstep : ∀ γ ∈ P, d γ * monoPow u γ = -(c γ * monoPow u γ) := by
        intro γ hγ
        rw [hdP γ hγ, neg_mul]
      rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, ← hc]
      abel
    have hmemd : (∑ γ ∈ insert β P, d γ * monoPow u γ) ∈ J + 𝔓 ^ (τ + 1) := by
      rw [hsumd]
      exact hmem
    have hSins : insert β P ⊆ weightFinset ℓ τ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rwa [h]
      · exact hP h
    have h1 : (1 : R) ∈ 𝔓 := by
      have hdβmem := hindS τ hτ (insert β P) hSins d hmemd β (Finset.mem_insert_self β P)
      rwa [hdβ] at hdβmem
    exact h𝔓top ((Ideal.eq_top_iff_one 𝔓).mpr h1)
  -- ### Each level of the chain contributes `#(weightFinset ℓ τ)` to the coheight
  have hchain : ∀ τ ≤ T, Order.coheight (cohF J u τ) + (((weightFinset ℓ τ).card : ℕ) : ℕ∞)
      ≤ Order.coheight (cohF J u (τ + 1)) := by
    intro τ hτ
    have key : ∀ P : Finset (Fin ℓ → ℕ), P ⊆ weightFinset ℓ τ →
        Order.coheight (cohG (cohF J u (τ + 1)) u P) + (((P.card : ℕ) : ℕ∞))
          ≤ Order.coheight (cohF J u (τ + 1)) := by
      intro P
      induction P using Finset.induction_on with
      | empty =>
        intro _
        simp [cohG]
      | insert a P ha ih =>
        intro hP
        have haW : a ∈ weightFinset ℓ τ := hP (Finset.mem_insert_self a P)
        have hPW : P ⊆ weightFinset ℓ τ := fun x hx => hP (Finset.mem_insert_of_mem hx)
        have hih := ih hPW
        have hstr := hstrict τ hτ P hPW a haW ha
        have h1 : Order.coheight (cohG (cohF J u (τ + 1)) u (insert a P)) + 1
            ≤ Order.coheight (cohG (cohF J u (τ + 1)) u P) := Order.coheight_add_one_le hstr
        have hcard : ((((insert a P).card : ℕ)) : ℕ∞) = (((P.card : ℕ)) : ℕ∞) + 1 := by
          rw [Finset.card_insert_of_notMem ha]
          simp
        calc Order.coheight (cohG (cohF J u (τ + 1)) u (insert a P))
              + ((((insert a P).card : ℕ)) : ℕ∞)
            = Order.coheight (cohG (cohF J u (τ + 1)) u (insert a P))
              + ((((P.card : ℕ)) : ℕ∞) + 1) := by rw [hcard]
          _ = (Order.coheight (cohG (cohF J u (τ + 1)) u (insert a P)) + 1)
              + (((P.card : ℕ)) : ℕ∞) := by ac_rfl
          _ ≤ Order.coheight (cohG (cohF J u (τ + 1)) u P) + (((P.card : ℕ)) : ℕ∞) :=
              add_le_add h1 le_rfl
          _ ≤ Order.coheight (cohF J u (τ + 1)) := hih
    have hW := key (weightFinset ℓ τ) (fun x hx => hx)
    -- the top of the level-`τ` chain lies below `F_τ`
    have hGWle : cohG (cohF J u (τ + 1)) u (weightFinset ℓ τ) ≤ cohF J u τ := by
      refine sup_le (cohF_anti J u (by omega : τ ≤ τ + 1)) ?_
      refine Ideal.span_le.mpr ?_
      rintro x ⟨γ, hγ, rfl⟩
      refine Submodule.mem_sup_right ?_
      refine Ideal.subset_span ⟨γ, ?_, rfl⟩
      have hsumγ : ∑ i, γ i = τ := (Finset.mem_filter.mp hγ).2
      exact hsumγ.ge
    have hle : Order.coheight (cohF J u τ)
        ≤ Order.coheight (cohG (cohF J u (τ + 1)) u (weightFinset ℓ τ)) :=
      Order.coheight_anti hGWle
    calc Order.coheight (cohF J u τ) + (((weightFinset ℓ τ).card : ℕ) : ℕ∞)
        ≤ Order.coheight (cohG (cohF J u (τ + 1)) u (weightFinset ℓ τ))
          + (((weightFinset ℓ τ).card : ℕ) : ℕ∞) := add_le_add hle le_rfl
      _ ≤ Order.coheight (cohF J u (τ + 1)) := hW
  -- ### Telescoping and the final count
  have hF0 : Order.coheight (cohF J u 0) = 0 := by simp [cohF_zero]
  have htel := coheight_chain_range (fun τ => cohF J u τ)
    (fun τ => (weightFinset ℓ τ).card) T hchain
  have hbig : (((T + ℓ).choose ℓ : ℕ) : ℕ∞) ≤ Order.coheight (cohF J u (T + 1)) := by
    simpa [hF0, sum_weightFinset_card] using htel
  exact le_trans hbig (Order.coheight_anti (le_cohF J u (T + 1)))

end Work.BW

end

/- SOURCE: Submission.Work.BW.uGen_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The monomial family behind `unitMon`/`dualMon`

`unitMon M j = ∏_i X_{i+1,1}^{M_j i⁺} X_{i+1,0}^{M_j i⁻}` and `dualMon M j` is the same
product with the two exponents exchanged.  Both are instances of the two-parameter family
`genMul a b = ∏_i X_{i+1,1}^{a i} X_{i+1,0}^{b i}`, collected here so that the facts about it
(multihomogeneity, evaluation at a cone point, and the `derH`-eigenvalue identity
`derH w (genMul a b) = (∑_i a i · w_{i+1}) · genMul a b`) can be proved once and reused. -/

namespace Work.BW

/-- The torus monomial `∏_i X_{i+1,1}^{a i} · X_{i+1,0}^{b i}` on the `N` torus factors of
`(P¹)^{N+1}` (no `X_{0,0}`/`X_{0,1}` factor). -/
noncomputable def genMul {N : ℕ} (a b : Fin N → ℕ) : MR N :=
  ∏ i : Fin N, MvPolynomial.X (((i.succ : Fin (N + 1)), (1 : Fin 2))) ^ (a i) *
    MvPolynomial.X (((i.succ : Fin (N + 1)), (0 : Fin 2))) ^ (b i)

/-- The multidegree of `genMul a b`: `∑_i (a i · e_{i+1} + b i · e_{i+1})`
(both variables of the `i`-th `P¹` factor have weight `e_i`). -/
noncomputable def gdeg {N : ℕ} (a b : Fin N → ℕ) : Fin (N + 1) →₀ ℕ :=
  ∑ i : Fin N, (a i • (Finsupp.single (i.succ : Fin (N + 1)) 1 : Fin (N + 1) →₀ ℕ) +
    b i • (Finsupp.single (i.succ : Fin (N + 1)) 1 : Fin (N + 1) →₀ ℕ))

/-- Swapping the two exponent families does not change the multidegree. -/
lemma gdeg_comm {N : ℕ} (a b : Fin N → ℕ) : gdeg a b = gdeg b a := by
  simp only [gdeg]
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

/-- `unitMon` is `genMul` with the exponents `(M j i)⁺`, `(M j i)⁻`. -/
lemma unitMon_eq_genMul {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    unitMon M j = genMul (fun i => (M j i).toNat) (fun i => (-(M j i)).toNat) := rfl

/-- `dualMon` is `genMul` with the two exponent families exchanged. -/
lemma dualMon_eq_genMul {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    dualMon M j = genMul (fun i => (-(M j i)).toNat) (fun i => (M j i).toNat) := by
  simp only [dualMon, genMul, mul_comm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.uGen_facts -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The generators of `𝔓 = subIdeal N ρ ε M` (Wüstholz's route)

This file proves `Work.BW.uGen_facts`, the bundle of elementary facts about the generators
`uGen M ε j` of `𝔓 = subIdeal N ρ ε M` on which the Wüstholz length bound rests:

* `derH w (uGen M ε j) ≡ chiFun M w j · chiMon M ε j  (mod 𝔓)`;
* `uGen M ε j ∈ 𝔓`;
* `chiMon M ε j ∉ 𝔓` for the indices that occur (`j < ρ`, or `ε = false` and `j` the last index);
* every element of `𝔓` vanishes at the cone point over every point of `G'`.

The technical heart is the eigenvector identity `derH w (genMul a b) = (∑ i, a i · w_{i+1}) · genMul a b`
for the torus monomials `genMul a b = ∏ i, X_{i+1,1}^{a i} X_{i+1,0}^{b i}`, of which `unitMon`
and `dualMon` are the two instances `(M⁺,M⁻)` and `(M⁻,M⁺)`.  It is proved by writing `genMul`
as a single monomial `monomial (ugGexp a b) 1` and using the logarithmic-derivative identity
`X_v · ∂_v (monomial m 1) = (m v) • monomial m 1`. -/

namespace Work.BW

/-- `(0 : Fin 2) ≠ 1`, a `decide`-free form usable inside `absurd`-style arguments. -/
lemma ug_fin2_zero_ne_one : ¬((0 : Fin 2) = 1) := by decide

/-! ## `genMul` as a monomial -/

/-- The exponent vector of the torus monomial `genMul a b`: the sum of the single-variable
exponents `a i` (on `X_{i+1,1}`) and `b i` (on `X_{i+1,0}`). -/
noncomputable def ugGexp {N : ℕ} (a b : Fin N → ℕ) : Fin (N + 1) × Fin 2 →₀ ℕ :=
  ∑ i : Fin N,
    (Finsupp.single (((i.succ : Fin (N + 1)), (1 : Fin 2))) (a i) +
      Finsupp.single (((i.succ : Fin (N + 1)), (0 : Fin 2))) (b i))

lemma ug_genMul_eq_monomial {N : ℕ} (a b : Fin N → ℕ) :
    genMul a b = MvPolynomial.monomial (ugGexp a b) 1 := by
  have hfac : ∀ i : Fin N,
      (MvPolynomial.X (((i.succ : Fin (N + 1)), (1 : Fin 2))) : MR N) ^ (a i) *
        MvPolynomial.X (((i.succ : Fin (N + 1)), (0 : Fin 2))) ^ (b i) =
      MvPolynomial.monomial
        (Finsupp.single (((i.succ : Fin (N + 1)), (1 : Fin 2))) (a i) +
          Finsupp.single (((i.succ : Fin (N + 1)), (0 : Fin 2))) (b i)) 1 := by
    intro i
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul]
    simp
  rw [genMul, ugGexp]
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [← MvPolynomial.monomial_sum_one Finset.univ (fun i : Fin N =>
    (Finsupp.single (((i.succ : Fin (N + 1)), (1 : Fin 2))) (a i) +
      Finsupp.single (((i.succ : Fin (N + 1)), (0 : Fin 2))) (b i)))]

/-- The exponent of `X_{0,1}` in `ugGexp a b` is `0`: `genMul` has no `X_{0,·}` factor. -/
lemma ug_gexp_zero {N : ℕ} (a b : Fin N → ℕ) :
    ugGexp a b (((0 : Fin (N + 1)), (1 : Fin 2))) = 0 := by
  rw [ugGexp, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  have h1 : ¬(((i.succ : Fin (N + 1)), (1 : Fin 2)) = (((0 : Fin (N + 1)), (1 : Fin 2)))) :=
    fun h => Fin.succ_ne_zero i (Prod.ext_iff.mp h).1
  have h2 : ¬(((i.succ : Fin (N + 1)), (0 : Fin 2)) = (((0 : Fin (N + 1)), (1 : Fin 2)))) :=
    fun h => Fin.succ_ne_zero i (Prod.ext_iff.mp h).1
  simp [h1, h2]

/-- The exponent of `X_{i+1,1}` in `ugGexp a b` is `a i`. -/
lemma ug_gexp_succ_one {N : ℕ} (a b : Fin N → ℕ) (i : Fin N) :
    ugGexp a b (((i.succ : Fin (N + 1)), (1 : Fin 2))) = a i := by
  rw [ugGexp, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Finsupp.add_apply, Finsupp.single_apply]
    have h2 : ¬(((i.succ : Fin (N + 1)), (0 : Fin 2)) = (((i.succ : Fin (N + 1)), (1 : Fin 2)))) :=
      fun h => ug_fin2_zero_ne_one (by simpa using (Prod.ext_iff.mp h).2)
    simp [h2]
  · intro j _ hj
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    have h1 : ¬(((j.succ : Fin (N + 1)), (1 : Fin 2)) = (((i.succ : Fin (N + 1)), (1 : Fin 2)))) :=
      fun h => hj (Fin.succ_inj.mp (Prod.ext_iff.mp h).1)
    have h2 : ¬(((j.succ : Fin (N + 1)), (0 : Fin 2)) = (((i.succ : Fin (N + 1)), (1 : Fin 2)))) :=
      fun h => ug_fin2_zero_ne_one (by simpa using (Prod.ext_iff.mp h).2)
    simp [h1, h2]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ## The eigenvector identity for `derH` on a monomial -/

/-- Collecting a sum of scalar multiples of a fixed monomial into a single multiple. -/
lemma ug_sum_smul_monomial {N : ℕ} (w : Fin (N + 1) → ℂ) (m : Fin (N + 1) × Fin 2 →₀ ℕ) :
    (∑ i : Fin N, (w i.succ * (m (((i.succ : Fin (N + 1)), (1 : Fin 2))) : ℂ)) •
        (MvPolynomial.monomial m 1 : MR N)) =
      (∑ i : Fin N, w i.succ * (m (((i.succ : Fin (N + 1)), (1 : Fin 2))) : ℂ)) •
        (MvPolynomial.monomial m 1 : MR N) :=
  Finset.sum_smul.symm

/-- `derH` on a monomial: since `derH w = w₀ X₀₀ ∂_{X₀₁} + ∑_i w_{i+1} X_{i+1,1} ∂_{X_{i+1,1}}`
and `m` has no `X_{0,1}`, only the logarithmic derivatives of the `X_{i+1,1}` survive. -/
lemma ug_derH_monomial {N : ℕ} (w : Fin (N + 1) → ℂ) (m : Fin (N + 1) × Fin 2 →₀ ℕ)
    (hm : m (((0 : Fin (N + 1)), (1 : Fin 2))) = 0) :
    derH w (MvPolynomial.monomial m 1) =
      (∑ i : Fin N, w i.succ * (m (((i.succ : Fin (N + 1)), (1 : Fin 2))) : ℂ)) •
        MvPolynomial.monomial m 1 := by
  rw [derH]
  have h0 : MvPolynomial.C (w 0) * MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2))) *
      MvPolynomial.pderiv (((0 : Fin (N + 1)), (1 : Fin 2))) (MvPolynomial.monomial m 1) = 0 := by
    rw [MvPolynomial.pderiv_monomial, hm]
    simp
  rw [h0, zero_add]
  have hterm : ∀ i : Fin N,
      MvPolynomial.C (w i.succ) * MvPolynomial.X (((i.succ : Fin (N + 1)), (1 : Fin 2))) *
        MvPolynomial.pderiv (((i.succ : Fin (N + 1)), (1 : Fin 2)))
          (MvPolynomial.monomial m 1) =
      (w i.succ * (m (((i.succ : Fin (N + 1)), (1 : Fin 2))) : ℂ)) •
        MvPolynomial.monomial m 1 := by
    intro i
    rw [mul_assoc, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.C_mul',
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp only [hterm]
  rw [ug_sum_smul_monomial w m]

/-- The logarithmic derivative of the torus monomial `genMul a b` along `w`. -/
lemma ug_derH_genMul {N : ℕ} (w : Fin (N + 1) → ℂ) (a b : Fin N → ℕ) :
    derH w (genMul a b) = (∑ i : Fin N, (a i : ℂ) * w i.succ) • genMul a b := by
  rw [ug_genMul_eq_monomial, ug_derH_monomial w (ugGexp a b) (ug_gexp_zero a b)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ug_gexp_succ_one]
  ring

lemma ug_derH_unitMon {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) (w : Fin (N + 1) → ℂ) :
    derH w (unitMon M j) = (∑ i : Fin N, ((M j i).toNat : ℂ) * w i.succ) • unitMon M j := by
  rw [unitMon_eq_genMul]
  exact ug_derH_genMul w (fun i => (M j i).toNat) (fun i => (-(M j i)).toNat)

lemma ug_derH_dualMon {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) (w : Fin (N + 1) → ℂ) :
    derH w (dualMon M j) = (∑ i : Fin N, ((-(M j i)).toNat : ℂ) * w i.succ) • dualMon M j := by
  rw [dualMon_eq_genMul]
  exact ug_derH_genMul w (fun i => (-(M j i)).toNat) (fun i => (M j i).toNat)

/-! ## Linearity of `derH` -/

lemma derH_add_ug {N : ℕ} (w : Fin (N + 1) → ℂ) (F G : MR N) :
    derH w (F + G) = derH w F + derH w G := by
  simp only [derH, map_add, mul_add, Finset.sum_add_distrib]
  abel

lemma derH_neg_ug {N : ℕ} (w : Fin (N + 1) → ℂ) (F : MR N) : derH w (-F) = - derH w F := by
  simp only [derH, map_neg, mul_neg, Finset.sum_neg_distrib]
  abel

/-- `derH` on the homogenised binomial `χ^{M_j} - 1 = unitMon M j - dualMon M j`. -/
lemma ug_derH_homogChi {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) (w : Fin (N + 1) → ℂ) :
    derH w (homogChi M j) =
      (∑ i : Fin N, ((M j i).toNat : ℂ) * w i.succ) • unitMon M j -
      (∑ i : Fin N, ((-(M j i)).toNat : ℂ) * w i.succ) • dualMon M j := by
  rw [homogChi, sub_eq_add_neg, derH_add_ug, derH_neg_ug, ug_derH_unitMon, ug_derH_dualMon,
    sub_eq_add_neg]

/-- `derH w` of the last generator `X_{0,1}` (`ε = false`). -/
lemma derH_X01_ug {N : ℕ} (w : Fin (N + 1) → ℂ) :
    derH w (MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2))) : MR N) =
      w 0 • (MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2))) : MR N) := by
  rw [derH, MvPolynomial.pderiv_X_self, Finset.sum_eq_zero]
  · simp [MvPolynomial.smul_eq_C_mul]
  · intro i _
    rw [MvPolynomial.pderiv_X_of_ne (fun h => Fin.succ_ne_zero i (Prod.ext_iff.mp h).1.symm)]
    simp

/-! ## The generators lie in `𝔓` -/

lemma genMul_mem_homPiece_ug {N : ℕ} (a b : Fin N → ℕ) :
    genMul a b ∈ homPiece N (gdeg a b) := by
  simpa only [genMul, gdeg] using prodX_mem_homPiece (N := N) a b

lemma eval_conePt_genMul_ug {N : ℕ} (a b : Fin N → ℕ) (y : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (conePt N y) (genMul a b) = ∏ i : Fin N, (y i.succ) ^ (a i) := by
  simpa only [genMul] using eval_prodX_conePt (N := N) a b y

lemma homogChi_mem_homPiece_ug {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    homogChi M j ∈ homPiece N (gdeg (fun i => (M j i).toNat) (fun i => (-(M j i)).toNat)) := by
  have h1 := genMul_mem_homPiece_ug (N := N) (fun i => (M j i).toNat) (fun i => (-(M j i)).toNat)
  have h2 := genMul_mem_homPiece_ug (N := N) (fun i => (-(M j i)).toNat) (fun i => (M j i).toNat)
  rw [gdeg_comm (fun i => (-(M j i)).toNat) (fun i => (M j i).toNat)] at h2
  rw [homogChi, unitMon_eq_genMul, dualMon_eq_genMul]
  exact Submodule.sub_mem _ h1 h2

/-- The homogenised binomial `χ^{M_j} - 1` lies in `𝔓 = subIdeal N ρ ε M`: it is
multihomogeneous of multidegree `∑_i ((M_j i)⁺ + (M_j i)⁻) e_{i+1}` and vanishes on `G'`
(the lattice equation `∏_i y_{i+1}^{M_j i} = 1` splits into its nonnegative parts). -/
lemma homogChi_mem_subIdeal_ug {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) (j : Fin ρ) :
    homogChi M j ∈ subIdeal N ρ ε M := by
  refine Ideal.subset_span ⟨⟨_, homogChi_mem_homPiece_ug M j⟩, ?_⟩
  intro y hy
  have e1 : MvPolynomial.eval (conePt N y) (unitMon M j)
      = ∏ i : Fin N, (y i.succ) ^ ((M j i).toNat) := by
    rw [unitMon_eq_genMul, eval_conePt_genMul_ug]
  have e2 : MvPolynomial.eval (conePt N y) (dualMon M j)
      = ∏ i : Fin N, (y i.succ) ^ ((-(M j i)).toNat) := by
    rw [dualMon_eq_genMul, eval_conePt_genMul_ug]
  rw [homogChi, MvPolynomial.eval_sub, e1, e2, sub_eq_zero]
  exact prod_zpow_eq_prod_toNat (fun i => M j i) (fun i => y i.succ)
    (fun i => hy.2.1 i) (hy.2.2 j)

/-- The last generator `X_{0,1}` (used when `ε = false`) lies in `𝔓`. -/
lemma X01_mem_subIdeal_ug {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) (hε : ε = false) :
    MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2))) ∈ subIdeal N ρ ε M := by
  subst hε
  refine Ideal.subset_span ⟨⟨Finsupp.single (0 : Fin (N + 1)) 1,
    MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) _⟩, ?_⟩
  intro y' hy'
  rw [MvPolynomial.eval_X]
  simpa [conePt] using hy'.1 rfl

/-! ## Vanishing of `𝔓` on `G'` and evaluation at the identity -/

/-- The identity `(0,1,…,1)` of `G` lies in `G'` for every `ε`, `M`. -/
lemma gone_mem_InSub_ug {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    InSub N ρ ε M (gone N) := by
  refine ⟨fun _ => by simp [gone], fun i => by simp [gone], fun j => by simp [gone]⟩

/-- Every element of `𝔓 = subIdeal N ρ ε M` vanishes at the cone point over every point of `G'`. -/
lemma subIdeal_le_eval_ker_ug {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    {y : Fin (N + 1) → ℂ} (hy : InSub N ρ ε M y) :
    subIdeal N ρ ε M ≤ RingHom.ker (MvPolynomial.eval (conePt N y)) := by
  rw [subIdeal]
  exact Ideal.span_le.mpr (fun F hF => RingHom.mem_ker.mpr (hF.2 y hy))

lemma eval_zero_of_mem_subIdeal_ug {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    {F : MR N} (hF : F ∈ subIdeal N ρ ε M) {y : Fin (N + 1) → ℂ}
    (hy : InSub N ρ ε M y) : MvPolynomial.eval (conePt N y) F = 0 :=
  RingHom.mem_ker.mp (subIdeal_le_eval_ker_ug ε M hy hF)

lemma eval_gone_unitMon_ug {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    MvPolynomial.eval (conePt N (gone N)) (unitMon M j) = 1 := by
  rw [unitMon_eq_genMul, eval_conePt_genMul_ug]
  simp [gone]

lemma eval_gone_X00_ug {N : ℕ} :
    MvPolynomial.eval (conePt N (gone N))
      (MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2))) : MR N) = 1 := by
  rw [MvPolynomial.eval_X]
  simp [conePt]

/-! ## The congruence `derH w (uGen j) ≡ chiFun w j · chiMon j (mod 𝔓)` -/

/-- The first conjunct in the case `j < ρ`: `derH w (χ^{M_j}-1) - (M_j·w)·unitMon M j`
equals `(∑_i (M_j i)⁻ w_{i+1}) · (unitMon M j - dualMon M j)` up to the identity
`M_j i = (M_j i)⁺ - (M_j i)⁻`, hence lies in `𝔓`. -/
lemma ug_uGen_chi_lt {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) (j : Fin (ρ + 1))
    (h : (j : ℕ) < ρ) (w : Fin (N + 1) → ℂ) :
    derH w (uGen M ε j) - chiFun M w j • chiMon M ε j ∈ subIdeal N ρ ε M := by
  have hu : uGen M ε j = homogChi M ⟨(j : ℕ), h⟩ := by simp [uGen, h]
  have hc : chiMon M ε j = unitMon M ⟨(j : ℕ), h⟩ := by simp [chiMon, h]
  have hf : chiFun M w j = ∑ i : Fin N, (M ⟨(j : ℕ), h⟩ i : ℂ) * w i.succ := by
    simp [chiFun, h]
  have hd := ug_derH_homogChi M ⟨(j : ℕ), h⟩ w
  have hcast : ∀ i : Fin N,
      (M ⟨(j : ℕ), h⟩ i : ℂ) =
        ((M ⟨(j : ℕ), h⟩ i).toNat : ℂ) - ((-(M ⟨(j : ℕ), h⟩ i)).toNat : ℂ) := by
    intro i
    have hZ : (((M ⟨(j : ℕ), h⟩ i).toNat : ℤ) : ℂ) -
        (((-(M ⟨(j : ℕ), h⟩ i)).toNat : ℤ) : ℂ) = ((M ⟨(j : ℕ), h⟩ i : ℤ) : ℂ) := by
      rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    simpa only [Int.cast_natCast] using hZ.symm
  have hAB : (∑ i : Fin N, (M ⟨(j : ℕ), h⟩ i : ℂ) * w i.succ) =
      (∑ i : Fin N, ((M ⟨(j : ℕ), h⟩ i).toNat : ℂ) * w i.succ) -
      (∑ i : Fin N, ((-(M ⟨(j : ℕ), h⟩ i)).toNat : ℂ) * w i.succ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sub_mul]
    congr 1
    exact hcast i
  have hkey : derH w (uGen M ε j) - chiFun M w j • chiMon M ε j =
      (∑ i : Fin N, ((-(M ⟨(j : ℕ), h⟩ i)).toNat : ℂ) * w i.succ) •
        homogChi M ⟨(j : ℕ), h⟩ := by
    rw [hu, hc, hf, hAB, hd, homogChi]
    rw [sub_smul, smul_sub]
    abel
  rw [hkey, MvPolynomial.smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (homogChi_mem_subIdeal_ug M ε ⟨(j : ℕ), h⟩)

/-- The generators of `𝔓 = subIdeal N ρ ε M` used in the Wüstholz argument lie in `𝔓`; their
`derH`-derivatives agree with the linear forms `chiFun` times the unit monomials `chiMon`
*modulo* `𝔓` (the exact identity fails when some `M j i < 0`, since `unitMon` and `dualMon` have
different `derH`-eigenvalues there); and those monomials are units at `𝔓` (not in it) for the
indices that can occur. -/
theorem uGen_facts {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) :
    (∀ (j : Fin (ρ + 1)) (w : Fin (N + 1) → ℂ),
        derH w (uGen M ε j) - chiFun M w j • chiMon M ε j ∈ subIdeal N ρ ε M) ∧
    (∀ j : Fin (ρ + 1), uGen M ε j ∈ subIdeal N ρ ε M) ∧
    (∀ (j : Fin (ρ + 1)), (j : ℕ) < ρ ∨ ε = false →
        chiMon M ε j ∉ subIdeal N ρ ε M) ∧
    (∀ F ∈ subIdeal N ρ ε M, ∀ y : Fin (N + 1) → ℂ, InSub N ρ ε M y →
        MvPolynomial.eval (conePt N y) F = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j w
    by_cases h : (j : ℕ) < ρ
    · exact ug_uGen_chi_lt M ε j h w
    · cases ε
      · have hu : uGen M false j = MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2))) := by
          simp [uGen, h]
        have hc : chiMon M false j = MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2))) := by
          simp [chiMon, h]
        have hf : chiFun M w j = w 0 := by simp [chiFun, h]
        rw [hu, hc, hf, derH_X01_ug, sub_self]
        exact Ideal.zero_mem _
      · have hu : uGen M true j = 0 := by simp [uGen, h]
        have hc : chiMon M true j = 0 := by simp [chiMon, h]
        rw [hu, hc]
        simp [derH]
  · intro j
    by_cases h : (j : ℕ) < ρ
    · have hu : uGen M ε j = homogChi M ⟨(j : ℕ), h⟩ := by simp [uGen, h]
      rw [hu]
      exact homogChi_mem_subIdeal_ug M ε ⟨(j : ℕ), h⟩
    · cases ε
      · have hu : uGen M false j = MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2))) := by
          simp [uGen, h]
        rw [hu]
        exact X01_mem_subIdeal_ug M false rfl
      · have hu : uGen M true j = 0 := by simp [uGen, h]
        rw [hu]
        exact Ideal.zero_mem _
  · intro j hj
    by_cases h : (j : ℕ) < ρ
    · have hc : chiMon M ε j = unitMon M ⟨(j : ℕ), h⟩ := by simp [chiMon, h]
      intro hmem
      have h0 := eval_zero_of_mem_subIdeal_ug ε M hmem (gone_mem_InSub_ug ε M)
      rw [hc, eval_gone_unitMon_ug] at h0
      exact one_ne_zero h0
    · have hε : ε = false := hj.resolve_left h
      subst hε
      have hc : chiMon M false j = MvPolynomial.X (((0 : Fin (N + 1)), (0 : Fin 2))) := by
        simp [chiMon, h]
      intro hmem
      have h0 := eval_zero_of_mem_subIdeal_ug false M hmem (gone_mem_InSub_ug false M)
      rw [hc, eval_gone_X00_ug] at h0
      exact one_ne_zero h0
  · intro F hF y hy
    exact eval_zero_of_mem_subIdeal_ug ε M hF hy

end Work.BW

end

/- SOURCE: Submission.Work.BW.extract_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Coefficient extraction (`Work.BW.extract_coeff`): supporting definitions

We set up the filtration `J_m = U^m + 𝔎·U^{m-1}` (`U = Ideal.span (range u)`),
the list-based operator composition `applyWord`, the word `wordOf α` associated to a
multi-index, and the expected main term `mainTerm` obtained by "symbolically"
differentiating the monomial `∏ i, u i ^ β i`.
-/

namespace Work.BW

open scoped BigOperators

variable {R : Type*} [CommRing R] {ℓ : ℕ}

/-- The ideal generated by the elements `u i`. -/
def Uspan (u : Fin ℓ → R) : Ideal R := Ideal.span (Set.range u)

/-- The filtration `J_m = U^m + 𝔎·U^{m-1}`. -/
def Jfilt (𝔎 : Ideal R) (u : Fin ℓ → R) (m : ℕ) : Ideal R :=
  Uspan u ^ m ⊔ 𝔎 * Uspan u ^ (m - 1)

/-- The filtration index attached to a monomial of degree `∑ β` after `n` differentiations. -/
def Jidx (β : Fin ℓ → ℕ) (n : ℕ) : ℕ := (∑ i, β i) + 1 - n

/-- The number of occurrences of `i` in the word `w`. -/
def cnt {ℓ : ℕ} (w : List (Fin ℓ)) (i : Fin ℓ) : ℕ := w.countP (fun j => decide (j = i))

/-- Lower the `j`-th exponent by one. -/
def decr {ℓ : ℕ} (β : Fin ℓ → ℕ) (j : Fin ℓ) : Fin ℓ → ℕ := Function.update β j (β j - 1)

/-- The degree of the `u`-part of `mainTerm w β`. -/
def mainDeg {ℓ : ℕ} (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) : ℕ := ∑ i, (β i - cnt w i)

/-- Application of a list of operators; `foldl`, so the head of the list is applied first. -/
def applyWord (Λ : Fin ℓ → R → R) (w : List (Fin ℓ)) (x : R) : R :=
  w.foldl (fun q i => Λ i q) x

/-- The list of operators (innermost first) attached to a multi-index `α`. -/
def wordOf {ℓ : ℕ} (α : Fin ℓ → ℕ) : List (Fin ℓ) :=
  (List.finRange ℓ).foldr (fun i acc => acc ++ List.replicate (α i) i) []

/-- The expected main term obtained by "symbolically" applying `w` to `∏ i, u i ^ β i`. -/
noncomputable def mainTerm (u D : Fin ℓ → R) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) : R :=
  ((∏ i, (β i).descFactorial (cnt w i)) : R) * (∏ i, D i ^ (cnt w i)) *
    (∏ i, u i ^ (β i - cnt w i))

/-! ## Basic facts -/

section Jfilt

variable {𝔎 : Ideal R} {u : Fin ℓ → R}

lemma pow_le_Jfilt (m : ℕ) : Uspan u ^ m ≤ Jfilt 𝔎 u m := le_sup_left

lemma mul_pow_le_Jfilt_succ (m : ℕ) : 𝔎 * Uspan u ^ m ≤ Jfilt 𝔎 u (m + 1) := by
  rw [Jfilt, Nat.add_sub_cancel]
  exact le_sup_right

lemma Jfilt_zero : Jfilt 𝔎 u 0 = ⊤ := by
  rw [Jfilt, Nat.zero_sub, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
  exact sup_eq_left.mpr le_top

lemma Jfilt_antitone {k m : ℕ} (h : k ≤ m) : Jfilt 𝔎 u m ≤ Jfilt 𝔎 u k := by
  rw [Jfilt, Jfilt]
  exact sup_le_sup (Ideal.pow_le_pow_right h)
    (Ideal.mul_mono_right (Ideal.pow_le_pow_right (Nat.sub_le_sub_right h 1)))

lemma Uspan_le_𝔎 (hu : ∀ j, u j ∈ 𝔎) : Uspan u ≤ 𝔎 := by
  rw [Uspan, Ideal.span_le]
  rintro x ⟨j, rfl⟩
  exact hu j

lemma Jfilt_le_𝔎 (hu : ∀ j, u j ∈ 𝔎) {m : ℕ} (hm : 1 ≤ m) : Jfilt 𝔎 u m ≤ 𝔎 := by
  rw [Jfilt]
  exact sup_le ((Ideal.pow_le_self (I := Uspan u) (by omega)).trans (Uspan_le_𝔎 hu))
    (Ideal.mul_le_left)

end Jfilt

section Monomial

variable {u : Fin ℓ → R}

lemma mem_Uspan (j : Fin ℓ) : u j ∈ Uspan u := Ideal.subset_span (Set.mem_range_self j)

lemma prod_pow_mem_pow_aux (I : Ideal R) (f : Fin ℓ → R) (hf : ∀ i, f i ∈ I)
    (s : Finset (Fin ℓ)) (δ : Fin ℓ → ℕ) :
    ∏ i ∈ s, f i ^ δ i ∈ I ^ (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf a) (δ a)) ih

lemma prod_pow_mem (δ : Fin ℓ → ℕ) :
    ∏ i, u i ^ δ i ∈ Uspan u ^ (∑ i, δ i) := by
  have h := prod_pow_mem_pow_aux (Uspan u) u (fun i => mem_Uspan i) Finset.univ δ
  simpa using h

end Monomial

section Cnt

lemma cnt_nil (i : Fin ℓ) : cnt ([] : List (Fin ℓ)) i = 0 := rfl

lemma cnt_cons_self (i : Fin ℓ) (w : List (Fin ℓ)) : cnt (i :: w) i = cnt w i + 1 := by
  unfold cnt
  exact List.countP_cons_of_pos (p := fun j : Fin ℓ => decide (j = i)) (a := i) (l := w)
    (by simp)

lemma cnt_cons_of_ne {i l : Fin ℓ} (w : List (Fin ℓ)) (h : l ≠ i) : cnt (i :: w) l = cnt w l := by
  unfold cnt
  exact List.countP_cons_of_neg (p := fun j : Fin ℓ => decide (j = l)) (a := i) (l := w)
    (by simp only [decide_eq_true_eq]; exact fun h' => h h'.symm)

lemma cnt_cons_eq (a : Fin ℓ) (w : List (Fin ℓ)) (l : Fin ℓ) :
    cnt (a :: w) l = cnt w l + (if l = a then 1 else 0) := by
  by_cases h : l = a
  · subst h; rw [cnt_cons_self]; simp
  · rw [cnt_cons_of_ne w h]; simp [h]

lemma length_eq_sum_cnt (w : List (Fin ℓ)) : w.length = ∑ i, cnt w i := by
  induction w with
  | nil => simp [cnt_nil]
  | cons a w ih =>
      rw [List.length_cons, Finset.sum_congr rfl (fun l _ => cnt_cons_eq a w l),
        Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ a), ih]

end Cnt

section Decr

lemma decr_update_self (β : Fin ℓ → ℕ) (i : Fin ℓ) : decr β i i = β i - 1 := by
  show Function.update β i (β i - 1) i = β i - 1
  exact Function.update_self i (β i - 1) β

lemma decr_of_ne {β : Fin ℓ → ℕ} {i l : Fin ℓ} (h : l ≠ i) : decr β i l = β l := by
  show Function.update β i (β i - 1) l = β l
  exact Function.update_of_ne h (β i - 1) β

end Decr

section MainDeg

lemma sum_le_mainDeg_add (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) :
    (∑ i, β i) ≤ mainDeg w β + w.length := by
  have h1 : ∀ i, β i ≤ (β i - cnt w i) + cnt w i := fun i => by omega
  calc ∑ i, β i ≤ ∑ i, ((β i - cnt w i) + cnt w i) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i, (β i - cnt w i)) + (∑ i, cnt w i) := Finset.sum_add_distrib
    _ = mainDeg w β + w.length := by rw [mainDeg, ← length_eq_sum_cnt]

lemma sum_le_sum_decr_add_one (β : Fin ℓ → ℕ) (j : Fin ℓ) :
    (∑ i, β i) ≤ (∑ i, decr β j i) + 1 := by
  have h1 : ∀ i, β i ≤ decr β j i + (if i = j then 1 else 0) := by
    intro i
    by_cases h : i = j
    · subst h; rw [decr_update_self, if_pos rfl]; omega
    · rw [decr_of_ne (i := j) (l := i) h, if_neg h]; omega
  calc ∑ i, β i ≤ ∑ i, (decr β j i + (if i = j then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i, decr β j i) + (∑ i, (if i = j then 1 else 0)) := Finset.sum_add_distrib
    _ = (∑ i, decr β j i) + 1 := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

lemma sum_decr_le_mainDeg_add (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) (j : Fin ℓ) :
    (∑ i, decr β j i) ≤ mainDeg w (decr β j) + w.length :=
  sum_le_mainDeg_add w (decr β j)

end MainDeg

section MainTerm

variable {u D : Fin ℓ → R}

lemma mainTerm_mem (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) :
    mainTerm u D w β ∈ Uspan u ^ mainDeg w β := by
  rw [mainTerm]
  have h : ∏ i, u i ^ (β i - cnt w i) ∈ Uspan u ^ mainDeg w β :=
    prod_pow_mem (fun i => β i - cnt w i)
  exact Ideal.mul_mem_left _ _ h

lemma mainTerm_nil (β : Fin ℓ → ℕ) :
    mainTerm u D ([] : List (Fin ℓ)) β = ∏ i, u i ^ β i := by
  simp [mainTerm, cnt_nil]

end MainTerm

section ApplyWord

lemma applyWord_nil (Λ : Fin ℓ → R → R) (x : R) : applyWord Λ [] x = x := rfl

lemma applyWord_cons (Λ : Fin ℓ → R → R) (i : Fin ℓ) (w : List (Fin ℓ)) (x : R) :
    applyWord Λ (i :: w) x = applyWord Λ w (Λ i x) := rfl

lemma applyWord_add (Λ : Fin ℓ → R → R) (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (w : List (Fin ℓ)) (x y : R) :
    applyWord Λ w (x + y) = applyWord Λ w x + applyWord Λ w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
      change applyWord Λ w (Λ i (x + y)) = applyWord Λ w (Λ i x) + applyWord Λ w (Λ i y)
      rw [hadd, ih]

lemma applyWord_zero (Λ : Fin ℓ → R → R) (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (w : List (Fin ℓ)) : applyWord Λ w 0 = 0 := by
  have h : (0 : R) + 0 = 0 := add_zero 0
  have hz := applyWord_add Λ hadd w 0 0
  rw [h] at hz
  -- hz : applyWord Λ w 0 = applyWord Λ w 0 + applyWord Λ w 0
  have h2 : applyWord Λ w 0 + applyWord Λ w 0 = applyWord Λ w 0 + 0 := by
    rw [add_zero]; exact hz.symm
  exact add_left_cancel h2

end ApplyWord

end Work.BW

end

/- SOURCE: Submission.Work.BW.gamma_rule -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The derivation rule for monomials (`Work.BW.gamma_rule`)

Given a family of additive "derivations" `Λ i : R → R` (additivity `hadd`, Leibniz rule
`hleib`) and elements `u j`, `D j` that agree modulo an ideal `𝔎` in the sense that
`Λ i (u j) - D j * δ_{ij} ∈ 𝔎`, this file computes `Λ i (∏ j, u j ^ γ j)` explicitly: the
"main term" `γ i * D i * ∏ l, u l ^ (decr γ i l)` plus a sum of `𝔎`-multiples of monomials.

The identity is *exact*: neither the ideal `𝔎` nor additivity is needed for the equality
itself (it follows from the Leibniz rule alone); `𝔎` only records that each correction term
lies in the ideal.

The formal proof isolates independent ingredients:

* `deriv_prod` : the Leibniz (product) rule over an arbitrary `Finset`;
* `deriv_pow`  : the power rule `Λ i (x ^ n) = n * x ^ (n-1) * Λ i x`;
* `prod_decr_eq` : the relation between `∏ l, u l ^ decr γ j l` and `∏ l ∈ univ.erase j, u l ^ γ l`;
* `final_alg`  : the purely algebraic rearrangement of the resulting sum.
-/

namespace Work.BW

open scoped BigOperators

/-- **Leibniz (product) rule.**  For a family of maps `Λ i` each satisfying the Leibniz
rule, the application of `Λ i` to a product over a finset is the sum of the products with
one factor differentiated. -/
lemma deriv_prod {ι R : Type*} [DecidableEq ι] [CommRing R]
    (Λ : ι → R → R) (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (i : ι) (s : Finset ι) (f : ι → R) :
    Λ i (∏ j ∈ s, f j) = ∑ j ∈ s, (∏ l ∈ s.erase j, f l) * Λ i (f j) := by
  classical
  have h1 : Λ i (1 : R) = 0 := by
    have h : Λ i 1 = Λ i 1 + Λ i 1 := by simpa using hleib i 1 1
    have h2 : (0 : R) = Λ i 1 := by
      have := congrArg (fun x => x - Λ i 1) h
      simpa using this
    exact h2.symm
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, hleib, ih, Finset.mul_sum, Finset.sum_insert ha]
      rw [Finset.erase_insert ha]
      rw [show ∑ x ∈ s, (∏ l ∈ (insert a s).erase x, f l) * Λ i (f x)
            = ∑ x ∈ s, f a * ((∏ l ∈ s.erase x, f l) * Λ i (f x)) from
          Finset.sum_congr rfl (fun x hx => by
            have hax : a ≠ x := by rintro rfl; exact ha hx
            have hna : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
            rw [Finset.erase_insert_of_ne hax, Finset.prod_insert hna]
            ring)]
      rw [mul_comm (Λ i (f a)) (∏ x ∈ s, f x)]

/-- **Power rule, successor form.**  `Λ i (x ^ (n+1)) = (n+1) * x ^ n * Λ i x`. -/
lemma deriv_pow_succ {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (i : Fin ℓ) (x : R) (n : ℕ) :
    Λ i (x ^ (n + 1)) = ((n + 1 : ℕ) : R) * x ^ n * Λ i x := by
  have h1 : Λ i (1 : R) = 0 := by
    have h : Λ i 1 = Λ i 1 + Λ i 1 := by simpa using hleib i 1 1
    have h2 : (0 : R) = Λ i 1 := by
      have := congrArg (fun x => x - Λ i 1) h
      simpa using this
    exact h2.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hleib, ih]
    have h2 : ((n + 1 : ℕ) : R) * x ^ n * Λ i x * x
        = ((n + 1 : ℕ) : R) * x ^ n.succ * Λ i x := by
      rw [show ((n + 1 : ℕ) : R) * x ^ n * Λ i x * x
            = ((n + 1 : ℕ) : R) * (x ^ n * x) * Λ i x by ring, ← pow_succ]
    rw [h2]
    have hc : ((Nat.succ n + 1 : ℕ) : R) = ((n + 1 : ℕ) : R) + 1 := by
      push_cast; ring
    rw [hc, pow_succ']
    ring

/-- **Power rule.**  `Λ i (x ^ n) = n * x ^ (n-1) * Λ i x`, with the convention
`x ^ (n - 1) = x ^ 0 = 1` when `n = 0` (the coefficient `n` then vanishes). -/
lemma deriv_pow {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (i : Fin ℓ) (x : R) (n : ℕ) :
    Λ i (x ^ n) = (n : R) * x ^ (n - 1) * Λ i x := by
  cases n with
  | zero =>
    have h1 : Λ i (1 : R) = 0 := by
      have h : Λ i 1 = Λ i 1 + Λ i 1 := by simpa using hleib i 1 1
      have h2 : (0 : R) = Λ i 1 := by
        have := congrArg (fun x => x - Λ i 1) h
        simpa using this
      exact h2.symm
    simpa using h1
  | succ n =>
    rw [deriv_pow_succ Λ hleib i x n]
    simp

/-- Splitting the product `∏ l, u l ^ decr γ j l` at the index `j`, where `decr` lowers the
`j`-th exponent. -/
lemma prod_decr_eq {R : Type*} [CommRing R] {ℓ : ℕ} (u : Fin ℓ → R) (γ : Fin ℓ → ℕ) (j : Fin ℓ) :
    (∏ l, u l ^ decr γ j l) = u j ^ (γ j - 1) * (∏ l ∈ Finset.univ.erase j, u l ^ γ l) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun l => u l ^ decr γ j l) (Finset.mem_univ j)]
  congr 1
  · simp [decr]
  · refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [decr, Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- Algebraic rearrangement: the "main term plus the sum of corrections" equals the sum of
the naive Leibniz terms.  The only index that contributes to the correction sum is `i`. -/
lemma final_alg {R : Type*} [CommRing R] {ℓ : ℕ}
    (M c A d : Fin ℓ → R) (i : Fin ℓ) :
    c i * d i * M i
      + ∑ j, M j * (c j * (A j - d j * (if i = j then (1 : R) else 0)))
      = ∑ j, c j * M j * A j := by
  have hsplit : ∑ j, M j * (c j * (A j - d j * (if i = j then (1 : R) else 0)))
      = ∑ j, M j * (c j * A j)
        - ∑ j, M j * (c j * (d j * (if i = j then (1 : R) else 0))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hdelta : ∑ j, M j * (c j * (d j * (if i = j then (1 : R) else 0)))
      = M i * (c i * d i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hsum : ∑ j, M j * (c j * A j) = ∑ j, c j * M j * A j :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit, hdelta, hsum]
  ring

/-- The derivation rule for monomials: applying `Λ i` to `∏ j, u j ^ γ j` peels off the expected main term plus an explicit sum of `𝔎`-multiples of monomials. -/
theorem gamma_rule {R : Type*} [CommRing R] {ℓ : ℕ}
    (𝔎 : Ideal R) (Λ : Fin ℓ → R → R) (u D : Fin ℓ → R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (hcong : ∀ i j, Λ i (u j) - D j * (if i = j then (1 : R) else 0) ∈ 𝔎)
    (i : Fin ℓ) (γ : Fin ℓ → ℕ) :
    Λ i (∏ j, u j ^ γ j) =
      (γ i : R) * D i * (∏ l, u l ^ decr γ i l)
        + ∑ j, (∏ l, u l ^ decr γ j l) * ((γ j : R) *
            (Λ i (u j) - D j * (if i = j then (1 : R) else 0))) := by
  have hclean : Λ i (∏ j, u j ^ γ j)
      = ∑ j, (γ j : R) * (∏ l, u l ^ decr γ j l) * Λ i (u j) := by
    rw [deriv_prod Λ hleib i Finset.univ (fun j => u j ^ γ j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [deriv_pow Λ hleib i (u j) (γ j), prod_decr_eq u γ j]
    ring
  rw [hclean]
  exact (final_alg (fun j => ∏ l, u l ^ decr γ j l) (fun j => (γ j : R))
    (fun j => Λ i (u j)) D i).symm

end Work.BW

end
