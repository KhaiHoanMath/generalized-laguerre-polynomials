/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic010
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.even_step_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Definitions for the even step of the Kummer descent (`extrap_even_step`, BW pp. 57–58).

At descent level `J` we have `S^{(J)} = ξ^{-rJ}S`, `T^{(J)} = ξ^{rJ}T` (`SJ`, `TJ` in `DefsAC`).
The even step extrapolates the vanishing of `Q^{(J+1)}_{μ'}` from the odd integers in
`|s| ≤ 4S^{(J)}` to *all* integers there, at order `ξ^{r+1}T^{(J)}`. It runs the §19 Cauchy/Blaschke
argument with the lacunary Blaschke product `B'(·;X)`, the point bound `X = 2S'`,
`R = 7.2S'`, `η = 1/3`, `κ = 1`, `δ = 5S'`, where `S' = ⌊2S^{(J)}⌋`.

This file contains only the parameter definitions of that step: the two numerical conditions that
the extrapolation needs, `ev_h1` and `ev_h2`, are stated in terms of them. -/

namespace Work.BW

/-- `S' = ⌊2S^{(J)}⌋` (BW's `S'` in §19, used with the floors of `S^{(J)}`). -/
noncomputable def evSP (r J : ℕ) (S : ℝ) : ℕ := ⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊

/-- `X = 2S'`: the range of the lacunary Blaschke product `B'(·;X)` (even by construction); the
known odd points `|l| ≤ 4S^{(J)}` and the unknown point `|s| ≤ 4S^{(J)}` all satisfy `|·| ≤ X + 2`. -/
noncomputable def evX (r J : ℕ) (S : ℝ) : ℕ := 2 * evSP r J S

/-- `R = 7.2S'` (BW §19). -/
noncomputable def evR (r J : ℕ) (S : ℝ) : ℝ := 7.2 * (evSP r J S : ℝ)

/-- `T' = ⌊(1−ξ)ξ^rT^{(J)}⌋`: the order to which the Taylor coefficients at the known points are
controlled (it is `≤` the known vanishing order `ξ^rT^{(J)}`). -/
noncomputable def evTp (r J : ℕ) (T : ℝ) : ℕ :=
  ⌊(1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * T)⌋₊

/-- `δ = 5S'`: since `‖s‖ ≤ 4S^{(J)} ≤ 2S' + 2` and `R = 7.2S'`, we have `‖s‖ + δ ≤ R`; so `R/δ`
bounds the `R/(R-‖s‖)` factor of the Cauchy estimate. -/
noncomputable def evdelta (r J : ℕ) (S : ℝ) : ℝ := 5 * (evSP r J S : ℝ)

/-- The exponent `U` of the circle bound (16) at level `J+1` in the even step: with `‖z‖ = R` and
`|s| ≤ 4S^{(J)}` the `(16)`-exponent `dhT* + 1.055SD + 1.008((‖z‖+|s‖)/2^{J+1})D + kum_{J+1}`
(with `T* = ξT^{(J)} = ξ^{r+1}T^{(J)}`) is at most this. -/
noncomputable def evU (r d h : ℕ) (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  (d : ℝ) * (h : ℝ) * (pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
    + 1.055 * (pS r d h : ℝ) * pD r d σ
    + 1.008 * ((evR r J (pS r d h : ℝ) + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)))
        / 2 ^ (J + 1)) * pD r d σ
    + 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ

/-- The exponent `V` of the Taylor bound (21) at level `J+1` in the even step: with `m ≤ T'` and
`|l| ≤ X`, `|s| ≤ 4S^{(J)}`, the `(21)`-exponent `dhT* + (1.133 − 9·2^r)SD
+ 1.01((|l|+|s|)/2^{J+1})D + kum_{J+1}` (with `T* = ξ^rT^{(J)} = ξ^{r+rJ}T`) is at most this. -/
noncomputable def evV (r d h : ℕ) (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  (d : ℝ) * (h : ℝ) * (pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
    + (1.133 - 9 * (2 : ℝ) ^ r) * (pS r d h : ℝ) * pD r d σ
    + 1.01 * (((evX r J (pS r d h : ℝ) : ℝ) +
          4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)) * pD r d σ
    + 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ

/-- `W` with `‖B'(s;X)^{T'+1}‖ ≤ e^{-W}`: from (23') for the lacunary product, with
`max(|s|,X) ≤ X + 2` and `R = 7.2S'`. -/
noncomputable def evW (r d h : ℕ) (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  (((evTp r J (pT r d σ : ℝ) + 1 : ℕ)) : ℝ) * (evX r J (pS r d h : ℝ) : ℝ)
    * Real.log (evR r J (pS r d h : ℝ) / ((evX r J (pS r d h : ℝ) : ℝ) + 2))

/-- `Y` with `sup_{C_l}‖B'(s;X)/B'(z;X)‖^{T'+1} ≤ e^Y`: from (25) with `η = 1/3` and
`max(1,|s|/X)^X ≤ e^2`. -/
noncomputable def evY (r d h : ℕ) (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  (((evTp r J (pT r d σ : ℝ) + 1 : ℕ)) : ℝ)
    * ((evX r J (pS r d h : ℝ) : ℝ) + 2 * Real.log (evX r J (pS r d h : ℝ) : ℝ) + 3)

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprod_circle -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `bprod_circle`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-- On `|z| = R` and `|k| < R` the factor `β(z;k) = R(z−k)/(R²−kz)` has modulus `1`:
substituting `R² = z\bar z` gives `R² − kz = z(\bar z − k)`, and `z ↦ \bar z` preserves the modulus,
so the denominator has modulus `R‖z−k‖`. The common factor `R‖z−k‖` is nonzero: `z = k` would force
`|k| = ‖z‖ = R`. -/
lemma bfac_norm_eq_one (R : ℝ) (k : ℤ) (z : ℂ) (hk : ((|k| : ℤ) : ℝ) < R) (hz : ‖z‖ = R) :
    ‖bfac R k z‖ = 1 := by
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ ((|k| : ℤ) : ℝ)) hk
  have hconjk : (starRingEnd ℂ) (k : ℂ) = (k : ℂ) := by
    have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.conj_ofReal]
  have hsub : z - (k : ℂ) ≠ 0 := by
    intro h
    have hz_eq : z = (k : ℂ) := sub_eq_zero.mp h
    have h3 : ‖(k : ℂ)‖ = ((|k| : ℤ) : ℝ) := by
      have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Int.cast_abs]
      simp
    have : R = ((|k| : ℤ) : ℝ) := by rw [← hz, hz_eq, h3]
    linarith
  have hzbar : z * (starRingEnd ℂ) z = ((R : ℂ) ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    ring
  have hstarnorm : ‖(starRingEnd ℂ) z - (k : ℂ)‖ = ‖z - (k : ℂ)‖ := by
    have : (starRingEnd ℂ) z - (k : ℂ) = (starRingEnd ℂ) (z - (k : ℂ)) := by
      rw [map_sub, hconjk]
    rw [this, Complex.norm_conj]
  have hden : (R : ℂ) ^ 2 - (k : ℂ) * z = z * ((starRingEnd ℂ) z - (k : ℂ)) := by
    rw [← hzbar]; ring
  rw [bfac, norm_div, norm_mul, hden, norm_mul, hstarnorm, hz]
  have hRnorm : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hRpos]
  rw [hRnorm]
  exact div_self (ne_of_gt (mul_pos hRpos (norm_pos_iff.mpr hsub)))

/-- `|k| ≤ X` for `k` in `{−X, …, X}`. -/
lemma abs_le_of_mem_Icc {k : ℤ} {X : ℕ} (hk : k ∈ Finset.Icc (-(X : ℤ)) X) :
    ((|k| : ℤ) : ℝ) ≤ (X : ℝ) := by
  rw [Finset.mem_Icc] at hk
  have h1 : (|k| : ℤ) ≤ (X : ℤ) := abs_le.mpr ⟨hk.1, hk.2⟩
  exact_mod_cast h1

/-- BW §18: `|β(z;k)| = 1` on `|z| = R` for `|k| < R`, hence `|B(z;X)| = |B'(z;X)| = 1` there. -/
theorem bprod_circle (R : ℝ) (X : ℕ) (hXR : (X : ℝ) < R) (z : ℂ) (hz : ‖z‖ = R) :
    ‖bprod R X z‖ = 1 ∧ ‖bprodOdd R X z‖ = 1 := by
  have hfac : ∀ k ∈ Finset.Icc (-(X : ℤ)) X, ‖bfac R k z‖ = 1 := fun k hk =>
    bfac_norm_eq_one R k z (lt_of_le_of_lt (abs_le_of_mem_Icc hk) hXR) hz
  constructor
  · rw [bprod, norm_prod]
    exact Finset.prod_eq_one fun k hk => hfac k hk
  · rw [bprodOdd, norm_prod]
    exact Finset.prod_eq_one fun k hk => hfac k (Finset.mem_of_mem_filter k hk)

end Work.BW

end

/- SOURCE: Submission.Work.BW.evenU_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric bound on the (16)-exponent `evU` of the even step (BW §19–20, pp. 57–58) at descent level `J`, in units of `S·D`.

Route: `evU r d h σ J = d·h·(ξ·(ξ^{rJ}·T)) + 1.055·S·D + 1.008·((R + 4·ξ^{-rJ}·S)/2^{J+1})·D + (0.044(J+1)/log(2rd))·S·D` with `S = pS r d h`, `D = pD r d σ`, `T = pT r d σ`, `ξ = pxi r`, `R = evR r J S = 7.2·evSP`, `evSP = ⌊2ξ^{-rJ}S⌋`.

* `d·h·ξ·ξ^{rJ}T ≤ 0.735·S·D`: `num_T` gives `d·h·T ≤ 0.735 S D`, and `ξ^{rJ+1} ≤ 1`.
* `R + 4ξ^{-rJ}S = 7.2·evSP + 4ξ^{-rJ}S ≤ 14.4ξ^{-rJ}S + 4ξ^{-rJ}S = 18.4ξ^{-rJ}S` since `evSP ≤ 2ξ^{-rJ}S`; dividing by `2^{J+1}` gives `9.2·ξ^{-rJ}/2^J = 9.2·(2ξ^r)^{-J} ≤ 9.2` (using `num_xi`'s `1.07 ≤ 2ξ^r`), so the term is `≤ 1.008·9.2 = 9.2736` in `S·D` units.
* `0.044(J+1)/log(2rd) ≤ 0.044·50 = 2.2` since `hJ : J+1 ≤ pI r d = ⌊50 log(2rd)⌋₊ ≤ 50 log(2rd)`.

Total `0.735 + 1.055 + 9.2736 + 2.2 = 13.2636 ≤ 13.27`. -/
theorem evenU_le {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d) :
    evU r d h σ J ≤ 13.27 * (pS r d h : ℝ) * pD r d σ := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (pS r d h : ℝ) := by rw [pS]; push_cast; positivity
  have hSnn : (0 : ℝ) ≤ (pS r d h : ℝ) := hSpos.le
  have hDpos : (0 : ℝ) < pD r d σ := pD_pos hr hd σ hσ
  have hDnn : (0 : ℝ) ≤ pD r d σ := hDpos.le
  have hTnn : (0 : ℝ) ≤ (pT r d σ : ℝ) := by positivity
  have hLpos : (0 : ℝ) < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hxipos : 0 < pxi r := by
    rw [pxi]
    have h : (0.536 : ℝ) / (r : ℝ) < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hxile1 : pxi r ≤ 1 := by
    rw [pxi]
    have h : (0 : ℝ) ≤ (0.536 : ℝ) / (r : ℝ) := by positivity
    linarith
  have hξ : pxi r * pxi r ^ (r * J) ≤ 1 := by
    have h1 : pxi r ^ (r * J) ≤ 1 := pow_le_one₀ hxipos.le hxile1
    calc pxi r * pxi r ^ (r * J) ≤ 1 * 1 :=
          mul_le_mul hxile1 h1 (pow_nonneg hxipos.le _) (by norm_num)
      _ = 1 := by ring
  -- Term 1: `d·h·(ξ·(ξ^{rJ}·T)) ≤ 0.735·S·D`
  have hT1 : (d : ℝ) * (h : ℝ) * (pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
      ≤ 0.735 * (pS r d h : ℝ) * pD r d σ := by
    have hstep : pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) ≤ (pT r d σ : ℝ) := by
      calc pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ))
          = (pxi r * pxi r ^ (r * J)) * (pT r d σ : ℝ) := by ring
        _ ≤ 1 * (pT r d σ : ℝ) := mul_le_mul_of_nonneg_right hξ hTnn
        _ = (pT r d σ : ℝ) := one_mul _
    have hdh : (0 : ℝ) ≤ (d : ℝ) * (h : ℝ) := by positivity
    calc (d : ℝ) * (h : ℝ) * (pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
        ≤ (d : ℝ) * (h : ℝ) * (pT r d σ : ℝ) := mul_le_mul_of_nonneg_left hstep hdh
      _ ≤ 0.735 * (pS r d h : ℝ) * pD r d σ := (num_T hr hd hh σ hσ).2.2.1
  -- `ξ^{-rJ} ≤ 2^J` (from `ξ^{-r} ≤ 1.87 ≤ 2`)
  have hβnn : (0 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) :=
    mul_nonneg (zpow_nonneg hxipos.le _) hSnn
  have hpow : pxi r ^ (-((r * J : ℕ) : ℤ)) ≤ (2 : ℝ) ^ J := by
    have hxir : pxi r ^ (-(r : ℤ)) ≤ 1.87 := (num_xi hr).1
    have hxir_nn : (0 : ℝ) ≤ pxi r ^ (-(r : ℤ)) := zpow_nonneg hxipos.le _
    have key : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (-(r : ℤ))) ^ J := by
      rw [show -((r * J : ℕ) : ℤ) = -(r : ℤ) * (J : ℤ) by push_cast; ring]
      rw [zpow_mul, zpow_natCast]
    rw [key]
    calc (pxi r ^ (-(r : ℤ))) ^ J ≤ 1.87 ^ J := pow_le_pow_left₀ hxir_nn hxir J
      _ ≤ (2 : ℝ) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have hbeta_div : pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) / (2 : ℝ) ^ (J + 1)
      ≤ (pS r d h : ℝ) / 2 := by
    have hmul : pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)
        ≤ (2 : ℝ) ^ J * (pS r d h : ℝ) :=
      mul_le_mul_of_nonneg_right hpow hSnn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
    calc pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) / (2 : ℝ) ^ (J + 1)
        ≤ ((2 : ℝ) ^ J * (pS r d h : ℝ)) / (2 : ℝ) ^ (J + 1) := by
          rw [div_le_div_iff_of_pos_right h2pos]; exact hmul
      _ = (pS r d h : ℝ) / 2 := by
          rw [pow_succ]
          rw [mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ J ≠ 0)]
  -- Term 3: `1.008·((R + 4ξ^{-rJ}S)/2^{J+1})·D ≤ 9.2736·S·D`
  have hT3 : 1.008 * ((evR r J (pS r d h : ℝ)
        + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / (2 : ℝ) ^ (J + 1))
        * pD r d σ ≤ 9.2736 * (pS r d h : ℝ) * pD r d σ := by
    have he_le : (evSP r J (pS r d h : ℝ) : ℝ)
        ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by
      rw [evSP]
      exact Nat.floor_le (mul_nonneg (by norm_num) hβnn)
    have hnum : evR r J (pS r d h : ℝ)
        + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))
        ≤ 18.4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by
      simp only [evR]
      linarith [he_le]
    have hratio : (evR r J (pS r d h : ℝ)
        + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / (2 : ℝ) ^ (J + 1)
        ≤ 9.2 * (pS r d h : ℝ) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
      calc (evR r J (pS r d h : ℝ)
            + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / (2 : ℝ) ^ (J + 1)
          ≤ (18.4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / (2 : ℝ) ^ (J + 1) := by
            rw [div_le_div_iff_of_pos_right h2pos]; exact hnum
        _ = 18.4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) / (2 : ℝ) ^ (J + 1)) := by
            ring
        _ ≤ 18.4 * ((pS r d h : ℝ) / 2) := mul_le_mul_of_nonneg_left hbeta_div (by norm_num)
        _ = 9.2 * (pS r d h : ℝ) := by ring
    calc 1.008 * ((evR r J (pS r d h : ℝ)
            + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / (2 : ℝ) ^ (J + 1))
            * pD r d σ
        ≤ 1.008 * (9.2 * (pS r d h : ℝ)) * pD r d σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) hDnn
      _ = 9.2736 * (pS r d h : ℝ) * pD r d σ := by ring
  -- Term 4: `(0.044(J+1)/log(2rd))·S·D ≤ 2.2·S·D`
  have hJle : ((J + 1 : ℕ) : ℝ) ≤ 50 * Real.log (2 * r * d) := by
    have h1 : (J + 1 : ℕ) ≤ ⌊50 * Real.log (2 * r * d)⌋₊ := by simpa only [pI] using hJ
    have h2 : ((J + 1 : ℕ) : ℝ) ≤ (⌊50 * Real.log (2 * r * d)⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊50 * Real.log (2 * r * d)⌋₊ : ℝ) ≤ 50 * Real.log (2 * r * d) :=
      Nat.floor_le (by linarith [hLpos])
    linarith
  have hcL : ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) ≤ 50 := by
    rw [div_le_iff₀ hLpos]; exact hJle
  have hT4 : 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
      ≤ 2.2 * (pS r d h : ℝ) * pD r d σ := by
    calc 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
        = 0.044 * (((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d))
            * ((pS r d h : ℝ) * pD r d σ) := by ring
      _ ≤ 0.044 * 50 * ((pS r d h : ℝ) * pD r d σ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hSnn hDnn)
          exact mul_le_mul_of_nonneg_left hcL (by norm_num)
      _ = 2.2 * (pS r d h : ℝ) * pD r d σ := by ring
  -- Sum the four term bounds.
  have hXD : (0 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ := mul_nonneg hSnn hDnn
  have hcoef : (0.735 + 1.055 + 9.2736 + 2.2) * ((pS r d h : ℝ) * pD r d σ)
      ≤ 13.27 * ((pS r d h : ℝ) * pD r d σ) :=
    mul_le_mul_of_nonneg_right (by norm_num) hXD
  simp only [evU]
  linarith [hT1, hT3, hT4, hcoef]

end Work.BW

end

/- SOURCE: Submission.Work.BW.evenW_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

namespace Work.BW

/-- Auxiliary arithmetic lemma (isolated so that `nlinarith` never has to see the floors and
casts): under the six numeric hypotheses collected in `evenW_ge`, the product
`(m+1)·(2k)·L` dominates `13.4·S·D`. -/
private lemma bwLocal496_evenW_arith {A u S D P ξr k m L : ℝ}
    (hTp : A ≤ m + 1) (hXu : 4*u*S - 2 ≤ 2*k) (h4u : 0 ≤ 4*u*S - 2)
    (hA_low : 6.297 * P * D ≤ A) (hA_up : A ≤ 6.3 * D) (hPuv : P * u = ξr) (hPu1 : P ≤ 1)
    (hDnn : 0 ≤ D) (hSnn : 0 ≤ S) (hξr : 0.535 ≤ ξr) (hSD : 12.6 * D ≤ 0.0208 * S * D)
    (hm0 : 0 ≤ m) (hL : 1 ≤ L) :
    13.4 * S * D ≤ (m + 1) * (2 * k) * L := by
  have hmp1 : 0 ≤ m + 1 := by linarith
  have h2k : 0 ≤ 2*k := by linarith [h4u, hXu]
  have e1 : A * (4*u*S - 2) ≤ (m+1)*(2*k) := mul_le_mul hTp hXu h4u hmp1
  have e2 : (m+1)*(2*k) ≤ (m+1)*(2*k)*L := by
    have h := mul_le_mul_of_nonneg_left hL (mul_nonneg hmp1 h2k)
    simpa using h
  have hAlg : 6.297 * P * D * (4*u*S - 2) = 25.188 * ξr * S * D - 12.594 * P * D := by
    rw [← hPuv]; ring
  have hb1 : 6.297 * P * D * (4*u*S - 2) ≤ A * (4*u*S - 2) :=
    mul_le_mul_of_nonneg_right hA_low h4u
  have hPle : 12.594 * P * D ≤ 12.6 * D := by nlinarith [hPu1, hDnn]
  have hb2 : 25.188 * ξr * S * D - 12.6 * D ≤ 6.297 * P * D * (4*u*S - 2) := by
    rw [hAlg]; linarith [hPle]
  have hb3 : 13.4 * S * D ≤ 25.188 * ξr * S * D - 12.6 * D := by
    nlinarith [hξr, hSD, hSnn, hDnn, mul_nonneg hSnn hDnn]
  linarith [e1, e2, hb1, hb2, hb3]

/-- Numeric lower bound for the lacunary-product term `evW` of the even step (BW §19, (23'), pp. 57–58), in units of `S·D`.

`evW r d h σ J = (T'+1)·X·log(R/(X+2))` with `T' = evTp r J T = ⌊(1−ξ)ξ^r·ξ^{rJ}T⌋`, `X = evX = 2·evSP`, `evSP = ⌊2ξ^{-rJ}S⌋`, `R = 7.2·evSP`, `S = pS r d h`, `D = pD r d σ`, `T = pT r d σ`, `ξ = pxi r`.

Route. Let `u = ξ^{-rJ} ≥ 1`, `A = (1−ξ)ξ^rξ^{rJ}T`, so `T' = ⌊A⌋ > A − 1`, i.e. `T'+1 > A`.
* `num_T`: `(1−ξ)T ≥ 6.297 D`, hence `A ≥ 6.297·ξ^{r(J+1)}·D`; also `(1−ξ)T ≤ 6.3D` hence `A ≤ 6.3ξ^{r(J+1)}D ≤ 6.3D`.
* `evSP > 2uS − 1`, so `X = 2·evSP > 4uS − 2`.
* `num_T`: `S ≥ 608`; with `u ≥ 1` this gives `evSP ≥ 1216`, hence `R/(X+2) = 7.2·evSP/(2·evSP+2) ≥ 7.2·1216/2434 = 3.597 ≥ e`, so `log(R/(X+2)) ≥ 1` (use `Real.exp_one_lt_three` and `Real.le_log_iff_exp_le`).
* Therefore `evW > A·(4uS−2) ≥ 6.297ξ^{r(J+1)}D·(4uS−2) = 25.188·ξ^r·S·D − 2A ≥ 25.188·ξ^r·S·D − 12.6·D`.
* `num_xi`: `ξ^r ≥ 0.535`, so `25.188·0.535 = 13.4756`, and `12.6·D ≤ 0.0756·S·D` because `6.3·2/608 = 0.0207 ≤ 0.0756` and `S ≥ 608`. -/
theorem evenW_ge {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d) :
    13.4 * (pS r d h : ℝ) * pD r d σ ≤ evW r d h σ J := by
  -- ## basic numeric facts about the parameters
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hξpos : 0 < pxi r := by
    have h : (0.536:ℝ)/r < 1 := by rw [div_lt_one hr0]; linarith
    rw [pxi]; linarith
  have hξle1 : pxi r ≤ 1 := by
    have h : (0:ℝ) < 0.536/r := div_pos (by norm_num) hr0
    rw [pxi]; linarith
  have hξnn : 0 ≤ pxi r := le_of_lt hξpos
  have h1mξ : 0 ≤ 1 - pxi r := by linarith
  -- ## `num_T`, `num_xi` (their conclusions get rewritten by the `set`s below)
  obtain ⟨hTl0, hTu0, _hdhT0, hS608⟩ := num_T hr hd hh σ hσ
  obtain ⟨_hu187, hξr0535, _hξrm1, _hξj, _hb107⟩ := num_xi hr
  -- ## unfold `evW` and introduce abbreviations for its ingredients
  unfold evW evTp evX evSP evR
  set S : ℝ := (pS r d h : ℝ) with hSdef
  set D : ℝ := pD r d σ with hDdef
  set T : ℝ := (pT r d σ : ℝ) with hTdef
  set u : ℝ := pxi r ^ (-((r*J:ℕ):ℤ)) with hudef
  set k : ℕ := ⌊2 * (u * S)⌋₊ with hkdef
  set A : ℝ := (1 - pxi r) * pxi r ^ r * (pxi r ^ (r*J) * T) with hAdef
  set m : ℕ := ⌊A⌋₊ with hmdef
  -- ## `num_T` in the abbreviated language
  have hSnn : 0 ≤ S := by rw [hSdef]; positivity
  have hS608' : (608:ℝ) ≤ S := hS608
  have hTnn : 0 ≤ T := by rw [hTdef]; positivity
  have hDnn : 0 ≤ D := by rw [hDdef]; linarith [pD_ge_one hr hd σ hσ]
  have hTl : 6.297 * D ≤ (1 - pxi r) * T := hTl0
  have hTu : (1 - pxi r) * T ≤ 6.3 * D := hTu0
  -- ## powers of `ξ`
  have hPeq : pxi r ^ (r * (J+1)) = pxi r ^ (r*J) * pxi r ^ r := by
    rw [Nat.mul_succ, pow_add]
  have hAT : (1 - pxi r) * T * (pxi r ^ (r*(J+1))) = A := by rw [hAdef, hPeq]; ring
  have hPle1 : pxi r ^ (r*(J+1)) ≤ 1 := pow_le_one₀ hξnn hξle1
  have hPnn : 0 ≤ pxi r ^ (r*(J+1)) := pow_nonneg hξnn _
  -- ## bounds on `A`
  have hA_low : 6.297 * (pxi r ^ (r*(J+1))) * D ≤ A := by
    have h1 : 6.297 * D * (pxi r ^ (r*(J+1))) ≤ (1 - pxi r) * T * (pxi r ^ (r*(J+1))) :=
      mul_le_mul_of_nonneg_right hTl hPnn
    rw [hAT] at h1
    nlinarith [h1]
  have hA_up : A ≤ 6.3 * D := by
    have h1 : (1 - pxi r) * T * (pxi r ^ (r*(J+1))) ≤ 6.3 * D * 1 :=
      mul_le_mul hTu hPle1 hPnn (by linarith [hDnn])
    rw [hAT, mul_one] at h1
    exact h1
  -- ## bounds on `u`
  have huz : pxi r ^ (-((r*J:ℕ):ℤ)) = (pxi r ^ (r*J))⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hu1 : 1 ≤ u := by
    rw [hudef, huz]
    exact (one_le_inv₀ (pow_pos hξpos (r*J))).mpr (pow_le_one₀ hξnn hξle1)
  have hPuv : pxi r ^ (r*(J+1)) * u = pxi r ^ r := by
    rw [hudef, huz, hPeq]
    have hAne : pxi r ^ (r*J) ≠ 0 := pow_ne_zero _ (ne_of_gt hξpos)
    calc (pxi r ^ (r*J) * pxi r ^ r) * (pxi r ^ (r*J))⁻¹
        = pxi r ^ r * ((pxi r ^ (r*J)) * (pxi r ^ (r*J))⁻¹) := by ring
      _ = pxi r ^ r * 1 := by rw [mul_inv_cancel₀ hAne]
      _ = pxi r ^ r := by ring
  -- ## floor facts: `T' = evTp r J T` and `X = evX r J S`
  have hTp : A ≤ (m:ℝ) + 1 := by
    have h := Nat.lt_floor_add_one A
    rw [← hmdef] at h
    exact le_of_lt h
  have hZ1216 : (1216:ℝ) ≤ 2 * (u * S) := by nlinarith [hu1, hS608']
  have hk1216 : 1216 ≤ k := by rw [hkdef]; exact Nat.le_floor hZ1216
  have hkR5 : (5:ℝ) ≤ (k:ℝ) := by
    have h : (5:ℕ) ≤ k := le_trans (by norm_num) hk1216
    exact_mod_cast h
  have hXu : 4*u*S - 2 ≤ 2*(k:ℝ) := by
    have h := Nat.lt_floor_add_one (2 * (u*S))
    rw [← hkdef] at h
    linarith
  have h4u : 0 ≤ 4*u*S - 2 := by nlinarith [hu1, hS608']
  -- ## the logarithmic factor is at least `1`
  have hden : (0:ℝ) < 2*(k:ℝ) + 2 := by positivity
  have hratio3 : (3:ℝ) ≤ 7.2 * (k:ℝ) / (2*(k:ℝ) + 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [hkR5]
  have hexp3 : Real.exp 1 ≤ 7.2 * (k:ℝ) / (2*(k:ℝ) + 2) :=
    le_trans (le_of_lt Real.exp_one_lt_three) hratio3
  have hlog : 1 ≤ Real.log (7.2 * (k:ℝ) / (2*(k:ℝ) + 2)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp3
    rwa [Real.log_exp] at h
  -- ## `12.6·D ≤ 0.0208·S·D` from `S ≥ 608`
  have hSD : 12.6 * D ≤ 0.0208 * S * D := by
    have h1 : (12.6:ℝ) ≤ 0.0208 * S := by nlinarith [hS608']
    nlinarith [h1, hDnn]
  -- ## reconcile the casts in the goal and apply the arithmetic lemma
  have hcast1 : (((m + 1 : ℕ) : ℝ)) = (m:ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have hcast2 : (((2 * k : ℕ) : ℝ)) = 2 * (k:ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast1, hcast2]
  exact bwLocal496_evenW_arith (A := A) (u := u) (S := S) (D := D) (P := pxi r ^ (r*(J+1)))
    (ξr := pxi r ^ r) (k := (k:ℝ)) (m := (m:ℝ))
    (L := Real.log (7.2 * (k:ℝ) / (2*(k:ℝ) + 2)))
    hTp hXu h4u hA_low hA_up hPuv hPle1 hDnn hSnn hξr0535 hSD
    (Nat.cast_nonneg m) hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.pxi_ratio_eight_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `r ≥ 2` and any `J`, the negative-power ratio
`8 · ξ^{-rJ} / 2^{J+1} ≤ 4`, where `ξ = pxi r = 1 - 0.536/r ∈ (0,1)`.

Route: `ξ^{-r} ≤ 1.87 ≤ 2` (`num_xi`), hence `ξ^{-rJ} = (ξ^{-r})^J ≤ 2^J`;
then `8 · ξ^{-rJ} / 2^{J+1} ≤ 8 · 2^J / (2^J · 2) = 4`. -/
theorem pxi_ratio_eight_le {r : ℕ} (hr : 2 ≤ r) (J : ℕ) :
    8 * pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ (J + 1) ≤ 4 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hxipos : 0 < pxi r := by
    rw [pxi]
    have h : (0.536 : ℝ) / (r : ℝ) < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  -- `ξ^{-rJ} ≤ 2^J`, from `ξ^{-r} ≤ 1.87 ≤ 2`
  have hpow : pxi r ^ (-((r * J : ℕ) : ℤ)) ≤ (2 : ℝ) ^ J := by
    have hxir : pxi r ^ (-(r : ℤ)) ≤ 1.87 := (num_xi hr).1
    have hxir_nn : (0 : ℝ) ≤ pxi r ^ (-(r : ℤ)) := zpow_nonneg hxipos.le _
    have key : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (-(r : ℤ))) ^ J := by
      rw [show -((r * J : ℕ) : ℤ) = -(r : ℤ) * (J : ℤ) by push_cast; ring]
      rw [zpow_mul, zpow_natCast]
    rw [key]
    calc (pxi r ^ (-(r : ℤ))) ^ J ≤ 1.87 ^ J := pow_le_pow_left₀ hxir_nn hxir J
      _ ≤ (2 : ℝ) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
  have hstep : 8 * pxi r ^ (-((r * J : ℕ) : ℤ)) / (2 : ℝ) ^ (J + 1)
      ≤ 8 * (2 : ℝ) ^ J / (2 : ℝ) ^ (J + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) h2pos.le
  have heq : 8 * (2 : ℝ) ^ J / (2 : ℝ) ^ (J + 1) = 4 := by
    rw [pow_succ]
    field_simp
    norm_num
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.evenV_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `evX r J S = 2·evSP r J S = 2·⌊2ξ^{-rJ}S⌋ ≤ 4ξ^{-rJ}S` for `S ≥ 0` (only `⌊x⌋ ≤ x`). -/
private lemma bwLocal498_evX_le_four_mul_aux {r J : ℕ} (hr : 2 ≤ r) {S : ℝ} (hS : 0 ≤ S) :
    (evX r J S : ℝ) ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) := by
  have hxipos : 0 < pxi r := pxi_pos hr
  have hpowpos : 0 < pxi r ^ (-((r * J : ℕ) : ℤ)) := zpow_pos hxipos _
  have hnn : (0 : ℝ) ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) :=
    mul_nonneg (by norm_num) (mul_nonneg hpowpos.le hS)
  have hfloor : ((evSP r J S : ℕ) : ℝ) ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) := by
    have h := Nat.floor_le hnn
    simpa only [evSP] using h
  calc (evX r J S : ℝ) = 2 * ((evSP r J S : ℕ) : ℝ) := by rw [evX]; push_cast; ring
    _ ≤ 2 * (2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)) := by linarith
    _ = 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) := by ring

/-- Numeric bound on the (21)-exponent `evV` of the even step at descent level `J`, in units of `S·D`.

`evV r d h σ J = d·h·(ξ^r·(ξ^{rJ}·T)) + (1.133 − 9·2^r)·S·D + 1.01·((X + 4ξ^{-rJ}S)/2^{J+1})·D + (0.044(J+1)/log(2rd))·S·D`, with `X = evX = 2·evSP ≤ 4ξ^{-rJ}S`, `S = pS r d h`, `D = pD r d σ`, `T = pT r d σ`, `ξ = pxi r`.

Route: `d·h·ξ^rξ^{rJ}T ≤ 0.735 S D` (`num_T` and `ξ^{r(J+1)} ≤ 1`); `X + 4ξ^{-rJ}S ≤ 8ξ^{-rJ}S`, so the third term is `≤ 1.01·4·(2ξ^r)^{-J}·S·D ≤ 4.04 S D` (`num_xi`: `1.07 ≤ 2ξ^r`); the last is `≤ 2.2 S D` as in `evenU_le`. Total `0.735 + 1.133 + 4.04 + 2.2 = 8.108 ≤ 8.11`. -/
theorem evenV_le {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d) :
    evV r d h σ J ≤ (8.11 - 9 * (2:ℝ)^r) * (pS r d h : ℝ) * pD r d σ := by
  have hS0 : (0 : ℝ) ≤ (pS r d h : ℝ) := by positivity
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD0 : (0 : ℝ) ≤ pD r d σ := le_of_lt hDpos
  have hSD : (0 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ := mul_nonneg hS0 hD0
  -- ## Term 1: `d·h·ξ^r·ξ^{rJ}·T ≤ 0.735·S·D`
  obtain ⟨_, _, hdhT, _⟩ := num_T hr hd hh σ hσ
  have hξ0 : (0 : ℝ) ≤ pxi r := le_of_lt (pxi_pos hr)
  have hξ1 : pxi r ≤ 1 := pxi_le_one r
  have hξr : pxi r ^ r ≤ 1 := pow_le_one₀ hξ0 hξ1
  have hξrJ : pxi r ^ (r * J) ≤ 1 := pow_le_one₀ hξ0 hξ1
  have hT0 : (0 : ℝ) ≤ (pT r d σ : ℝ) := by positivity
  have hprod : pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) ≤ (pT r d σ : ℝ) := by
    have h1 : pxi r ^ (r * J) * (pT r d σ : ℝ) ≤ 1 * (pT r d σ : ℝ) :=
      mul_le_mul_of_nonneg_right hξrJ hT0
    have h2 : pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ))
        ≤ pxi r ^ r * (1 * (pT r d σ : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hξ0 r)
    have h3 : pxi r ^ r * (1 * (pT r d σ : ℝ)) ≤ 1 * (1 * (pT r d σ : ℝ)) :=
      mul_le_mul_of_nonneg_right hξr (by positivity)
    linarith [h2, h3]
  have hkey1 : (d : ℝ) * (h : ℝ) * (pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
      ≤ 0.735 * (pS r d h : ℝ) * pD r d σ := by
    have hdh : (0 : ℝ) ≤ (d : ℝ) * (h : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hprod hdh
    linarith [hstep, hdhT]
  -- ## Term 3: `1.01·((X + 4ξ^{-rJ}S)/2^{J+1})·D ≤ 4.04·S·D`
  have hX4 : (evX r J (pS r d h : ℝ) : ℝ)
      ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) :=
    bwLocal498_evX_le_four_mul_aux hr hS0
  have h8u : 8 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) / 2 ^ (J + 1)
      ≤ 4 * (pS r d h : ℝ) := by
    have hratio := pxi_ratio_eight_le hr J
    have hmul := mul_le_mul_of_nonneg_right hratio hS0
    calc 8 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) / 2 ^ (J + 1)
        = (8 * pxi r ^ (-((r * J : ℕ) : ℤ)) / 2 ^ (J + 1)) * (pS r d h : ℝ) := by ring
      _ ≤ 4 * (pS r d h : ℝ) := hmul
  have hA : ((evX r J (pS r d h : ℝ) : ℝ)
        + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)
      ≤ 4 * (pS r d h : ℝ) := by
    have h8 : (evX r J (pS r d h : ℝ) : ℝ)
          + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))
        ≤ 8 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by linarith [hX4]
    have hp : (0 : ℝ) < 2 ^ (J + 1) := by positivity
    calc ((evX r J (pS r d h : ℝ) : ℝ)
            + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)
        ≤ 8 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) / 2 ^ (J + 1) :=
          div_le_div_of_nonneg_right h8 hp.le
      _ ≤ 4 * (pS r d h : ℝ) := h8u
  have hkey3 : 1.01 * (((evX r J (pS r d h : ℝ) : ℝ)
            + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)) * pD r d σ
      ≤ 4.04 * (pS r d h : ℝ) * pD r d σ := by
    have h1 : 1.01 * (((evX r J (pS r d h : ℝ) : ℝ)
            + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1))
        ≤ 4.04 * (pS r d h : ℝ) := by
      have hmulA := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1.01)
      nlinarith [hmulA]
    have hmul := mul_le_mul_of_nonneg_right h1 hD0
    calc 1.01 * (((evX r J (pS r d h : ℝ) : ℝ)
              + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)) * pD r d σ
        = (1.01 * (((evX r J (pS r d h : ℝ) : ℝ)
              + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1))) * pD r d σ :=
          by ring
      _ ≤ (4.04 * (pS r d h : ℝ)) * pD r d σ := hmul
      _ = 4.04 * (pS r d h : ℝ) * pD r d σ := by ring
  -- ## Term 4: `0.044(J+1)/log(2rd)·S·D ≤ 2.2·S·D`
  have hLpos : (0 : ℝ) < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hJle : ((J + 1 : ℕ) : ℝ) ≤ (pI r d : ℝ) := by exact_mod_cast hJ
  have hpIle : (pI r d : ℝ) ≤ 50 * Real.log (2 * r * d) := by
    have h0 : (0 : ℝ) ≤ 50 * Real.log (2 * r * d) := by
      linarith [log_2rd_ge hr hd]
    simpa only [pI] using Nat.floor_le h0
  have hcoef : 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) ≤ 2.2 := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hJle, hpIle]
  have hkey4 : 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
      ≤ 2.2 * (pS r d h : ℝ) * pD r d σ := by
    calc 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
        = (0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d)) * ((pS r d h : ℝ) * pD r d σ) :=
          by ring
      _ ≤ 2.2 * ((pS r d h : ℝ) * pD r d σ) := mul_le_mul_of_nonneg_right hcoef hSD
      _ = 2.2 * (pS r d h : ℝ) * pD r d σ := by ring
  -- ## Assembly
  have hsum : 0.735 * ((pS r d h : ℝ) * pD r d σ)
      + (1.133 - 9 * (2 : ℝ) ^ r) * ((pS r d h : ℝ) * pD r d σ)
      + 4.04 * ((pS r d h : ℝ) * pD r d σ)
      + 2.2 * ((pS r d h : ℝ) * pD r d σ)
      ≤ (8.11 - 9 * (2 : ℝ) ^ r) * ((pS r d h : ℝ) * pD r d σ) := by
    nlinarith [hSD]
  unfold evV
  linarith [hkey1, hkey3, hkey4, hsum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.evY_term2_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numerical bound: `log 2432 ≤ 8`, proved from the exponential series. -/
private lemma bwLocal499_log2432_le_eight : Real.log 2432 ≤ 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2432)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 15
  have hsum : (2432 : ℝ) ≤
      Finset.sum (Finset.range 15) (fun i => (8 : ℝ) ^ i / Nat.factorial i) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- The tangent-line bound for the logarithm: `log x ≤ log a - 1 + x/a`. -/
private lemma bwLocal499_log_le_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ Real.log a - 1 + x / a := by
  have hxa : 0 < x / a := div_pos hx ha
  have h : a * (x / a) = x := by field_simp
  have hmul := Real.log_mul (ne_of_gt ha) (ne_of_gt hxa)
  rw [h] at hmul
  have h2 : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos hxa
  linarith

theorem evY_term2_bound {S D u xi : ℝ} (hS : 608 ≤ S) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hxi : 0 < xi) (hxi2 : xi ≤ 0.732) :
    6.3 * xi * D * (2 * Real.log (4 * u * S) + 3) / u ≤ 0.15 * S * D := by
  have hu0 : 0 < u := by linarith
  have harg : 0 < 4 * u * S := by positivity
  -- bound `log (4 u S)` by the tangent line of `log` at `2432`
  have htang : Real.log (4 * u * S) ≤ Real.log 2432 - 1 + (4 * u * S) / 2432 :=
    bwLocal499_log_le_tangent harg (by norm_num)
  have hAup : 2 * Real.log (4 * u * S) + 3 ≤ 17 + 8 * u * S / 2432 := by
    have := bwLocal499_log2432_le_eight
    linarith
  -- divide by `u ≥ 1`
  have hnum : (2 * Real.log (4 * u * S) + 3) / u ≤ 17 + 8 * S / 2432 := by
    have h1 : (2 * Real.log (4 * u * S) + 3) / u ≤ (17 + 8 * u * S / 2432) / u :=
      div_le_div_of_nonneg_right hAup (le_of_lt hu0)
    have h2 : (17 + 8 * u * S / 2432) / u = 17 / u + 8 * S / 2432 := by
      field_simp
    have h3 : 17 / u ≤ 17 := by
      rw [div_le_iff₀ hu0]
      nlinarith
    linarith [h2 ▸ h1, h3]
  have hAnonneg : 0 ≤ (2 * Real.log (4 * u * S) + 3) / u := by
    have hlogpos : 0 ≤ Real.log (4 * u * S) := Real.log_nonneg (by nlinarith)
    positivity
  -- `6.3 xi A ≤ 6.3 * 0.732 * A ≤ ...`
  have hstep1 : 6.3 * xi * ((2 * Real.log (4 * u * S) + 3) / u) ≤
      6.3 * 0.732 * ((2 * Real.log (4 * u * S) + 3) / u) := by
    have := mul_le_mul_of_nonneg_right hxi2 hAnonneg
    nlinarith [this]
  have hstep2 : 6.3 * 0.732 * ((2 * Real.log (4 * u * S) + 3) / u) ≤
      (11529 / 2500 : ℝ) * (17 + 8 * S / 2432) := by
    have hc : (6.3 * 0.732 : ℝ) = 11529 / 2500 := by norm_num
    rw [hc]
    exact mul_le_mul_of_nonneg_left hnum (by norm_num)
  have hstep3 : (11529 / 2500 : ℝ) * (17 + 8 * S / 2432) ≤ 0.15 * S := by nlinarith
  have hmain : 6.3 * xi * ((2 * Real.log (4 * u * S) + 3) / u) ≤ 0.15 * S := by linarith
  -- multiply by `D ≥ 0`
  have hDmul := mul_le_mul_of_nonneg_right hmain hD
  calc 6.3 * xi * D * (2 * Real.log (4 * u * S) + 3) / u
      = 6.3 * xi * ((2 * Real.log (4 * u * S) + 3) / u) * D := by ring
    _ ≤ 0.15 * S * D := hDmul

end Work.BW

end

/- SOURCE: Submission.Work.BW.evY_term4_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem evY_term4_bound {S D u : ℝ} (hS : 608 ≤ S) (hD : 262144 ≤ D) (hu : 1 ≤ u)
    (huD : u ≤ D) :
    2 * Real.log (4 * u * S) + 3 ≤ 0.04 * S * D := by
  have hSpos : (0:ℝ) < S := by linarith
  have hDpos : (0:ℝ) < D := by linarith
  have hupos : (0:ℝ) < u := by linarith
  have h4uSpos : (0:ℝ) < 4 * u * S := by positivity
  have hle : 4 * u * S ≤ 4 * D * S := by nlinarith [hSpos, huD]
  have hlogmono : Real.log (4 * u * S) ≤ Real.log (4 * D * S) :=
    Real.log_le_log h4uSpos hle
  have hsplit : Real.log (4 * D * S) = Real.log (4 * D) + Real.log S := by
    rw [show (4:ℝ) * D * S = (4 * D) * S by ring, Real.log_mul]
    · exact ne_of_gt (by positivity : (0:ℝ) < 4 * D)
    · exact ne_of_gt hSpos
  have hlog4D : Real.log (4 * D) ≤ 4 * D - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogS : Real.log S ≤ S := Real.log_le_self (le_of_lt hSpos)
  have h1 : 2 * Real.log (4 * D) + 3 ≤ 0.02 * S * D := by
    have hS' : (12.16:ℝ) ≤ 0.02 * S := by linarith
    have hDnn : (0:ℝ) ≤ D := le_of_lt hDpos
    have hstep : (12.16:ℝ) * D ≤ 0.02 * S * D := by
      calc (12.16:ℝ) * D ≤ (0.02 * S) * D := mul_le_mul_of_nonneg_right hS' hDnn
        _ = 0.02 * S * D := by ring
    have h8 : 2 * Real.log (4 * D) + 3 ≤ 8 * D + 1 := by linarith
    have h816 : (8:ℝ) * D + 1 ≤ 12.16 * D := by linarith
    linarith
  have h2 : 2 * Real.log S ≤ 0.02 * S * D := by
    have hD2 : (2:ℝ) ≤ 0.02 * D := by linarith
    have hSnn : (0:ℝ) ≤ S := le_of_lt hSpos
    have hstep : 2 * S ≤ 0.02 * S * D := by
      calc 2 * S ≤ (0.02 * D) * S := mul_le_mul_of_nonneg_right hD2 hSnn
        _ = 0.02 * S * D := by ring
    linarith
  calc 2 * Real.log (4 * u * S) + 3
      ≤ 2 * Real.log (4 * D * S) + 3 := by linarith
    _ = 2 * (Real.log (4 * D) + Real.log S) + 3 := by rw [hsplit]
    _ = (2 * Real.log (4 * D) + 3) + 2 * Real.log S := by ring
    _ ≤ 0.02 * S * D + 0.02 * S * D := by linarith
    _ = 0.04 * S * D := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.evenY_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 1000000

/-- `D ≥ 262144 ≥ 2·4·32³`: from `pD_low` and `r ≥ 2`, `d ≥ 1`, `log(2rd) ≥ 4/3 ≥ 1`. -/
private lemma bwLocal501_pD_ge_262144 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (262144 : ℝ) ≤ pD r d σ := by
  have hDlow := pD_low hr hd σ hσ
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hrr : (4 : ℝ) ≤ (r : ℝ) ^ r := by
    have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ (r : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hr2 2
    have h2 : (r : ℝ) ^ (2 : ℕ) ≤ (r : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (r : ℝ) ^ (2 : ℕ) := h1
      _ ≤ (r : ℝ) ^ r := h2
  have h32 : (32768 : ℝ) ≤ (32 : ℝ) ^ (r + 1) := by
    have h1 : (32 : ℝ) ^ (3 : ℕ) ≤ (32 : ℝ) ^ (r + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (32 : ℝ) ^ (3 : ℕ) = 32768 := by norm_num
    linarith [h1, h3]
  have hA : (262144 : ℝ) ≤ 2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1) := by
    have h1 : (8 : ℝ) ≤ 2 * (r : ℝ) ^ r := by linarith
    have hX : (0 : ℝ) ≤ 2 * (r : ℝ) ^ r := by linarith
    have h := mul_le_mul h1 h32 (by norm_num : (0 : ℝ) ≤ 32768) hX
    norm_num at h
    exact h
  have hlog : (1 : ℝ) ≤ (d : ℝ) * Real.log (2 * r * d) := by
    have hL : (1 : ℝ) ≤ Real.log (2 * r * d) := by have := log_2rd_ge hr hd; linarith
    have := mul_le_mul hd1 hL (by norm_num : (0 : ℝ) ≤ 1) hd0.le
    simpa using this
  have hprod : (262144 : ℝ)
      ≤ (2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1)) * ((d : ℝ) * Real.log (2 * r * d)) := by
    have hX : (0 : ℝ) ≤ 2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1) := by linarith
    have hY : (0 : ℝ) ≤ (d : ℝ) * Real.log (2 * r * d) := by linarith
    calc (262144 : ℝ) = 262144 * 1 := by ring
      _ ≤ (2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1)) * ((d : ℝ) * Real.log (2 * r * d)) :=
          mul_le_mul hA hlog (by norm_num) hX
  have heq : 2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1) * (d : ℝ) * Real.log (2 * r * d)
      = (2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1)) * ((d : ℝ) * Real.log (2 * r * d)) := by ring
  linarith [hDlow, hprod, heq]

/-- Numeric bound on the (25)-term `evY` of the even step at descent level `J`, in units of `S·D`.

`evY r d h σ J = (T'+1)·(X + 2·log X + 3)` with `T' = evTp r J T = ⌊(1−ξ)ξ^rξ^{rJ}T⌋`, `X = evX = 2·evSP`, `evSP = ⌊2ξ^{-rJ}S⌋`, `S = pS r d h`, `D = pD r d σ`, `T = pT r d σ`, `ξ = pxi r`. Hypothesis `hnd : ∃j, 2^J ≤ pDj r d σ j` (non-degeneracy) is used through `pDj ≤ D/r`, i.e. `2^J ≤ D/r`, which with `1.07 ≤ 2ξ^r` (`num_xi`) gives `u := ξ^{-rJ} ≤ D/r`.

Route. `T' ≤ A := (1−ξ)ξ^rξ^{rJ}T ≤ 6.3ξ^r·D/u` (`num_T`), `X ≤ 4uS`.
* `(T'+1)X ≤ (6.3ξ^rD/u + 1)·4uS = 25.2ξ^r·S·D + 4uS` and `4uS ≤ (4/r)SD ≤ 2SD`.
* `(T'+1)(2log X + 3) ≤ (6.3ξ^rD/u + 1)(2log(4uS) + 3)`. Divide by `SD`: `6.3ξ^r(2log(4uS)+3)/(uS) + (2log(4uS)+3)/(SD)`. For `u ≥ 1`, `(2log(4uS)+3)/u ≤ 2log(4S)+3` (using `log u ≤ u−1`); and `u ≤ D` handles the second. Now `S ≥ 608` (`num_T`) makes `6.3(2log(4S)+3)/S ≤ 6.3(2log(2432)+3)/608 = 0.1927`, and `(2log(4S)+3)/(SD) + 2/S ≤ 0.004`. So the total is `≤ (25.2·ξ^r + 2.197)·S·D ≤ (25.2·ξ^r + 2.2)·S·D`.

Note `hnd` is genuinely needed (without it `4uS` is not bounded by `SD`). -/
theorem evenY_le {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d)
    (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r d σ j : ℝ)) :
    evY r d h σ J ≤ (25.2 * pxi r ^ r + 2.2) * (pS r d h : ℝ) * pD r d σ := by
  -- basic facts about `ξ = pxi r`
  have hxipos : 0 < pxi r := by
    rw [pxi]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < r := by linarith
    have : (0.536 : ℝ) / r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hxile1 : pxi r ≤ 1 := by
    rw [pxi]
    have : (0 : ℝ) ≤ 0.536 / (r : ℝ) := by positivity
    linarith
  have hxipow : pxi r ^ r ≤ 0.732 := by
    have h1 := (num_xi hr).2.2.1
    calc pxi r ^ r ≤ pxi r ^ (r - 1) :=
          pow_le_pow_of_le_one (le_of_lt hxipos) hxile1 (Nat.sub_le r 1)
      _ ≤ 0.732 := h1
  have hnum := num_T hr hd hh σ hσ
  have hT2 : (1 - pxi r) * (pT r d σ : ℝ) ≤ 6.3 * pD r d σ := hnum.2.1
  have hS608 : (608 : ℝ) ≤ (pS r d h : ℝ) := hnum.2.2.2
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD262 : (262144 : ℝ) ≤ pD r d σ := bwLocal501_pD_ge_262144 hr hd σ hσ
  -- unfold `evY` and abbreviate
  simp only [evY]
  set xi : ℝ := pxi r ^ r with hxi_def
  set u : ℝ := pxi r ^ (-((r * J : ℕ) : ℤ)) with hu_def
  set S : ℝ := (pS r d h : ℝ) with hS_def
  set D : ℝ := pD r d σ with hD_def
  have hu_def' : u = pxi r ^ (-((r * J : ℕ) : ℤ)) := hu_def
  have hS_def' : S = (pS r d h : ℝ) := hS_def
  have hD_def' : D = pD r d σ := hD_def
  -- `ξ^r` facts
  have hxipos' : 0 < xi := by rw [hxi_def]; positivity
  have hxinn : 0 ≤ xi := le_of_lt hxipos'
  have hxipow' : xi ≤ 0.732 := by rw [hxi_def]; exact hxipow
  -- `D`, `S` nonnegativity
  have hDnn : 0 ≤ D := by rw [hD_def]; exact le_of_lt hDpos
  have hDpp : 0 < D := by rw [hD_def]; exact hDpos
  have hSnn : 0 ≤ S := by rw [hS_def]; linarith
  have hS608' : (608 : ℝ) ≤ S := by rw [hS_def]; exact hS608
  have hD262' : (262144 : ℝ) ≤ D := by rw [hD_def]; exact hD262
  -- `u` facts
  have hu_pos : 0 < u := by
    rw [hu_def', zpow_neg]
    exact inv_pos.mpr (pow_pos hxipos _)
  have hu1 : 1 ≤ u := by
    rw [hu_def']
    have hu_eq : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hu_eq]
    exact (one_le_inv₀ (pow_pos hxipos _)).mpr (pow_le_one₀ (le_of_lt hxipos) hxile1)
  have hu2 : u ≤ D / 2 := by
    have hu_le_2J : u ≤ (2 : ℝ) ^ J := by
      rw [hu_def']
      have hu_eq : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hu_eq]
      have hpowpos : 0 < pxi r ^ (r * J) := pow_pos hxipos _
      have hxi07 : 1.07 ≤ 2 * pxi r ^ r := (num_xi hr).2.2.2.2
      have h1 : 1 ≤ (2 * pxi r ^ r) ^ J := one_le_pow₀ (by linarith)
      have h2 : (2 * pxi r ^ r) ^ J = 2 ^ J * (pxi r ^ r) ^ J := by rw [mul_pow]
      have h3 : pxi r ^ (r * J) = (pxi r ^ r) ^ J := by rw [pow_mul]
      have h4 : 1 ≤ 2 ^ J * pxi r ^ (r * J) := by rw [h3, ← h2]; exact h1
      rw [inv_le_iff_one_le_mul₀ hpowpos]
      exact h4
    obtain ⟨j, hj⟩ := hnd
    have hDjr := pDj_le_r hr hd σ hσ j
    have hDJ : (2 : ℝ) ^ J ≤ D / r := by rw [hD_def]; exact le_trans hj hDjr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hle : D / r ≤ D / 2 := div_le_div_of_nonneg_left hDnn (by norm_num) hr2
    linarith [hu_le_2J, hDJ, hle]
  -- `T' + 1` bound
  have hTp1 : ((evTp r J (pT r d σ : ℝ) + 1 : ℕ) : ℝ) ≤ 6.3 * xi * D / u + 1 := by
    have hu_eq : u = (pxi r ^ (r * J))⁻¹ := by
      rw [hu_def', zpow_neg, zpow_natCast]
    have hxiJu : pxi r ^ (r * J) * u = 1 := by
      rw [hu_eq, mul_inv_cancel₀ (ne_of_gt (pow_pos hxipos _))]
    have h1mxi : 0 < 1 - pxi r := by
      rw [pxi]
      have hr0 : (0 : ℝ) < r := by linarith [show (2 : ℝ) ≤ r from by exact_mod_cast hr]
      have : (0 : ℝ) < 0.536 / r := by positivity
      linarith
    have hA : 0 ≤ (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) := by
      have : 0 < pxi r ^ (r * J) := pow_pos hxipos _
      positivity
    have hfloor := Nat.floor_le hA
    have hkey : (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ))
        ≤ 6.3 * xi * D / u := by
      rw [le_div_iff₀ hu_pos]
      have hXeq : (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) * u
          = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) := by
        calc (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) * u
            = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) * (pxi r ^ (r * J) * u) := by ring
          _ = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) * 1 := by rw [hxiJu]
          _ = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) := by ring
      rw [hXeq, hxi_def, hD_def]
      have hstep : (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) ≤ 6.3 * pxi r ^ r * pD r d σ := by
        have hxirnn : (0 : ℝ) ≤ pxi r ^ r := by positivity
        have := mul_le_mul_of_nonneg_left hT2 hxirnn
        nlinarith [this]
      exact hstep
    have hTp_le : ((evTp r J (pT r d σ : ℝ) : ℕ) : ℝ)
        ≤ (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)) := hfloor
    rw [Nat.cast_add, Nat.cast_one]
    linarith [hTp_le, hkey]
  -- `X` bound
  have hXb : ((evX r J S : ℕ) : ℝ) + 2 * Real.log ((evX r J S : ℕ) : ℝ) + 3
      ≤ 4 * u * S + (2 * Real.log (4 * u * S) + 3) := by
    have harg : (0 : ℝ) ≤ 2 * (u * S) := by positivity
    have hfloor : ((evSP r J S : ℕ) : ℝ) ≤ 2 * (u * S) := by
      rw [evSP, ← hu_def']
      exact Nat.floor_le harg
    have hXeq : ((evX r J S : ℕ) : ℝ) = 2 * ((evSP r J S : ℕ) : ℝ) := by
      simp only [evX]; push_cast; ring
    have hXle : ((evX r J S : ℕ) : ℝ) ≤ 4 * u * S := by rw [hXeq]; linarith [hfloor]
    have hge : 1216 ≤ evSP r J S := by
      rw [evSP, ← hu_def']
      have hu0 : (0 : ℝ) ≤ u := le_of_lt hu_pos
      have hmul : (1 : ℝ) * 608 ≤ u * S := mul_le_mul hu1 hS608' (by norm_num) hu0
      have hgoal : (1216 : ℝ) ≤ 2 * (u * S) := by nlinarith [hmul]
      exact Nat.le_floor hgoal
    have hXge : 1 ≤ ((evX r J S : ℕ) : ℝ) := by
      rw [hXeq]
      have hgeR : (1216 : ℝ) ≤ (evSP r J S : ℝ) := by exact_mod_cast hge
      linarith [hgeR]
    have hlog : Real.log ((evX r J S : ℕ) : ℝ) ≤ Real.log (4 * u * S) :=
      Real.log_le_log (by linarith [hXge]) hXle
    linarith [hXle, hlog]
  have hXge1 : 1 ≤ ((evX r J S : ℕ) : ℝ) := by
    have hXeq : ((evX r J S : ℕ) : ℝ) = 2 * ((evSP r J S : ℕ) : ℝ) := by
      simp only [evX]; push_cast; ring
    rw [hXeq]
    have hge : 1216 ≤ evSP r J S := by
      rw [evSP, ← hu_def']
      have hu0 : (0 : ℝ) ≤ u := le_of_lt hu_pos
      have hmul : (1 : ℝ) * 608 ≤ u * S := mul_le_mul hu1 hS608' (by norm_num) hu0
      have hgoal : (1216 : ℝ) ≤ 2 * (u * S) := by nlinarith [hmul]
      exact Nat.le_floor hgoal
    have hgeR : (1216 : ℝ) ≤ (evSP r J S : ℝ) := by exact_mod_cast hge
    linarith [hgeR]
  -- the two numeric helpers
  have h2b : 6.3 * xi * D * (2 * Real.log (4 * u * S) + 3) / u ≤ 0.15 * S * D :=
    evY_term2_bound hS608' hDnn hu1 hxipos' hxipow'
  have h4b : 2 * Real.log (4 * u * S) + 3 ≤ 0.04 * S * D :=
    evY_term4_bound hS608' hD262' hu1 (by linarith [hu2])
  -- assembly
  have hCnn : 0 ≤ ((evX r J S : ℕ) : ℝ) + 2 * Real.log ((evX r J S : ℕ) : ℝ) + 3 := by
    have := Real.log_nonneg hXge1
    linarith
  have hB1nn : 0 ≤ 6.3 * xi * D / u + 1 := by
    have : 0 ≤ 6.3 * xi * D / u := by positivity
    linarith
  have hstep1 : ((evTp r J (pT r d σ : ℝ) + 1 : ℕ) : ℝ)
        * (((evX r J S : ℕ) : ℝ) + 2 * Real.log ((evX r J S : ℕ) : ℝ) + 3)
      ≤ (6.3 * xi * D / u + 1) * (4 * u * S + (2 * Real.log (4 * u * S) + 3)) :=
    mul_le_mul hTp1 hXb hCnn hB1nn
  have h4uS : 4 * u * S ≤ 2 * S * D := by nlinarith [hu2, hSnn]
  have hexp : (6.3 * xi * D / u + 1) * (4 * u * S + (2 * Real.log (4 * u * S) + 3))
      = 25.2 * xi * S * D + 6.3 * xi * D * (2 * Real.log (4 * u * S) + 3) / u
        + 4 * u * S + (2 * Real.log (4 * u * S) + 3) := by
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    field_simp
    ring
  calc ((evTp r J (pT r d σ : ℝ) + 1 : ℕ) : ℝ)
        * (((evX r J S : ℕ) : ℝ) + 2 * Real.log ((evX r J S : ℕ) : ℝ) + 3)
      ≤ (6.3 * xi * D / u + 1) * (4 * u * S + (2 * Real.log (4 * u * S) + 3)) := hstep1
    _ = 25.2 * xi * S * D + 6.3 * xi * D * (2 * Real.log (4 * u * S) + 3) / u
          + 4 * u * S + (2 * Real.log (4 * u * S) + 3) := hexp
    _ ≤ 25.2 * xi * S * D + 0.15 * S * D + 2 * S * D + 0.04 * S * D := by
          linarith [h2b, h4uS, h4b]
    _ ≤ (25.2 * xi + 2.2) * S * D := by
          have hSD : 0 ≤ S * D := mul_nonneg hSnn hDnn
          nlinarith [hSD]

end Work.BW

end

/- SOURCE: Submission.Work.BW.evenXlog_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 1000000

/-- The `log(X·(T'+1))` term of the ℐ-condition of the even step is dominated by `S·D`.

`X = evX r J S = 2·evSP`, `T' = evTp r J T`, `S = pS r d h`, `D = pD r d σ`, `T = pT r d σ`, `ξ = pxi r`. Hypothesis `hnd : ∃j, 2^J ≤ pDj r d σ j` is used through `u := ξ^{-rJ} ≤ D/r`.

Route. `u ≥ 1`, `X ≤ 4uS`, `T'+1 ≤ 6.3ξ^rD/u + 1`, so `X(T'+1) ≤ 25.2ξ^rSD + 4uS ≤ (25.2 + 2)SD = 27.2·S·D`. Also `S ≥ 608` (`num_T`) and `D ≥ 1` (`pD_ge_one`), so `SD ≥ 108.8`.
Then `log(X(T'+1)) ≤ 2√(X(T'+1)) ≤ 2√(27.2·SD)` where `log y ≤ 2√y` follows from `Real.log_le_sub_one_of_pos` applied to `√y`. Finally `2√(27.2·SD) ≤ SD` because `SD ≥ 4·27.2 = 108.8`. -/
theorem evenXlog_le {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d)
    (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r d σ j : ℝ)) :
    Real.log ((evX r J (pS r d h : ℝ) : ℝ) * (((evTp r J (pT r d σ : ℝ)) + 1 : ℕ) : ℝ))
      ≤ (pS r d h : ℝ) * pD r d σ := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hxi_pos : 0 < pxi r := by
    rw [pxi]
    have h : (0.536 : ℝ) / r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hxi_le1 : pxi r ≤ 1 := by
    rw [pxi]
    have h : (0 : ℝ) ≤ (0.536 : ℝ) / r := by positivity
    linarith
  have hxi_ne : pxi r ≠ 0 := ne_of_gt hxi_pos
  have hS608 : (608 : ℝ) ≤ (pS r d h : ℝ) := (num_T hr hd hh σ hσ).2.2.2
  have hD1 : (1 : ℝ) ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hDnn : (0 : ℝ) ≤ pD r d σ := le_of_lt hDpos
  have hSnn : (0 : ℝ) ≤ (pS r d h : ℝ) := by linarith
  have hUpos : (0 : ℝ) < pxi r ^ (-(((r*J : ℕ)) : ℤ)) := zpow_pos hxi_pos _
  have hUnn : (0 : ℝ) ≤ pxi r ^ (-(((r*J : ℕ)) : ℤ)) := le_of_lt hUpos
  have hUne : pxi r ^ (-(((r*J : ℕ)) : ℤ)) ≠ 0 := ne_of_gt hUpos
  have hUeq : pxi r ^ (-(((r*J : ℕ)) : ℤ)) = (pxi r ^ (-(r:ℤ)))^J := by
    have h : (((r*J : ℕ)) : ℤ) = (r : ℤ) * (J : ℤ) := by push_cast; ring
    have h2 : -(((r*J : ℕ)) : ℤ) = (-(r : ℤ)) * (J : ℤ) := by rw [h]; ring
    rw [h2, zpow_mul, zpow_natCast]
  have hUge1 : 1 ≤ pxi r ^ (-(((r*J : ℕ)) : ℤ)) := by
    rw [hUeq]
    have hxr1 : pxi r ^ r ≤ 1 := pow_le_one₀ (le_of_lt hxi_pos) hxi_le1
    have hxrpos : 0 < pxi r ^ r := pow_pos hxi_pos r
    have hinv : 1 ≤ (pxi r ^ (-(r:ℤ))) := by
      rw [zpow_neg, zpow_natCast]
      exact (one_le_inv₀ hxrpos).mpr hxr1
    exact one_le_pow₀ hinv
  have hUle2J : pxi r ^ (-(((r*J : ℕ)) : ℤ)) ≤ (2 : ℝ)^J := by
    rw [hUeq]
    have hb : pxi r ^ (-(r:ℤ)) ≤ 2 := by have := (num_xi hr).1; linarith
    have hb0 : 0 ≤ pxi r ^ (-(r:ℤ)) := le_of_lt (zpow_pos hxi_pos _)
    exact pow_le_pow_left₀ hb0 hb J
  obtain ⟨j, hj⟩ := hnd
  have hUle : pxi r ^ (-(((r*J : ℕ)) : ℤ)) ≤ pD r d σ / r := by
    have h1 := pDj_le_r hr hd σ hσ j
    have h2 : (2 : ℝ)^J ≤ pD r d σ / r := le_trans hj h1
    linarith [hUle2J, h2]
  have hXle : (evX r J (pS r d h : ℝ) : ℝ) ≤ 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) := by
    have hq : (0 : ℝ) ≤ 2 * (pxi r ^ (-(((r*J : ℕ)) : ℤ)) * (pS r d h : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg hUnn hSnn)
    have hfloor := Nat.floor_le hq
    have hevSP : (evSP r J (pS r d h : ℝ) : ℝ)
        ≤ 2 * (pxi r ^ (-(((r*J : ℕ)) : ℤ)) * (pS r d h : ℝ)) := hfloor
    have hevX : (evX r J (pS r d h : ℝ) : ℝ) = 2 * (evSP r J (pS r d h : ℝ) : ℝ) := by
      simp only [evX]; push_cast; ring
    rw [hevX]; nlinarith [hevSP]
  have hTpu : (evTp r J (pT r d σ : ℝ) : ℝ) * pxi r ^ (-(((r*J : ℕ)) : ℤ))
      ≤ 6.3 * pD r d σ * pxi r ^ r := by
    have hq : (0 : ℝ) ≤ (1 - pxi r) * pxi r ^ r * (pxi r ^ (r*J) * (pT r d σ : ℝ)) := by
      have h1 : (0 : ℝ) ≤ 1 - pxi r := by linarith
      have h2 : (0 : ℝ) < pxi r ^ r := pow_pos hxi_pos r
      have h3 : (0 : ℝ) < pxi r ^ (r*J) := pow_pos hxi_pos (r*J)
      positivity
    have hfloor := Nat.floor_le hq
    have hpoweq : pxi r ^ (r*J) * pxi r ^ (-(((r*J : ℕ)) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hxi_ne]
      simp
    have h1 : (evTp r J (pT r d σ : ℝ) : ℝ) * pxi r ^ (-(((r*J : ℕ)) : ℤ))
        ≤ (1 - pxi r) * pxi r ^ r * (pxi r ^ (r*J) * (pT r d σ : ℝ))
            * pxi r ^ (-(((r*J : ℕ)) : ℤ)) :=
      mul_le_mul_of_nonneg_right hfloor hUnn
    have h2 : (1 - pxi r) * pxi r ^ r * (pxi r ^ (r*J) * (pT r d σ : ℝ))
            * pxi r ^ (-(((r*J : ℕ)) : ℤ))
        = (1 - pxi r) * (pT r d σ : ℝ) * pxi r ^ r := by
      calc (1 - pxi r) * pxi r ^ r * (pxi r ^ (r*J) * (pT r d σ : ℝ))
                * pxi r ^ (-(((r*J : ℕ)) : ℤ))
          = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ)
              * (pxi r ^ (r*J) * pxi r ^ (-(((r*J : ℕ)) : ℤ))) := by ring
        _ = (1 - pxi r) * pxi r ^ r * (pT r d σ : ℝ) * 1 := by rw [hpoweq]
        _ = (1 - pxi r) * (pT r d σ : ℝ) * pxi r ^ r := by ring
    have hTle : (1 - pxi r) * (pT r d σ : ℝ) ≤ 6.3 * pD r d σ := (num_T hr hd hh σ hσ).2.1
    have hxirnn : (0 : ℝ) ≤ pxi r ^ r := pow_nonneg (le_of_lt hxi_pos) r
    have h3 : (1 - pxi r) * (pT r d σ : ℝ) * pxi r ^ r ≤ 6.3 * pD r d σ * pxi r ^ r :=
      mul_le_mul_of_nonneg_right hTle hxirnn
    rw [h2] at h1
    linarith [h1, h3]
  -- ============ assembly ============
  have hTp_le : (evTp r J (pT r d σ : ℝ) : ℝ)
      ≤ 6.3 * pD r d σ * pxi r ^ r / pxi r ^ (-(((r*J : ℕ)) : ℤ)) := by
    rw [le_div_iff₀ hUpos]; exact hTpu
  have hTp1 : (evTp r J (pT r d σ : ℝ) : ℝ) + 1
      ≤ 6.3 * pD r d σ * pxi r ^ r / pxi r ^ (-(((r*J : ℕ)) : ℤ)) + 1 := by linarith
  have hPle1 : (evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1)
      ≤ 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) *
          (6.3 * pD r d σ * pxi r ^ r / pxi r ^ (-(((r*J : ℕ)) : ℤ)) + 1) := by
    apply mul_le_mul hXle hTp1
    · positivity
    · exact mul_nonneg (mul_nonneg (by norm_num) hUnn) hSnn
  have hexpand : 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) *
        (6.3 * pD r d σ * pxi r ^ r / pxi r ^ (-(((r*J : ℕ)) : ℤ)) + 1)
      = 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ
        + 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) := by
    have hUinv : pxi r ^ (-(((r*J : ℕ)) : ℤ)) * (pxi r ^ (-(((r*J : ℕ)) : ℤ)))⁻¹ = 1 :=
      mul_inv_cancel₀ hUne
    calc 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) *
            (6.3 * pD r d σ * pxi r ^ r / pxi r ^ (-(((r*J : ℕ)) : ℤ)) + 1)
        = 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) *
              (6.3 * pD r d σ * pxi r ^ r * (pxi r ^ (-(((r*J : ℕ)) : ℤ)))⁻¹)
            + 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) := by
          rw [div_eq_mul_inv, mul_add, mul_one]
      _ = 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ
            + 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) := by
          have hc : 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ)
                * (6.3 * pD r d σ * pxi r ^ r * (pxi r ^ (-(((r*J : ℕ)) : ℤ)))⁻¹)
              = 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ := by
            calc 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ)
                    * (6.3 * pD r d σ * pxi r ^ r * (pxi r ^ (-(((r*J : ℕ)) : ℤ)))⁻¹)
                = 4 * (pS r d h : ℝ) * (6.3 * pD r d σ * pxi r ^ r)
                    * (pxi r ^ (-(((r*J : ℕ)) : ℤ)) * (pxi r ^ (-(((r*J : ℕ)) : ℤ)))⁻¹) := by ring
              _ = 4 * (pS r d h : ℝ) * (6.3 * pD r d σ * pxi r ^ r) * 1 := by rw [hUinv]
              _ = 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ := by ring
          linarith [hc]
  have h25 : 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ
      ≤ 25.2 * (pS r d h : ℝ) * pD r d σ := by
    have hxr1 : pxi r ^ r ≤ 1 := pow_le_one₀ (le_of_lt hxi_pos) hxi_le1
    have hnn : (0 : ℝ) ≤ 25.2 * (pS r d h : ℝ) * pD r d σ :=
      mul_nonneg (mul_nonneg (by norm_num) hSnn) hDnn
    have := mul_le_mul_of_nonneg_left hxr1 hnn
    nlinarith [this]
  have hUlehalf : pxi r ^ (-(((r*J : ℕ)) : ℤ)) ≤ pD r d σ / 2 := by
    have h := div_le_div_of_nonneg_left hDnn (by norm_num : (0 : ℝ) < 2) hr2
    linarith [hUle, h]
  have h4US : 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ)
      ≤ 2 * (pS r d h : ℝ) * pD r d σ := by
    have h4S : (0 : ℝ) ≤ 4 * (pS r d h : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_left hUlehalf h4S
    nlinarith [h]
  have hPle : (evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1)
      ≤ 27.2 * (pS r d h : ℝ) * pD r d σ := by
    calc (evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1)
        ≤ _ := hPle1
      _ = 25.2 * pxi r ^ r * (pS r d h : ℝ) * pD r d σ
          + 4 * (pxi r ^ (-(((r*J : ℕ)) : ℤ))) * (pS r d h : ℝ) := hexpand
      _ ≤ 27.2 * (pS r d h : ℝ) * pD r d σ := by linarith [h25, h4US]
  have hXge2 : 2 ≤ (evX r J (pS r d h : ℝ) : ℝ) := by
    have h2US : (1 : ℝ) ≤ 2 * (pxi r ^ (-(((r*J : ℕ)) : ℤ)) * (pS r d h : ℝ)) := by
      have h := mul_le_mul hUge1 hS608 (by norm_num : (0 : ℝ) ≤ 608) hUnn
      nlinarith [h]
    have hge1 : 1 ≤ evSP r J (pS r d h : ℝ) := by
      apply Nat.le_floor
      simpa using h2US
    have hevX : (evX r J (pS r d h : ℝ) : ℝ) = 2 * (evSP r J (pS r d h : ℝ) : ℝ) := by
      simp only [evX]; push_cast; ring
    have hge1' : (1 : ℝ) ≤ (evSP r J (pS r d h : ℝ) : ℝ) := by exact_mod_cast hge1
    rw [hevX]; linarith
  have hPpos : 0 < (evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1) := by
    apply mul_pos
    · linarith [hXge2]
    · have hTpnn : (0 : ℝ) ≤ (evTp r J (pT r d σ : ℝ) : ℝ) := Nat.cast_nonneg _; linarith
  have hlog_le : Real.log ((evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1))
      ≤ 2 * Real.sqrt ((evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1)) := by
    have hPnn : 0 ≤ (evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1) :=
      le_of_lt hPpos
    have hspos : 0 < Real.sqrt ((evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1)) :=
      Real.sqrt_pos.mpr hPpos
    have h1 := Real.log_le_sub_one_of_pos hspos
    have h2 := Real.log_sqrt hPnn
    have h3 := Real.sqrt_nonneg ((evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1))
    linarith [h1, h2, h3]
  have hsqrt_le : 2 * Real.sqrt ((evX r J (pS r d h : ℝ) : ℝ) * ((evTp r J (pT r d σ : ℝ) : ℝ) + 1))
      ≤ 2 * Real.sqrt (27.2 * (pS r d h : ℝ) * pD r d σ) := by
    have h := Real.sqrt_le_sqrt hPle
    linarith [h]
  have hfinal : 2 * Real.sqrt (27.2 * (pS r d h : ℝ) * pD r d σ)
      ≤ (pS r d h : ℝ) * pD r d σ := by
    have hz : (108.8 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ := by nlinarith [hS608, hD1]
    have hz0 : (0 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ := by linarith
    have hkey : 27.2 * (pS r d h : ℝ) * pD r d σ
        ≤ ((pS r d h : ℝ) * pD r d σ / 2)^2 := by
      nlinarith [hz, hz0, mul_nonneg (by linarith : (0 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ - 108.8) hz0]
    have h := (Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ (pS r d h : ℝ) * pD r d σ / 2)).mpr hkey
    linarith [h]
  have hcast : (((evTp r J (pT r d σ : ℝ)) + 1 : ℕ) : ℝ)
      = (evTp r J (pT r d σ : ℝ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [hlog_le, hsqrt_le, hfinal]

end Work.BW

end

/- SOURCE: Submission.Work.BW.even_step_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The two numerical conditions of the even step (BW pp. 57–58), for all `r ≥ 2`, `d ≥ 1`, `h ≥ 19`, `σ_j ≥ 1/d` and all levels `J` with `J+1 ≤ I = ⌊50 log(2rd)⌋` in the non-degenerate regime `∃j, 2^J ≤ D_j`:

* (𝒥-part) `log(R/δ) + U - W < -log 2`: `R = 7.2S'`, `δ = 5S'`, `U` the `(16)`-exponent at level `J+1` and `W = (T'+1)X log(R/(X+2))` the `(23')`-bound for the lacunary product `B'(·;X)`, `X = 2S'`;
* (ℐ-part) `log(X(T'+1)) + log(η/(κ-η)) + V + Y < -log 2`: `V` the `(21)`-exponent at level `J+1` and `Y = (T'+1)(X + 2log X + 3)` the `(25)`-bound for `B'`.

The non-degeneracy hypothesis enters only through `q = ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r ≤ 1/r ≤ 1/2`, which absorbs the `+1` in `T'+1` (the term `ξ^{-rJ}S/(SD)` of `X/(SD)`); without it the ℐ-part fails for large `J`. Checked numerically (over `r ≤ 30`, `d ≤ 10`, `h ≤ 10^3`, `σ_j ≥ 1/d`, all admissible `J`): worst margins `-6.38 SD` and `-16.8 SD`. -/
theorem even_step_arith {r d h : ℕ} {σ : Fin r → ℝ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) (hJ : J + 1 ≤ pI r d)
    (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r d σ j : ℝ)) :
    Real.log (evR r J (pS r d h : ℝ) / evdelta r J (pS r d h : ℝ)) + evU r d h σ J - evW r d h σ J
        < -Real.log 2 ∧
      Real.log ((evX r J (pS r d h : ℝ) : ℝ) * (((evTp r J (pT r d σ : ℝ)) + 1 : ℕ) : ℝ))
        + Real.log ((1 / 3) / (1 - 1 / 3)) + evV r d h σ J + evY r d h σ J < -Real.log 2 := by
  have hUle := evenU_le hr hd hh hσ J hJ
  have hWge := evenW_ge hr hd hh hσ J hJ
  have hVle := evenV_le hr hd hh hσ J hJ
  have hYle := evenY_le hr hd hh hσ J hJ hnd
  have hXlog := evenXlog_le hr hd hh hσ J hJ hnd
  have hS608 : (608:ℝ) ≤ (pS r d h : ℝ) := (num_T hr hd hh σ hσ).2.2.2
  have hD1 : (1:ℝ) ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hS0 : (0:ℝ) ≤ (pS r d h : ℝ) := by linarith
  have hD0 : (0:ℝ) < pD r d σ := by linarith
  have hSDpos : (0:ℝ) < (pS r d h : ℝ) * pD r d σ := mul_pos (by linarith) hD0
  have hSD608 : (608:ℝ) ≤ (pS r d h : ℝ) * pD r d σ := by
    calc (608:ℝ) = 608 * 1 := by ring
      _ ≤ (pS r d h : ℝ) * pD r d σ := mul_le_mul hS608 hD1 (by norm_num) hS0
  have hpx : (0:ℝ) < pxi r := pxi_pos hr
  have hxi_inv : (1:ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have h1 : pxi r ^ (r*J) ≤ 1 := pow_le_one₀ hpx.le (pxi_le_one r)
    have h0 : 0 < pxi r ^ (r*J) := pow_pos hpx (r*J)
    exact (one_le_div h0).mpr h1
  have hxi_inv0 : (0:ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := le_trans (by norm_num) hxi_inv
  have hSP1216 : (1216:ℝ) ≤ (evSP r J (pS r d h : ℝ) : ℝ) := by
    have hfloor : (1216:ℕ) ≤ evSP r J (pS r d h : ℝ) := by
      apply Nat.le_floor
      have h4 : (1:ℝ) * 608 ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) :=
        mul_le_mul hxi_inv hS608 (by norm_num) hxi_inv0
      norm_num at h4 ⊢
      nlinarith [h4]
    exact_mod_cast hfloor
  have hSPpos : (0:ℝ) < (evSP r J (pS r d h : ℝ) : ℝ) := by linarith
  have hlog1 : Real.log (evR r J (pS r d h : ℝ) / evdelta r J (pS r d h : ℝ)) ≤ 1 := by
    have hne : (evSP r J (pS r d h : ℝ) : ℝ) ≠ 0 := ne_of_gt hSPpos
    have hratio : evR r J (pS r d h : ℝ) / evdelta r J (pS r d h : ℝ) = 7.2 / 5 := by
      simp only [evR, evdelta]
      exact mul_div_mul_right (7.2) 5 hne
    rw [hratio]
    refine (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 7.2/5)).mpr ?_
    have hexp : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have : (7.2/5:ℝ) ≤ 2 := by norm_num
    linarith
  constructor
  · have hSDbig : (1.7:ℝ) < (13.4 - 13.27) * ((pS r d h : ℝ) * pD r d σ) := by
      have h1 : (13.4 - 13.27 : ℝ) = 0.13 := by norm_num
      rw [h1]
      have h2 : (0.13:ℝ) * 608 ≤ 0.13 * ((pS r d h : ℝ) * pD r d σ) :=
        mul_le_mul_of_nonneg_left hSD608 (by norm_num)
      linarith
    have hgoal : (13.4 - 13.27) * ((pS r d h : ℝ) * pD r d σ)
        = 13.4 * (pS r d h : ℝ) * pD r d σ - 13.27 * (pS r d h : ℝ) * pD r d σ := by ring
    nlinarith [hUle, hWge, hlog1, hSDbig, hgoal, Real.log_two_lt_d9]
  · have hhalf : Real.log ((1 / 3) / (1 - 1 / 3)) = -Real.log 2 := by
      have h : (1/3 : ℝ) / (1 - 1/3) = (2:ℝ)⁻¹ := by norm_num
      rw [h, Real.log_inv]
    rw [hhalf]
    have hr1 : 1 ≤ r := by omega
    have hxir : pxi r ^ r ≤ 0.732 := by
      have h := (num_xi hr).2.2.1
      calc pxi r ^ r = pxi r ^ ((r-1)+1) := by rw [Nat.sub_add_cancel hr1]
        _ = pxi r ^ (r-1) * pxi r := by rw [pow_succ]
        _ ≤ 0.732 * 1 := mul_le_mul h (pxi_le_one r) hpx.le (by norm_num)
        _ = 0.732 := by ring
    have h2r : (4:ℝ) ≤ (2:ℝ)^r := by
      calc (4:ℝ) = (2:ℝ)^2 := by norm_num
        _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
    have hx25 : 25.2 * pxi r ^ r ≤ 25.2 * 0.732 := mul_le_mul_of_nonneg_left hxir (by norm_num)
    have h29 : 9 * (4:ℝ) ≤ 9 * (2:ℝ)^r := mul_le_mul_of_nonneg_left h2r (by norm_num)
    have hcoef : (8.11 - 9 * (2:ℝ)^r) + (25.2 * pxi r ^ r + 2.2) + 1 < 0 := by nlinarith [hx25, h29]
    have hsum : evV r d h σ J + evY r d h σ J
        + Real.log ((evX r J (pS r d h : ℝ) : ℝ) * (((evTp r J (pT r d σ : ℝ)) + 1 : ℕ) : ℝ))
        ≤ ((8.11 - 9 * (2:ℝ)^r) + (25.2 * pxi r ^ r + 2.2) + 1) * ((pS r d h : ℝ) * pD r d σ) := by
      nlinarith [hVle, hYle, hXlog]
    have hneg : ((8.11 - 9 * (2:ℝ)^r) + (25.2 * pxi r ^ r + 2.2) + 1) * ((pS r d h : ℝ) * pD r d σ) < 0 :=
      mul_neg_of_neg_of_pos hcoef hSDpos
    linarith [hsum, hneg]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est1415_gap -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- From `e^x · 2 ≤ e^y` deduce `x < y` (used to strip the exponentials in the BW (14)/(15)
comparison). -/
private lemma bwLocal504_lt_of_exp_mul_two_le_exp {x y : ℝ} (h : Real.exp x * 2 ≤ Real.exp y) : x < y := by
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hlt : Real.exp x < Real.exp y := by linarith
  exact (Real.exp_lt_exp).1 hlt

/-- BW (14) vs (15), the quantitative side of the `g ≠ 0 ⟹ f ≠ 0` bridge: the `(15)`-exponent
`A = ln(p) − (logHeight p + (1−1/d)(dhT* + 0.204SD) + 1.007(|s|/2^J)D + kum_J)` strictly exceeds the
`(14)`-exponent `B = ln(p) + hT* + (0.205/d + 1.01(|s|/2^J)/S − 9·2^r)SD`, for `T* ≤ T`,
`J ≤ I = ⌊50log(2rd)⌋` and `|s|/2^J ≤ 4S`. Indeed
`A − B = (9·2^r − 0.204 − 0.001/d)SD − logHeight p − dhT* − kum_J − (1.007 + 1.01/S)(|s|/2^J)D` and
one bounds `logHeight p ≤ 0.85SD` (12), `dhT* ≤ 0.735SD` (with `T* ≤ T = acT`), `kum_J ≤ 2.2SD`
(from `J ≤ I`), and `(1.007 + 1.01/S)(|s|/2^J)D ≤ 1.007·4S·D + 1.01·(|s|/2^J)D ≤ 4.028SD + 4.04SD`,
giving `A − B ≥ (9·2^r − 12.06)SD ≥ 23.9 SD > 0`. -/
theorem est1415_gap {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 4 * acS K r b v) :
    lnp φ p + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
          acS K r b v * acD K σ
      < lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
          1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by
  refine bwLocal504_lt_of_exp_mul_two_le_exp ?_
  -- non-degeneracy of the parameters
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < dK K := Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hdR : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hlog : 0 < Real.log (2 * r * (dK K : ℝ)) := log_2rd_pos hr hd
  have hDpos : 0 < acD K σ := pD_pos hr hd σ hσ
  have hSpos : 0 < acS K r b v := by
    have h1 : 0 < pS r (dK K) (acH K b v) := by
      rw [pS]
      have : 0 < acH K b v := by omega
      positivity
    exact_mod_cast h1
  have hss0 : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ |s| := abs_nonneg s
    exact_mod_cast this
  have h2r4 : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    norm_num at h
    exact h
  -- `Tst ≤ T`, so `dhT* ≤ 0.735 SD` (`num_T`)
  have hTs : (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤ 0.735 * acS K r b v * acD K σ := by
    have h1 := (num_T hr hd hh19 σ hσ).2.2.1
    have h2 : Tst ≤ (pT r (dK K) σ : ℝ) := hTst
    have h3 : (0 : ℝ) ≤ (dK K : ℝ) * (acH K b v : ℝ) := by positivity
    calc (dK K : ℝ) * (acH K b v : ℝ) * Tst
        ≤ (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 0.735 * acS K r b v * acD K σ := h1
  have hHp : Height.logHeight p ≤ 0.85 * acS K r b v * acD K σ := H.hp12
  have hSD : Real.log 2 ≤ 0.001 * acS K r b v * acD K σ := (num_kum hr hd hh19 σ hσ J).2.2
  -- the Kummer contribution stays below `2·2 SD` (BW p. 58: `0·044 J ≤ 2·2 log(2rd)`)
  have hkum : kumJ K b v σ J ≤ 2.2 * acS K r b v * acD K σ := by
    rw [kumJ]
    have hJle : (J : ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) := by
      have h1 : (pI r (dK K) : ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) := by
        simpa only [pI] using
          Nat.floor_le (show (0 : ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) by positivity)
      exact le_trans (by exact_mod_cast hJ) h1
    have hSDnn : 0 ≤ acS K r b v * acD K σ := le_of_lt (mul_pos hSpos hDpos)
    calc 0.044 * (J : ℝ) / Real.log (2 * r * (dK K : ℝ)) * acS K r b v * acD K σ
        = (0.044 * (J : ℝ) / Real.log (2 * r * (dK K : ℝ))) *
            (acS K r b v * acD K σ) := by ring
      _ ≤ 2.2 * (acS K r b v * acD K σ) := by
          apply mul_le_mul_of_nonneg_right _ hSDnn
          rw [div_le_iff₀ hlog]
          nlinarith [hJle]
      _ = 2.2 * acS K r b v * acD K σ := by ring
  -- the order bound `|s|/2^J ≤ 4S ≤ 2^r S`
  have hss : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * acS K r b v := by
    have h4S : (4 : ℝ) * acS K r b v ≤ 2 ^ r * acS K r b v :=
      mul_le_mul_of_nonneg_right h2r4 (le_of_lt hSpos)
    linarith [hs, h4S]
  exact est16_half_arith (A := lnp φ p) (d := (dK K : ℝ)) (h := (acH K b v : ℝ))
    (S := acS K r b v) (D := acD K σ) (Tst := Tst) (Hp := Height.logHeight p)
    (kumJ := kumJ K b v σ J) (ss := ((|s| : ℤ) : ℝ)) (r := r) (J := J)
    hr hdR hSpos (le_of_lt hDpos) hss0 hTs hHp hss hkum hSD

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_filter_odd_Icc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The odd integers in `{−X, …, X}` number exactly `X` when `X` is even (they are the `X`
values `±1, ±3, …, ±(X−1)`); this is the count `#Z = X` of the known points in the even step, where
`Z` is the index set of the lacunary Blaschke product `B'(·;X) = ∏_{k ∈ (Icc (−X) X).filter Odd} β(·;k)`. -/
theorem card_filter_odd_Icc {X : ℕ} (hX : Even X) :
    ((Finset.Icc (-(X : ℤ)) X).filter Odd).card = X := by
  obtain ⟨m, hm⟩ := hX
  rw [hm]
  -- With `X = m + m`, the odd elements of `[-X, X]` are exactly `2*j+1` for `j ∈ [-m, m-1]`.
  have himg : (Finset.Icc (-((m+m:ℕ):ℤ)) ((m+m:ℕ):ℤ)).filter Odd
      = (Finset.Icc (-(m:ℤ)) ((m:ℤ)-1)).image (fun j : ℤ => 2*j+1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, hj⟩
      exact ⟨j, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, hjk⟩
      exact ⟨⟨by omega, by omega⟩, j, by omega⟩
  have hf : Function.Injective (fun j : ℤ => 2*j+1) := by
    intro a b h
    simp only at h
    omega
  rw [himg]
  rw [Finset.card_image_of_injective _ hf]
  -- `#(Icc (-m) (m-1)) = (m-1+1-(-m)).toNat = (2m).toNat = 2m = X`.
  rw [Int.card_Icc]
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.est16_exp_le_evU -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `(16)`-exponent at level `J+1` (with `‖z‖ = R` and `|s| ≤ 4S^{(J)}`, written with the
abstract `sz = |s|`) is at most `evU`: only the `(‖z‖+sz)/2^{J+1}` term needs an argument, namely
`‖z‖ + sz ≤ R + 4S^{(J)}` with `R = 7.2S'`. -/
theorem est16_exp_le_evU {r : ℕ} (hr : 2 ≤ r) {d h J : ℕ} {σ : Fin r → ℝ} {z : ℂ} {sz : ℝ}
    (hz : ‖z‖ = evR r J (pS r d h : ℝ))
    (hsz : sz ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) (hsz0 : 0 ≤ sz)
    (hD : 0 ≤ pD r d σ) :
    (d : ℝ) * (h : ℝ) * (pxi r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
        + 1.055 * (pS r d h : ℝ) * pD r d σ
        + 1.008 * ((‖z‖ + sz) / 2 ^ (J + 1)) * pD r d σ
        + 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
      ≤ evU r d h σ J := by
  rw [evU]
  have hR : ‖z‖ + sz
      ≤ evR r J (pS r d h : ℝ) + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by
    rw [hz]; linarith
  have hmain : 1.008 * ((‖z‖ + sz) / 2 ^ (J + 1)) * pD r d σ
      ≤ 1.008 * ((evR r J (pS r d h : ℝ)
          + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)) * pD r d σ := by
    gcongr
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.even_step_U -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## The `U`-hypothesis of `extrap_core` in the even step

This node is the `hU` block of `extrap_even_step`: BW's (16) at descent level `J+1` applied to
`f = f^{(J+1)}_{μ'}(·;t)`, with `T* = ξT^{(J)}` and `‖z‖ = R`, `|s| ≤ 4S^{(J)}`.  `est16` supplies
the circle bound with the exponent
`dhT* + 1.055SD + 1.008((‖z‖+|s‖)/2^{J+1})D + kum_{J+1}`, and `est16_exp_le_evU` shows this is
`≤ evU`; the only bookkeeping is `‖z‖ + |s| ≤ R + 4S^{(J)}` and the two range/order hypotheses
`2^{-(J+1)}|s| ≤ 2^r S`, `ξ^{r+1}T^{(J)} ≤ ξT^{(J)} ≤ T`. -/

/-- `d = [K:ℚ] ≥ 1`. -/
private lemma bwLocal507_even_step_U_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have h := Module.finrank_pos (R := ℚ) (M := K)
  show 1 ≤ Module.finrank ℚ K
  omega

/-- `a ≤ 4S^{(J)}` implies `a / 2^{J+1} ≤ 2^r S`: the range hypothesis of `(16)` at level `J+1`.
Uses `2ξ^r ≥ 1.07` (`num_xi`), so that `ξ^{-rJ}2^{-J} = (2ξ^r)^{-J} ≤ 1`. -/
private lemma bwLocal507_even_step_U_div_two_pow_le {r : ℕ} (hr : 2 ≤ r) {J : ℕ} {a S : ℝ}
    (ha : a ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)) (hS : 0 ≤ S) :
    a / 2 ^ (J + 1) ≤ 2 ^ r * S := by
  have h1 : (1 : ℝ) ≤ 2 * pxi r ^ r := le_trans (by norm_num) (num_xi hr).2.2.2.2
  have hdec : pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ)) ≤ 1 := by
    have key : ((2 * pxi r ^ r) ^ J)⁻¹
        = pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, mul_inv_rev, ← pow_mul]
    rw [← key]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hpos : (0 : ℝ) < 2 ^ (J + 1) := by positivity
  have hmain : 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) / 2 ^ (J + 1)
      = 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ))) * S := by
    have h2 : (2 : ℝ) ^ (J + 1) = 2 ^ J * 2 := by ring
    have hz2 : (2 : ℝ) ^ (-(J : ℤ)) = ((2 : ℝ) ^ J)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hxi : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h2, hz2, hxi]
    field_simp
    ring
  have h2r : (2 : ℝ) ≤ 2 ^ r := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ r)
    simpa using h
  calc a / 2 ^ (J + 1)
      ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) / 2 ^ (J + 1) :=
        div_le_div_of_nonneg_right ha hpos.le
    _ = 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ))) * S := hmain
    _ ≤ 2 * 1 * S := by nlinarith [hdec, hS]
    _ = 2 * S := by ring
    _ ≤ 2 ^ r * S := mul_le_mul_of_nonneg_right h2r hS

-- NOTE (dependency status).  The proof below is complete (`est16_exp_le_evU` + `est16`); the only
-- reason the module is not yet axiom-clean is that `est16` uses `est15`, whose file still carries a
-- `sorry`, and `est15`/`est13` use `ulcm_le_three_pow`, which still carries the Hanson `sorry`s.
-- Nothing in this file touches those holes: it uses only the *statements* of `est16`
-- (BW (16) at level `J+1`) and of the arithmetic lemma `est16_exp_le_evU`, as intended.

/-- The `U`-hypothesis of `extrap_core` in the even step: `(16)` at level `J+1` applied to
`f = f^{(J+1)}_{μ'}(·;t)` gives the circle bound with exponent `evU`, the only new ingredient being
`‖z‖ + |s| ≤ R + 4S^{(J)}` (from `‖z‖ = R = 7.2S'` and `|s| ≤ 4S^{(J)}`). -/
theorem even_step_U {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J + 1 ≤ pI r (dK K)) (μ' : Fin r → ℕ)
    (s : ℤ) (hs : ((|s| : ℤ) : ℝ) ≤ 4 * SJ K r b v J) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r ^ (r + 1) * TJ K σ J)
    (hne : acg φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ) ≠ 0) :
    ∀ z : ℂ, ‖z‖ = evR r J (acS K r b v) →
      ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t z‖ ≤
        ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ)‖ * Real.exp (evU r (dK K) (acH K b v) σ J) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := bwLocal507_even_step_U_one_le_dK K
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hDnn : 0 ≤ pD r (dK K) σ := (pD_pos hr hd σ hσ).le
  have hxi0 : 0 < pxi r := pxi_pos hr
  have hxi1 : pxi r ≤ 1 := pxi_le_one r
  have hTnn : (0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := Nat.cast_nonneg _
  have hTJ0 : 0 ≤ TJ K σ J := by
    rw [TJ]
    exact mul_nonneg (pow_nonneg hxi0.le _) hTnn
  have hTleT : pxi r * TJ K σ J ≤ acT K σ := by
    have hpow : pxi r ^ (r * J) ≤ 1 := pow_le_one₀ hxi0.le hxi1
    have hmul : pxi r * pxi r ^ (r * J) ≤ 1 := by
      calc pxi r * pxi r ^ (r * J) ≤ 1 * 1 :=
            mul_le_mul hxi1 hpow (pow_nonneg hxi0.le _) (by norm_num)
        _ = 1 := by ring
    rw [TJ, acT]
    calc pxi r * (pxi r ^ (r * J) * (pT r (dK K) σ : ℝ))
        = (pxi r * pxi r ^ (r * J)) * (pT r (dK K) σ : ℝ) := by ring
      _ ≤ 1 * (pT r (dK K) σ : ℝ) := mul_le_mul_of_nonneg_right hmul hTnn
      _ = (pT r (dK K) σ : ℝ) := one_mul _
  have htr : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r * TJ K σ J := by
    refine le_trans ht ?_
    have hpow : pxi r ^ (r + 1) ≤ pxi r := by
      rw [pow_succ]
      calc pxi r ^ r * pxi r ≤ 1 * pxi r :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hxi0.le hxi1) hxi0.le
        _ = pxi r := one_mul _
    exact mul_le_mul_of_nonneg_right hpow hTJ0
  have hSnn : 0 ≤ acS K r b v := by
    change (0 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ)
    positivity
  have hs16 : ((|s| : ℤ) : ℝ) / 2 ^ (J + 1) ≤ 2 ^ r * acS K r b v := by
    have ha : ((|s| : ℤ) : ℝ) ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * acS K r b v) := by
      simpa only [SJ] using hs
    have h2 := bwLocal507_even_step_U_div_two_pow_le (r := r) hr (J := J) (a := ((|s| : ℤ) : ℝ))
      (S := acS K r b v) ha hSnn
    have h2r : (2 : ℝ) ≤ 2 ^ r := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ r)
      simpa using h
    nlinarith [h2, hSnn, h2r]
  intro z hz
  have h16 := est16 H (J + 1) hJ μ' (pxi r * TJ K σ J) hTleT t0 t htr s hs16 hne z
  refine le_trans h16 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hz' : ‖z‖ = evR r J (pS r (dK K) (acH K b v) : ℝ) := hz
  have hsz : ((|s| : ℤ) : ℝ)
      ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r (dK K) (acH K b v) : ℝ)) := by
    simpa only [SJ, acS] using hs
  have h := est16_exp_le_evU (r := r) (hr := hr) (d := dK K) (h := acH K b v) (J := J)
    (σ := σ) (z := z) (sz := ((|s| : ℤ) : ℝ)) hz' hsz (by positivity) hDnn
  simp only [TJ, kumJ] at h ⊢
  exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.even_step_V -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! ### The `V`-hypothesis of `extrap_core` in the even step (BW pp. 57-58)

This node is the `hV` block of `extrap_even_step`: `(21)` at level `J+1` applied to
`f = f^{(J+1)}_{μ'}(·;t)`, with `Tp = T' = ⌊(1−ξ)ξ^rT^{(J)}⌋`, `Tpp = ξ^{r+1}T^{(J)}`,
`T* = ξ^rT^{(J)}`, `Tp + Tpp ≤ T*` and the vanishing hypothesis `hodd` at the odd point `l`;
the exponent of the conclusion is bounded by `evV` using `‖l‖ ≤ X` and `|s| ≤ 4S^{(J)}`. -/

/-! #### Bookkeeping used by the proof -/

/-- `d = [K:ℚ] ≥ 1`. -/
lemma even_step_V_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have h := Module.finrank_pos (R := ℚ) (M := K)
  show 1 ≤ Module.finrank ℚ K
  omega

/-- `0 ≤ D`: `D = 2 r^r (32d)^{r+1} log(2rd) ∏σ_j` with `r ≥ 2`, `d ≥ 1`, `log(2rd) > 0` and
`σ_j ≥ 1/d > 0`. -/
lemma even_step_V_pD_nonneg {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) {σ : Fin r → ℝ}
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : 0 ≤ pD r d σ := by
  have hlog : (0 : ℝ) < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hprod : (0 : ℝ) < ∏ j, σ j :=
    Finset.prod_pos (fun j _ => lt_of_lt_of_le (by positivity) (hσ j))
  rw [pD]
  positivity

/-- `ξ` is nonnegative (`r ≥ 2`). -/
lemma even_step_V_xi_nonneg {r : ℕ} (hr : 2 ≤ r) : (0 : ℝ) ≤ pxi r := (pxi_pos hr).le

/-- `a ≤ 4S^{(J)}` implies `a / 2^{J+1} ≤ 2^r S`: the range hypothesis of `(21)` at level `J+1`
in the form used here.  The descent factor is absorbed by `ξ^{-rJ}2^{-J} = (2ξ^r)^{-J} ≤ 1`
(`num_xi`: `ξ^{-r} ≤ 1.87 ≤ 2`). -/
lemma even_step_V_div_two_pow_le {r : ℕ} (hr : 2 ≤ r) {J : ℕ} {a S : ℝ}
    (ha : a ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)) (hS : 0 ≤ S) :
    a / 2 ^ (J + 1) ≤ 2 ^ r * S := by
  have hpos : (0 : ℝ) < 2 ^ (J + 1) := by positivity
  have hxi0 : (0 : ℝ) ≤ pxi r := (pxi_pos hr).le
  have hxir : pxi r ^ (-(r : ℤ)) ≤ 1.87 := (num_xi hr).1
  have hpow : pxi r ^ (-((r * J : ℕ) : ℤ)) ≤ (2 : ℝ) ^ J := by
    have key : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (-(r : ℤ))) ^ J := by
      rw [show -((r * J : ℕ) : ℤ) = -(r : ℤ) * (J : ℤ) by push_cast; ring]
      rw [zpow_mul, zpow_natCast]
    rw [key]
    calc (pxi r ^ (-(r : ℤ))) ^ J ≤ 1.87 ^ J :=
          pow_le_pow_left₀ (zpow_nonneg hxi0 _) hxir J
      _ ≤ (2 : ℝ) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have h2r : (2 : ℝ) ≤ 2 ^ r := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ r)
    simpa using h
  rw [div_le_iff₀ hpos]
  have h1 : 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) ≤ 4 * ((2 : ℝ) ^ J * S) := by
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    calc 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)
        = (4 * pxi r ^ (-((r * J : ℕ) : ℤ))) * S := by ring
      _ ≤ (4 * (2 : ℝ) ^ J) * S := mul_le_mul_of_nonneg_right h hS
      _ = 4 * ((2 : ℝ) ^ J * S) := by ring
  have h2 : 4 * ((2 : ℝ) ^ J * S) ≤ 2 ^ r * S * ((2 : ℝ) ^ J * 2) := by
    have h4 : (4 : ℝ) ≤ 2 ^ r * 2 := by linarith
    calc 4 * ((2 : ℝ) ^ J * S) ≤ (2 ^ r * 2) * ((2 : ℝ) ^ J * S) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (by positivity) hS)
      _ = 2 ^ r * S * ((2 : ℝ) ^ J * 2) := by ring
  have hstep : 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) ≤ 2 ^ r * S * 2 ^ (J + 1) := by
    rw [pow_succ]
    linarith [h1, h2]
  linarith [ha, hstep]

/-- The `(21)`-exponent at level `J+1` of the even step — `Tst = T* = ξ^rT^{(J)}`, `sz` for
`|s| ≤ 4S^{(J)}`, `‖l‖ ≤ X = evX`, `kumJ` for the Kummer term — is at most `evV r d h σ J`. -/
lemma even_step_V_exp_le_evV {r : ℕ} (hr : 2 ≤ r) {d h J : ℕ} {σ : Fin r → ℝ} {l : ℂ} {sz : ℝ}
    (hl : ‖l‖ ≤ (evX r J (pS r d h : ℝ) : ℝ))
    (hsz : sz ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) (hD : 0 ≤ pD r d σ) :
    (d : ℝ) * (h : ℝ) * (pxi r ^ r * (pxi r ^ (r * J) * (pT r d σ : ℝ)))
      + (1.133 - 9 * (2 : ℝ) ^ r) * (pS r d h : ℝ) * pD r d σ
      + 1.01 * ((‖l‖ + sz) / 2 ^ (J + 1)) * pD r d σ
      + 0.044 * ((J + 1 : ℕ) : ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ
      ≤ evV r d h σ J := by
  rw [evV]
  have hle : ‖l‖ + sz ≤ (evX r J (pS r d h : ℝ) : ℝ)
      + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by linarith
  have h2 : (0 : ℝ) < 2 ^ (J + 1) := by positivity
  have hdiv : (‖l‖ + sz) / 2 ^ (J + 1) ≤ ((evX r J (pS r d h : ℝ) : ℝ)
      + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1) :=
    div_le_div_of_nonneg_right hle h2.le
  have hmul : 1.01 * ((‖l‖ + sz) / 2 ^ (J + 1)) * pD r d σ
      ≤ 1.01 * (((evX r J (pS r d h : ℝ) : ℝ)
          + 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ))) / 2 ^ (J + 1)) * pD r d σ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hD
  linarith [hmul]

/-- The `V`-hypothesis of `extrap_core` in the even step: `(21)` at level `J+1` applied to
`f = f^{(J+1)}_{μ'}(·;t)`, with `Tp = T' = ⌊(1−ξ)ξ^rT^{(J)}⌋`, `Tpp = ξ^{r+1}T^{(J)}`,
`T* = ξ^rT^{(J)}`, `Tp + Tpp ≤ T*` and the vanishing hypothesis `hodd` at the odd point `l`; the
conclusion's exponent is bounded by `evV` using `‖l‖ ≤ X`, `|s| ≤ 4S^{(J)}`. -/
theorem even_step_V {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J + 1 ≤ pI r (dK K)) (μ' : Fin r → ℕ)
    (hodd : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) μ')
      (oddBallZ (4 * SJ K r b v J)) 1 (pxi r ^ r * TJ K σ J))
    (s : ℤ) (hs : ((|s| : ℤ) : ℝ) ≤ 4 * SJ K r b v J) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r ^ (r + 1) * TJ K σ J)
    (hne : acg φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ) ≠ 0) :
    ∀ l ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd,
      ∀ m ≤ evTp r J (acT K σ),
        ‖taylorC (acf φ α b k L ι v σ p (J + 1) μ' t0 t) m (l : ℂ)‖ ≤
          ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ)‖
            * Real.exp (evV r (dK K) (acH K b v) σ J) := by
  classical
  intro l hl m hm
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := even_step_V_one_le_dK K
  have hD : 0 ≤ pD r (dK K) σ := even_step_V_pD_nonneg hr hd (fun j => sigma_ge H j)
  have hSnn : (0 : ℝ) ≤ acS K r b v := by simp only [acS, pS]; positivity
  have hTnn : (0 : ℝ) ≤ acT K σ := by simp only [acT]; positivity
  obtain ⟨hlI, hlo⟩ := Finset.mem_filter.mp hl
  -- `|l| ≤ X`: the range of the lacunary product
  have hlX : ((|l| : ℤ) : ℝ) ≤ (evX r J (acS K r b v) : ℝ) := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hlI
    have h3 : (|l| : ℤ) ≤ ((evX r J (acS K r b v) : ℕ) : ℤ) := abs_le.mpr ⟨h1, h2⟩
    have h4 : ((|l| : ℤ) : ℝ) ≤ (((evX r J (acS K r b v) : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast h3
    simpa using h4
  -- `X = 2⌊2S^{(J)}⌋ ≤ 4S^{(J)}`
  have hXle : (evX r J (acS K r b v) : ℝ) ≤ 4 * SJ K r b v J := by
    have hsp : (evSP r J (acS K r b v) : ℝ)
        ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * acS K r b v) := by
      rw [evSP]
      exact Nat.floor_le (mul_nonneg (by norm_num)
        (mul_nonneg (zpow_nonneg (even_step_V_xi_nonneg hr) _) hSnn))
    have hevX : (evX r J (acS K r b v) : ℝ) = 2 * (evSP r J (acS K r b v) : ℝ) := by
      rw [evX]; push_cast; ring
    rw [hevX, SJ]
    linarith [hsp]
  have hl4 : ((|l| : ℤ) : ℝ) ≤ 4 * SJ K r b v J := le_trans hlX hXle
  -- `ξ^rT^{(J)} ≤ T`: the order `T*` of `(21)` is available at level `J`
  have hTrT : pxi r ^ r * TJ K σ J ≤ acT K σ := by
    have hle : pxi r ^ r * pxi r ^ (r * J) ≤ 1 := by
      rw [← pow_add]
      exact pow_le_one₀ (even_step_V_xi_nonneg hr) (pxi_le_one r)
    rw [TJ]
    calc pxi r ^ r * (pxi r ^ (r * J) * acT K σ)
        = (pxi r ^ r * pxi r ^ (r * J)) * acT K σ := by ring
      _ ≤ 1 * acT K σ := mul_le_mul_of_nonneg_right hle hTnn
      _ = acT K σ := one_mul _
  -- `T' = ⌊(1−ξ)ξ^rT^{(J)}⌋` and `T' + ξ^{r+1}T^{(J)} ≤ ξ^rT^{(J)} = T*`
  have hfloor : ((evTp r J (acT K σ) : ℕ) : ℝ)
      ≤ (1 - pxi r) * pxi r ^ r * (pxi r ^ (r * J) * acT K σ) := by
    rw [evTp]
    refine Nat.floor_le ?_
    have h1 : (0 : ℝ) ≤ 1 - pxi r := by linarith [pxi_le_one r]
    have h2 : (0 : ℝ) ≤ pxi r ^ r := pow_nonneg (even_step_V_xi_nonneg hr) r
    have h3 : (0 : ℝ) ≤ pxi r ^ (r * J) := pow_nonneg (even_step_V_xi_nonneg hr) (r * J)
    exact mul_nonneg (mul_nonneg h1 h2) (mul_nonneg h3 hTnn)
  have hsum : ((evTp r J (acT K σ) : ℕ) : ℝ) + pxi r ^ (r + 1) * TJ K σ J
      ≤ pxi r ^ r * TJ K σ J := by
    rw [TJ]
    rw [pow_succ]
    nlinarith [hfloor]
  -- the vanishing hypothesis of `(21)` at the odd point `l` (this is `hodd`)
  have hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ),
      ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ ((evTp r J (acT K σ) : ℕ) : ℝ)
        + pxi r ^ (r + 1) * TJ K σ J →
      acg φ α b k L ι v σ p (J + 1) μ' t0' t' (l : ℂ) = 0 := by
    intro t0' t' ht'
    have hmem : l ∈ oddBallZ (4 * SJ K r b v J) := ⟨hlo, hl4⟩
    have hres := hodd l hmem t0' t' (le_trans ht' hsum)
    simpa [acg] using hres
  -- the range hypothesis of `(21)` at the point `s`
  have hs2 : ((|s| : ℤ) : ℝ) / 2 ^ (J + 1) ≤ 2 ^ r * acS K r b v :=
    even_step_V_div_two_pow_le (r := r) (J := J) hr (a := ((|s| : ℤ) : ℝ))
      (by simpa only [SJ] using hs) hSnn
  have hm' : (m : ℝ) ≤ ((evTp r J (acT K σ) : ℕ) : ℝ) := by exact_mod_cast hm
  -- `(21)` at level `J+1`, with `T* = ξ^rT^{(J)}`, `Tp = T'`, `Tpp = ξ^{r+1}T^{(J)}`
  have h21 := est21 H (J + 1) hJ μ' (pxi r ^ r * TJ K σ J) hTrT
      ((evTp r J (acT K σ) : ℕ) : ℝ) (pxi r ^ (r + 1) * TJ K σ J) (by positivity)
      hsum (l : ℂ) hvan t0 t ht m hm' s hs2 hne
  refine le_trans h21 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hexp := even_step_V_exp_le_evV (r := r) hr (d := dK K) (h := acH K b v) (J := J)
    (σ := σ) (l := (l : ℂ)) (sz := ((|s| : ℤ) : ℝ)) ?_ ?_ hD
  · simpa only [TJ, kumJ, acS, acD, acT] using hexp
  · have h1 : ‖(l : ℂ)‖ = ((|l| : ℤ) : ℝ) := by
      rw [Complex.norm_intCast]
      simp
    rw [h1]
    exact hlX
  · simpa only [SJ, acS] using hs

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprodOdd_pow_le_exp_neg_evW -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- `ξ = 1 - 0.536/r` lies in `(0,1]` for `r ≥ 2`. -/
lemma pxi_pos_and_le_one {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r ∧ pxi r ≤ 1 := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨?_, ?_⟩ <;> unfold pxi
  · have h : (0.536:ℝ) / r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  · have h : (0:ℝ) ≤ (0.536:ℝ) / r := by positivity
    linarith

/-- With `S ≥ 1`, the even-step parameter `S' = evSP` is at least `1` (in fact at least `2`). -/
lemma evSP_ge_one {r : ℕ} (hr : 2 ≤ r) {d h J : ℕ} (hS : 1 ≤ (pS r d h : ℝ)) :
    1 ≤ evSP r J (pS r d h : ℝ) := by
  obtain ⟨hxi0, hxi1⟩ := pxi_pos_and_le_one hr
  have hpow : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hp1 : pxi r ^ (r * J) ≤ 1 := pow_le_one₀ (le_of_lt hxi0) hxi1
  have hge1 : 1 ≤ (pxi r ^ (r * J))⁻¹ := (one_le_inv₀ (pow_pos hxi0 (r * J))).mpr hp1
  have haS : 1 ≤ (pxi r ^ (r * J))⁻¹ * (pS r d h : ℝ) := by
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ (pxi r ^ (r * J))⁻¹ * (pS r d h : ℝ) :=
          mul_le_mul hge1 hS (by norm_num) (by linarith)
  have harg : (2:ℝ) ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ)) := by
    rw [hpow]; linarith
  have h2 : 2 ≤ evSP r J (pS r d h : ℝ) := by
    unfold evSP; exact Nat.le_floor harg
  omega

/-- `(23')` combined with the definition of `evW`: for the lacunary Blaschke product with
`X = 2S'` and `R = 7.2S'`, `‖B'(s;X)‖^{T'+1} ≤ exp(−evW)` whenever `|s| ≤ X+2`. Indeed `(23')`
(proved in `bprod_real_le`) gives `‖B'(s;X)‖ ≤ (max(|s|,X)/R)^X ≤ ((X+2)/R)^X`, and
`(X+2)/R = exp(−log(R/(X+2)))`, so raising to the power `T'+1` gives `exp(−evW)` with
`evW = (T'+1)·X·log(R/(X+2))`. -/
theorem bprodOdd_pow_le_exp_neg_evW {r : ℕ} (hr : 2 ≤ r) {d h J : ℕ} {σ : Fin r → ℝ} {sz : ℝ}
    (hsz : |sz| ≤ (evX r J (pS r d h : ℝ) : ℝ) + 2) (hS : 1 ≤ (pS r d h : ℝ)) :
    ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) (sz : ℂ) ^
        (evTp r J (pT r d σ : ℝ) + 1)‖ ≤ Real.exp (-(evW r d h σ J)) := by
  have hevSP : (1:ℝ) ≤ (evSP r J (pS r d h : ℝ) : ℝ) := by
    exact_mod_cast evSP_ge_one hr hS
  have hevSPpos : (0:ℝ) < (evSP r J (pS r d h : ℝ) : ℝ) := by linarith
  have hRpos : 0 < evR r J (pS r d h : ℝ) := by
    unfold evR; exact mul_pos (by norm_num) hevSPpos
  have hXeq : ((evX r J (pS r d h : ℝ)) : ℝ) = 2 * (evSP r J (pS r d h : ℝ) : ℝ) := by
    unfold evX; push_cast; ring
  have hXR : ((evX r J (pS r d h : ℝ)) : ℝ) < evR r J (pS r d h : ℝ) := by
    rw [hXeq]; unfold evR; nlinarith [hevSPpos]
  have hX2R : ((evX r J (pS r d h : ℝ)) : ℝ) + 2 ≤ evR r J (pS r d h : ℝ) := by
    rw [hXeq]; unfold evR; nlinarith [hevSP]
  have hxR : |sz| ≤ evR r J (pS r d h : ℝ) := le_trans hsz hX2R
  have hEvenX : Even (evX r J (pS r d h : ℝ)) := by
    show Even (2 * evSP r J (pS r d h : ℝ))
    exact even_two_mul _
  have hb := (bprod_real_le (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) hXR sz hxR).2 hEvenX
  have hmax : max |sz| ((evX r J (pS r d h : ℝ)) : ℝ) ≤ ((evX r J (pS r d h : ℝ)) : ℝ) + 2 :=
    max_le hsz (by linarith)
  have hbasenn : 0 ≤ max |sz| ((evX r J (pS r d h : ℝ)) : ℝ) / evR r J (pS r d h : ℝ) :=
    div_nonneg (le_trans (abs_nonneg sz) (le_max_left _ _)) (le_of_lt hRpos)
  have hstep : (max |sz| ((evX r J (pS r d h : ℝ)) : ℝ) / evR r J (pS r d h : ℝ)) ^
        (evX r J (pS r d h : ℝ))
      ≤ ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) ^
        (evX r J (pS r d h : ℝ)) :=
    pow_le_pow_left₀ hbasenn (div_le_div_of_nonneg_right hmax (le_of_lt hRpos)) _
  have hpow : ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) (sz : ℂ)‖ ^
        (evTp r J (pT r d σ : ℝ) + 1)
      ≤ ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) ^
        ((evX r J (pS r d h : ℝ)) * (evTp r J (pT r d σ : ℝ) + 1)) := by
    calc ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) (sz : ℂ)‖ ^
            (evTp r J (pT r d σ : ℝ) + 1)
        ≤ ((max |sz| ((evX r J (pS r d h : ℝ)) : ℝ) / evR r J (pS r d h : ℝ)) ^
            (evX r J (pS r d h : ℝ))) ^ (evTp r J (pT r d σ : ℝ) + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hb _
      _ ≤ (((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) ^
            (evX r J (pS r d h : ℝ))) ^ (evTp r J (pT r d σ : ℝ) + 1) :=
          pow_le_pow_left₀ (pow_nonneg hbasenn _) hstep _
      _ = ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) ^
            ((evX r J (pS r d h : ℝ)) * (evTp r J (pT r d σ : ℝ) + 1)) :=
          (pow_mul _ _ _).symm
  have hbasepos : 0 < (((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ) :=
    div_pos (by positivity) hRpos
  have hX2pos : (0:ℝ) < ((evX r J (pS r d h : ℝ) : ℝ) + 2) := by positivity
  have hlog : Real.log ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ))
      = - Real.log (evR r J (pS r d h : ℝ) / (((evX r J (pS r d h : ℝ)) : ℝ) + 2)) := by
    rw [Real.log_div (ne_of_gt hX2pos) (ne_of_gt hRpos),
        Real.log_div (ne_of_gt hRpos) (ne_of_gt hX2pos)]
    ring
  have hexpeq : Real.log ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) *
        ((((evX r J (pS r d h : ℝ)) * (evTp r J (pT r d σ : ℝ) + 1) : ℕ)) : ℝ)
      = -(evW r d h σ J) := by
    rw [hlog]; unfold evW; push_cast; ring
  rw [norm_pow]
  calc ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) (sz : ℂ)‖ ^
        (evTp r J (pT r d σ : ℝ) + 1)
      ≤ ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) ^
        ((evX r J (pS r d h : ℝ)) * (evTp r J (pT r d σ : ℝ) + 1)) := hpow
    _ = Real.exp (Real.log ((((evX r J (pS r d h : ℝ)) : ℝ) + 2) / evR r J (pS r d h : ℝ)) *
        ((((evX r J (pS r d h : ℝ)) * (evTp r J (pT r d σ : ℝ) + 1) : ℕ)) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbasepos]
    _ = Real.exp (-(evW r d h σ J)) := by rw [hexpeq]

end Work.BW

end

/- SOURCE: Submission.Work.BW.even_step_W -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `4S^{(J)} ≤ X + 2` with `X = evX r J S = 2⌊2ξ^{-rJ}S⌋`: the floor loses at most `1`, so
`X ≥ 4ξ^{-rJ}S - 2`. This is where the `+2` in the `X`-hypothesis of `(23')` comes from. -/
private lemma bwLocal510_even_step_W_four_SJ_le_X_add_two {r J : ℕ} {S : ℝ} :
    4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) ≤ (evX r J S : ℝ) + 2 := by
  have h := Nat.lt_floor_add_one (2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S))
  have hX : (evX r J S : ℝ)
      = 2 * ((⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℕ) : ℝ) := by
    rw [evX, evSP]; push_cast; ring
  rw [hX]
  have h' : 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)
      < ((⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℕ) : ℝ) + 1 := h
  linarith

/-- `S = pS r d h ≥ 1` for `r ≥ 2`, `d ≥ 1`, `h ≥ 1`. -/
private lemma bwLocal510_one_le_pS {r d h : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    1 ≤ pS r d h := by
  rw [pS]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show (1:ℕ) ≤ 16 by norm_num) hr) hd) hh
  simpa using h

/-- The `W`-hypothesis of `extrap_core` in the even step in the `Finset`-product form used by the
assembly: `(23')` for the lacunary Blaschke product `B'(·;X)` with `X = 2S'`, `R = 7.2S'`,
`T' = ⌊(1−ξ)ξ^rT^{(J)}⌋`, from `|s| ≤ 4S^{(J)}`. -/
theorem even_step_W {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) ≤ 4 * SJ K r b v J) :
    ‖∏ l ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd,
        bfac (evR r J (acS K r b v)) l (s : ℂ) ^ (evTp r J (acT K σ) + 1)‖
      ≤ Real.exp (-(evW r (dK K) (acH K b v) σ J)) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := Module.finrank_pos
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  -- `S = pS r (dK K) (acH K b v) ≥ 1`, needed by `(23')`.
  have hS1 : (1 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := by
    exact_mod_cast bwLocal510_one_le_pS (by omega : 1 ≤ r) hd (by omega : 1 ≤ acH K b v)
  -- `|s| ≤ 4S^{(J)} ≤ X + 2`.
  have hszX : |((s : ℤ) : ℝ)| ≤ (evX r J (pS r (dK K) (acH K b v) : ℝ) : ℝ) + 2 := by
    rw [← Int.cast_abs]
    refine le_trans ?_ (bwLocal510_even_step_W_four_SJ_le_X_add_two (r := r) (J := J)
      (S := (pS r (dK K) (acH K b v) : ℝ)))
    simpa only [SJ, acS] using hs
  -- Raising the lacunary product to a power multiplies the exponents in.
  have hprod :
      (∏ l ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ))
            ((evX r J (acS K r b v)) : ℕ)).filter Odd,
          bfac (evR r J (acS K r b v)) l (s : ℂ) ^ (evTp r J (acT K σ) + 1))
        = bprodOdd (evR r J (acS K r b v)) (evX r J (acS K r b v)) (s : ℂ)
            ^ (evTp r J (acT K σ) + 1) := by
    rw [Finset.prod_pow]
    rfl
  rw [hprod]
  have hchild := bprodOdd_pow_le_exp_neg_evW (r := r) hr (d := dK K) (h := acH K b v) (J := J)
    (σ := σ) (sz := ((s : ℤ) : ℝ)) hszX hS1
  have hcast : ((((s : ℤ) : ℝ)) : ℂ) = (s : ℂ) := by simp
  rw [← hcast]
  exact hchild

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOddDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Shared definitions and elementary facts for the proof of `Work.BW.bprodOdd_norm_ge`
(BW (25), lower half).  The main index set is `oddIdx X`, the product `bprodOdd` runs over it. -/

namespace Work.BW

/-- The index set of `bprodOdd R X z`: the odd integers `k` with `|k| ≤ X`. -/
noncomputable def oddIdx (X : ℕ) : Finset ℤ := (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter Odd

/-- `bprodOdd` is the product of `bfac` over `oddIdx`. -/
lemma bprodOdd_eq_prod (R : ℝ) (X : ℕ) (z : ℂ) :
    bprodOdd R X z = ∏ k ∈ oddIdx X, bfac R k z := rfl

lemma mem_oddIdx {X : ℕ} {k : ℤ} :
    k ∈ oddIdx X ↔ Odd k ∧ k ∈ Finset.Icc (-(X : ℤ)) (X : ℤ) := by
  rw [oddIdx, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma mem_oddIdx_iff {X : ℕ} {k : ℤ} :
    k ∈ oddIdx X ↔ Odd k ∧ -((X : ℤ)) ≤ k ∧ k ≤ (X : ℤ) := by
  rw [mem_oddIdx, Finset.mem_Icc]

/-- The denominator bound for the factor `β(z;k)`: `D_k = |R² − k·l| + |k|·η`. -/
noncomputable def bpD (R η : ℝ) (l k : ℤ) : ℝ := |R^2 - (k:ℝ)*(l:ℝ)| + |(k:ℝ)| * η

/-- The numerator bound for the factor `β(z;k)`: `U_k = max η (|k − l| − η)`. -/
noncomputable def bpU (η : ℝ) (l k : ℤ) : ℝ := max η (|(k:ℝ) - (l:ℝ)| - η)

/-- `∏_{t=1}^{A}(2t − η) · ∏_{t=1}^{B}(2t − η)`, the shape of the products of distances
`|k − l|` over the odd indices, split at `l`. -/
noncomputable def bpG (η : ℝ) (A B : ℕ) : ℝ :=
  (∏ t ∈ Finset.range A, (2*(t:ℝ) + 2 - η)) * (∏ t ∈ Finset.range B, (2*(t:ℝ) + 2 - η))

/-- The double-factorial product `(2m−1)!!(2m−3)!! = ∏_{t=0}^{m−2}(2t+1)(2t+3)`. -/
noncomputable def bpNum (m : ℕ) : ℝ :=
  ∏ t ∈ Finset.range (m - 1), ((2*(t:ℝ) + 1) * (2*(t:ℝ) + 3))

/-- Any `D_k` in the range of interest is strictly positive. -/
lemma bpD_pos {R η : ℝ} (hη : 0 ≤ η) {l k : ℤ}
    (h : |(k:ℝ)| * (|(l:ℝ)| + η) < R^2) : 0 < bpD R η l k := by
  have hk : (0:ℝ) ≤ |(k:ℝ)| := abs_nonneg _
  have hl : (0:ℝ) ≤ |(l:ℝ)| := abs_nonneg _
  have h1 : |(k:ℝ)| * |(l:ℝ)| < R^2 := by
    have : (0:ℝ) ≤ |(k:ℝ)| * η := mul_nonneg hk hη
    linarith [mul_add (|(k:ℝ)|) (|(l:ℝ)|) η]
  have h2 : R^2 - |(k:ℝ)| * |(l:ℝ)| ≤ |R^2 - (k:ℝ)*(l:ℝ)| := by
    have h3 := abs_sub_abs_le_abs_sub (R^2) ((k:ℝ)*(l:ℝ))
    rw [abs_mul, abs_of_nonneg (sq_nonneg R)] at h3
    linarith
  unfold bpD
  nlinarith [abs_nonneg ((k:ℝ)), hη]

/-- The natural numbers `(m−1−i)` and `(m+i)` for `i ∈ [−m, m−1]` add up to `2m−1`. -/
lemma toNat_add_toNat (m : ℕ) (i : ℤ) (h1 : 0 ≤ (m:ℤ) - 1 - i) (h2 : 0 ≤ (m:ℤ) + i)
    (hm : 1 ≤ m) :
    ((m:ℤ) - 1 - i).toNat + ((m:ℤ) + i).toNat = 2*m - 1 := by
  have e1 := Int.toNat_of_nonneg h1
  have e2 := Int.toNat_of_nonneg h2
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_bfac_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Lower bound for a single Blaschke factor `β(z;k) = R(z−k)/(R²−kz)` away from the point `l`:
on the circle `‖z − l‖ = η` and with `|k|·(|l| + η) < R²`, any `u ≤ ‖z − k‖` satisfies
`R·u / (|R² − k·l| + |k|·η) ≤ ‖β(z;k)‖`.

The denominator `bpD` is `|R² − k·l| + |k|·η`, which dominates `‖R² − kz‖` since
`R² − kz = (R² − k·l) − k(z − l)`; the hypothesis `|k|·(|l| + η) < R²` makes `bpD` positive and
also rules out `R² − kz = 0` (which would force `|R² − k·l| = |k|·η` and hence
`R² ≤ |k·l| + |R² − k·l| = |k|·(|l| + η) < R²`). -/
theorem bpOdd_bfac_lower {R η u : ℝ} (hη : 0 ≤ η) (hR : 0 < R) {l k : ℤ} {z : ℂ}
    (hz : ‖z - (l:ℂ)‖ = η) (hu : 0 ≤ u) (huz : u ≤ ‖z - (k:ℂ)‖)
    (hden : |(k:ℝ)| * (|(l:ℝ)| + η) < R^2) :
    R * u / bpD R η l k ≤ ‖bfac R k z‖ := by
  -- The denominator `bpD` is positive.
  have hDpos : 0 < bpD R η l k := bpD_pos hη hden
  -- The complex denominator `R² − kz` is nonzero, hence of positive modulus.
  have hnormD_pos : 0 < ‖(R:ℂ)^2 - (k:ℂ)*z‖ := by
    rw [norm_pos_iff]
    intro hD0
    have hkeq : (R:ℂ)^2 = (k:ℂ)*z := sub_eq_zero.mp hD0
    have hk_eq : (k:ℂ)*(z - (l:ℂ)) = ((R^2 - (k:ℝ)*(l:ℝ) : ℝ) : ℂ) := by
      have h1 : (k:ℂ)*(z - (l:ℂ)) = (k:ℂ)*z - (k:ℂ)*(l:ℂ) := by ring
      rw [h1, ← hkeq]; push_cast; ring
    have habs : |R^2 - (k:ℝ)*(l:ℝ)| = |(k:ℝ)| * η := by
      have h := congrArg norm hk_eq
      rw [norm_mul, hz, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs] at h
      exact h.symm
    -- `R² ≤ |k|·(|l| + η)`, contradicting the hypothesis `hden`.
    have hineq : R^2 ≤ |(k:ℝ)| * (|(l:ℝ)| + η) := by
      have h2 : |(k:ℝ)| * |(l:ℝ)| = |(k:ℝ)*(l:ℝ)| := (abs_mul _ _).symm
      rw [mul_add, h2, ← habs]
      have h4 := abs_sub_abs_le_abs_sub (R^2) ((k:ℝ)*(l:ℝ))
      rw [abs_of_nonneg (sq_nonneg R)] at h4
      linarith
    linarith [hden, hineq]
  -- `‖R² − kz‖ ≤ bpD`: triangle inequality after splitting off the term `R² − k·l`.
  have hD_le : ‖(R:ℂ)^2 - (k:ℂ)*z‖ ≤ bpD R η l k := by
    have hdecomp : (R:ℂ)^2 - (k:ℂ)*z
        = ((R^2 - (k:ℝ)*(l:ℝ) : ℝ) : ℂ) - (k:ℂ)*(z - (l:ℂ)) := by
      push_cast; ring
    rw [hdecomp, bpD]
    calc ‖((R^2 - (k:ℝ)*(l:ℝ) : ℝ) : ℂ) - (k:ℂ)*(z - (l:ℂ))‖
        ≤ ‖((R^2 - (k:ℝ)*(l:ℝ) : ℝ) : ℂ)‖ + ‖(k:ℂ)*(z - (l:ℂ))‖ := norm_sub_le _ _
      _ = |R^2 - (k:ℝ)*(l:ℝ)| + |(k:ℝ)| * η := by
          rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast]
  -- Cross-multiplied core inequality.
  have hkey : u * ‖(R:ℂ)^2 - (k:ℂ)*z‖ ≤ ‖z - (k:ℂ)‖ * bpD R η l k := by
    have h1 : u * ‖(R:ℂ)^2 - (k:ℂ)*z‖ ≤ u * bpD R η l k :=
      mul_le_mul_of_nonneg_left hD_le hu
    have h2 : u * bpD R η l k ≤ ‖z - (k:ℂ)‖ * bpD R η l k :=
      mul_le_mul_of_nonneg_right huz (le_of_lt hDpos)
    linarith
  -- Explicit modulus of the Blaschke factor.
  have hfac : ‖bfac R k z‖ = R * ‖z - (k:ℂ)‖ / ‖(R:ℂ)^2 - (k:ℂ)*z‖ := by
    unfold bfac
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [hfac, div_le_div_iff₀ hDpos hnormD_pos]
  have := mul_le_mul_of_nonneg_left hkey (le_of_lt hR)
  nlinarith [this]

end Work.BW

end

/- SOURCE: Submission.Work.BW.oddIdx_prod_eq_prod_range -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For every `m`, the odd integers `k` with `|k| ≤ 2m` are exactly `±(2i+1)` for `i < m`. -/
lemma oddIdx_two_mul_eq_image_union (m : ℕ) :
    oddIdx (2*m) = (Finset.range m).image (fun i : ℕ => 2*(i:ℤ)+1)
      ∪ (Finset.range m).image (fun i : ℕ => -(2*(i:ℤ)+1)) := by
  ext k
  simp only [mem_oddIdx_iff, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  push_cast
  constructor
  · rintro ⟨hodd, hlo, hhi⟩
    obtain ⟨j, rfl⟩ := hodd
    have h1 : -((m:ℤ)) ≤ j := by omega
    have h2 : j ≤ (m:ℤ) - 1 := by omega
    rcases le_or_gt 0 j with hj | hj
    · exact Or.inl ⟨j.toNat, by rw [Int.toNat_lt hj]; omega,
        by rw [Int.toNat_of_nonneg hj]⟩
    · exact Or.inr ⟨(-j-1).toNat, by rw [Int.toNat_lt (by omega)]; omega,
        by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨⟨(i:ℤ), by ring⟩, by omega, by omega⟩
    · exact ⟨⟨-(i:ℤ)-1, by ring⟩, by omega, by omega⟩

/-- The positive and the negative branches of `oddIdx_two_mul_eq_image_union` are disjoint. -/
lemma oddIdx_two_mul_image_disjoint (m : ℕ) :
    Disjoint ((Finset.range m).image (fun i : ℕ => 2*(i:ℤ)+1))
      ((Finset.range m).image (fun i : ℕ => -(2*(i:ℤ)+1))) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_image, Finset.mem_range] at ha hb
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, hj⟩ := hb
  omega

/-- For even `X`, the odd integers `k` with `|k| ≤ X` are exactly `±(2i+1)` for `i < X/2`, so a
product over `oddIdx X` splits into pair products over `Finset.range (X/2)`. -/
lemma oddIdx_prod_eq_prod_range {M : Type*} [CommMonoid M] (X : ℕ) (hX : Even X) (f : ℤ → M) :
    ∏ k ∈ oddIdx X, f k
      = ∏ i ∈ Finset.range (X/2), (f (2*(i:ℤ)+1) * f (-(2*(i:ℤ)+1))) := by
  obtain ⟨m, hm⟩ := hX
  subst hm
  rw [← two_mul, Nat.mul_div_right m (by norm_num : 0 < 2)]
  have h1 : ∏ k ∈ (Finset.range m).image (fun i : ℕ => 2*(i:ℤ)+1), f k
      = ∏ i ∈ Finset.range m, f (2*(i:ℤ)+1) := by
    apply Finset.prod_image
    intro a _ b _ hab
    simp only [] at hab
    omega
  have h2 : ∏ k ∈ (Finset.range m).image (fun i : ℕ => -(2*(i:ℤ)+1)), f k
      = ∏ i ∈ Finset.range m, f (-(2*(i:ℤ)+1)) := by
    apply Finset.prod_image
    intro a _ b _ hab
    simp only [] at hab
    omega
  rw [oddIdx_two_mul_eq_image_union m, Finset.prod_union (oddIdx_two_mul_image_disjoint m),
    h1, h2, ← Finset.prod_mul_distrib]

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_one_add_le_inv_one_sub_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `∏(1+a_i) ≤ 1/(1−Σ a_i)` for nonnegative `a_i` with `Σ a_i < 1`. -/
lemma prod_one_add_le_inv_one_sub_sum {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hs : ∑ i ∈ s, b i < 1) :
    ∏ i ∈ s, (1 + b i) ≤ 1 / (1 - ∑ i ∈ s, b i) := by
  classical
  revert hb hs
  refine Finset.induction_on s ?_ ?_
  · intro hb hs
    simp
  · intro a s ha ih hb hs
    rw [Finset.sum_insert ha] at hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hbs : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hba : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hss : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hbs
    have hst : ∑ i ∈ s, b i < 1 := by linarith
    have hD : 0 < 1 - ∑ i ∈ s, b i := by linarith
    have hE : 0 < 1 - (b a + ∑ i ∈ s, b i) := by linarith
    have ih' := ih hbs hst
    have hca : 0 ≤ 1 + b a := by linarith
    calc (1 + b a) * ∏ i ∈ s, (1 + b i)
        ≤ (1 + b a) * (1 / (1 - ∑ i ∈ s, b i)) := mul_le_mul_of_nonneg_left ih' hca
      _ ≤ 1 / (1 - (b a + ∑ i ∈ s, b i)) := by
            rw [mul_one_div, div_le_div_iff₀ hD hE]
            nlinarith [hba, hss, mul_nonneg hba hss, mul_self_nonneg (b a)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpD_pair_mul_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pair bound for the denominator factors: when `|k|·|l| ≤ R²` and `η ≤ |l|`, the product of the
two factors for `k` and `−k` is at most `R⁴ + 2R²|k|η`. -/
lemma bpD_pair_mul_le {R η : ℝ} {l k : ℤ} (hη : 0 ≤ η) (hR : 0 < R)
    (hkl : |(k:ℝ)| * |(l:ℝ)| ≤ R^2) (hlη : η ≤ |(l:ℝ)|) :
    bpD R η l k * bpD R η l (-k) ≤ R^4 + 2 * R^2 * |(k:ℝ)| * η := by
  -- Write `a = |k|`, `b = |l|`, `t = k·l`.  The hypotheses say `a·b ≤ R²` and `η ≤ b`.
  set a := |(k:ℝ)| with ha
  set b := |(l:ℝ)| with hb
  set t := (k:ℝ) * (l:ℝ) with ht
  have hab : a * b ≤ R^2 := hkl
  have hlη' : η ≤ b := hlη
  have hR2 : 0 < R^2 := pow_pos hR 2
  -- `|t| = a·b ≤ R²`, hence both `R² ± t` are nonnegative and the absolute values unfold.
  have htab : |t| = a * b := by rw [ht, ha, hb, abs_mul]
  have htle : |t| ≤ R^2 := by rw [htab]; exact hab
  have h1 : 0 ≤ R^2 - t := by
    have h := le_abs_self t
    linarith
  have h2 : 0 ≤ R^2 + t := by
    have h := neg_abs_le t
    linarith
  have hD1 : bpD R η l k = (R^2 - t) + a * η := by
    unfold bpD
    rw [← ht, ← ha, abs_of_nonneg h1]
  have hD2 : bpD R η l (-k) = (R^2 + t) + a * η := by
    unfold bpD
    rw [Int.cast_neg, neg_mul, ← ht, abs_neg, ← ha, sub_neg_eq_add, abs_of_nonneg h2]
  rw [hD1, hD2]
  -- The product is `(R² + aη)² - t²`, and `a²η² ≤ t²` because `η ≤ b` and `|t| = a·b`.
  have ht2 : t^2 = a^2 * b^2 := by rw [← sq_abs t, htab]; ring
  have hη2 : η^2 ≤ b^2 := by
    have h3 : 0 ≤ b - η := by linarith
    have h4 : 0 ≤ b + η := by linarith
    nlinarith [mul_nonneg h3 h4]
  have haη : a^2 * η^2 ≤ t^2 := by
    rw [ht2]
    exact mul_le_mul_of_nonneg_left hη2 (sq_nonneg a)
  have hprod : ((R^2 - t) + a*η) * ((R^2 + t) + a*η) = (R^2 + a*η)^2 - t^2 := by ring
  rw [hprod]
  nlinarith [haη]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_den_prod_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `∑_{i<m} (2i+1) = m²`. -/
lemma bp_sum_range_odd (m : ℕ) : ∑ i ∈ Finset.range m, (2*(i:ℝ) + 1) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Denominator product bound, BW (25) step (i): for `0 < η < 1/2`, `X ≥ 2` even, `X + η ≤ R` and odd
`l` with `|l| ≤ X`: `∏_{k ∈ oddIdx X} (|R² − k·l| + |k|·η) ≤ R^{2X}/(1 − η/2)`.
Route: pair `k` with `−k` (using `R² ≥ X² ≥ |k·l|`, so `|R² − k·l| = R² − |k|·|l|`), the pair product
equals `(R²+kη)² − k²l² ≤ R⁴(1 + 2kη/R²)` (as `|l| ≥ 1 > η`), there are `X/2 = m` pairs, and
`∏(1+a_j) ≤ 1/(1−Σa_j)` with `Σa_j = 2η·Σ_{i<m}(2i+1)/R² = ηX²/(2R²) ≤ η/2` since `X ≤ R`. -/
theorem bpOdd_den_prod_le {R η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {X : ℕ} (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X:ℝ) + η ≤ R) {l : ℤ} (hlo : Odd l) (hl : |l| ≤ (X:ℤ)) :
    ∏ k ∈ oddIdx X, bpD R η l k ≤ R^(2*X) / (1 - η/2) := by
  have hXeven : Even X := hXe
  obtain ⟨m, hm⟩ := hXe
  have hXm : X = 2*m := by omega
  have hm2 : X / 2 = m := by omega
  have hexp : 4*m = 2*X := by omega
  have hRpos : 0 < R := by
    have : (0:ℝ) < (X:ℝ) := by
      have : 0 < X := by omega
      exact_mod_cast this
    linarith
  have hR2pos : (0:ℝ) < R^2 := by positivity
  have hXnonneg : (0:ℝ) ≤ (X:ℝ) := by positivity
  have hXleR : (X:ℝ) ≤ R := by linarith
  have hX2R : (X:ℝ)^2 ≤ R^2 := sq_le_sq' (by linarith) hXleR
  have hlne : l ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := hlo
    omega
  have hl1 : (1:ℝ) ≤ |(l:ℝ)| := by
    have hpos : (0:ℤ) < |l| := abs_pos.mpr hlne
    have h1 : (1:ℤ) ≤ |l| := by omega
    exact_mod_cast h1
  have hlη : η ≤ |(l:ℝ)| := by linarith
  have hlX : |(l:ℝ)| ≤ (X:ℝ) := by exact_mod_cast hl
  have key : ∏ i ∈ Finset.range m,
        (bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1))) ≤ R^(2*X)/(1-η/2) := by
    -- (a) every pair product is nonnegative
    have hA0 : ∀ i ∈ Finset.range m,
        0 ≤ bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1)) := by
      intro i _
      exact mul_nonneg (by unfold bpD; positivity) (by unfold bpD; positivity)
    -- (b) pair bound `(R²+kη)² − k²l² ≤ R⁴ + 2R²|k|η`
    have hA1 : ∀ i ∈ Finset.range m,
        bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1))
          ≤ R^4 + 2*R^2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η := by
      intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      have hki : (((2*(i:ℤ)+1 : ℤ)):ℝ) = 2*(i:ℝ) + 1 := by push_cast; ring
      have hkabs : |(((2*(i:ℤ)+1 : ℤ)):ℝ)| = (((2*(i:ℤ)+1 : ℤ)):ℝ) :=
        abs_of_nonneg (by rw [hki]; positivity)
      have hkX : (((2*(i:ℤ)+1 : ℤ)):ℝ) ≤ (X:ℝ) := by
        have h1 : (2*(i:ℤ)+1) ≤ (X:ℤ) := by omega
        exact_mod_cast h1
      have hkl : |(((2*(i:ℤ)+1 : ℤ)):ℝ)| * |(l:ℝ)| ≤ R^2 := by
        rw [hkabs]
        have hmul := mul_le_mul hkX hlX (abs_nonneg _) hXnonneg
        nlinarith [hmul, hX2R]
      have hp := bpD_pair_mul_le (R := R) (η := η) (l := l) (k := (2*(i:ℤ)+1 : ℤ))
          (le_of_lt hη) hRpos hkl hlη
      rw [hkabs] at hp
      exact hp
    have hA := Finset.prod_le_prod hA0 hA1
    -- (c) factor out `R⁴` from every term
    have hB : ∏ i ∈ Finset.range m, (R^4 + 2*R^2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η)
        = R^(4*m) * ∏ i ∈ Finset.range m, (1 + 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2) := by
      have hR2 : R^2 ≠ 0 := ne_of_gt hR2pos
      have hfac : ∀ i ∈ Finset.range m,
          R^4 + 2*R^2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η
            = R^4 * (1 + 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2) := by
        intro i _
        field_simp
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    -- (d) `∏(1+a_i) ≤ 1/(1-Σa_i) ≤ 1/(1-η/2)`
    have hC : ∏ i ∈ Finset.range m, (1 + 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2) ≤ 1/(1-η/2) := by
      have hb : ∀ i ∈ Finset.range m, 0 ≤ 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2 := by
        intro i _
        have hKi : (0:ℝ) ≤ (((2*(i:ℤ)+1 : ℤ)):ℝ) := by
          have h2 : (0:ℤ) ≤ 2*(i:ℤ)+1 := by omega
          exact_mod_cast h2
        positivity
      have hKsm : ∑ i ∈ Finset.range m, (((2*(i:ℤ)+1 : ℤ)):ℝ) = (m:ℝ)^2 := by
        have hKi : ∀ i, (((2*(i:ℤ)+1 : ℤ)):ℝ) = 2*(i:ℝ)+1 := by
          intro i; push_cast; ring
        simp only [hKi]
        exact bp_sum_range_odd m
      have hsum : ∑ i ∈ Finset.range m, (2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2)
          = 2*η*(m:ℝ)^2/R^2 := by
        calc ∑ i ∈ Finset.range m, (2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2)
            = ∑ i ∈ Finset.range m, ((2*η/R^2) * (((2*(i:ℤ)+1 : ℤ)):ℝ)) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
          _ = (2*η/R^2) * ∑ i ∈ Finset.range m, (((2*(i:ℤ)+1 : ℤ)):ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ = (2*η/R^2) * (m:ℝ)^2 := by rw [hKsm]
          _ = 2*η*(m:ℝ)^2/R^2 := by ring
      have hsumle : 2*η*(m:ℝ)^2/R^2 ≤ η/2 := by
        rw [div_le_iff₀ hR2pos]
        have hm2' : (X:ℝ)^2 = 4*(m:ℝ)^2 := by rw [hXm]; push_cast; ring
        nlinarith [hX2R, hm2', hη]
      have h1 := prod_one_add_le_inv_one_sub_sum (Finset.range m)
          (fun i => 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2) hb (by rw [hsum]; linarith)
      refine le_trans h1 (one_div_le_one_div_of_le ?_ ?_)
      · linarith
      · linarith
    calc ∏ i ∈ Finset.range m,
            (bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1)))
        ≤ ∏ i ∈ Finset.range m, (R^4 + 2*R^2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η) := hA
      _ = R^(4*m) * ∏ i ∈ Finset.range m, (1 + 2*(((2*(i:ℤ)+1 : ℤ)):ℝ)*η/R^2) := hB
      _ ≤ R^(4*m) * (1/(1-η/2)) := mul_le_mul_of_nonneg_left hC (pow_nonneg (le_of_lt hRpos) _)
      _ = R^(2*X) / (1-η/2) := by rw [hexp, mul_one_div]
  have hprod := oddIdx_prod_eq_prod_range X hXeven (fun k => bpD R η l k)
  rw [hprod, hm2]
  exact key

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOddL1_reindex -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem bpOddL1_reindex {η : ℝ} {m : ℕ} (hm : 1 ≤ m) {i₀ : ℤ} (hi : -(m:ℤ) ≤ i₀)
    (hi' : i₀ ≤ (m:ℤ) - 1) :
    ∏ k ∈ (oddIdx (2*m)).erase (2*i₀+1), (|(k:ℝ) - ((2*i₀+1 : ℤ) : ℝ)| - η)
      = ∏ d ∈ (Finset.Icc (-(((m:ℤ)+i₀).toNat : ℤ)) ((((m:ℤ)-1-i₀).toNat : ℤ))).erase 0,
          (2*|(d:ℝ)| - η) := by
  have hc : 0 ≤ (m:ℤ) + i₀ := by omega
  have hd : 0 ≤ (m:ℤ) - 1 - i₀ := by omega
  have eA : -(((m:ℤ)+i₀).toNat : ℤ) = -((m:ℤ)+i₀) := by rw [Int.toNat_of_nonneg hc]
  have eB : ((((m:ℤ)-1-i₀).toNat : ℤ)) = (m:ℤ)-1-i₀ := Int.toNat_of_nonneg hd
  rw [eA, eB]
  have himg : oddIdx (2*m) =
      (Finset.Icc (-((m:ℤ)+i₀)) ((m:ℤ)-1-i₀)).image (fun d : ℤ => 2*i₀+1+2*d) := by
    ext k
    rw [mem_oddIdx_iff, Finset.mem_image]
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, rfl⟩, h1, h2⟩
      exact ⟨j - i₀, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨d, ⟨h1, h2⟩, heq⟩
      rw [← heq]
      exact ⟨⟨i₀ + d, by ring⟩, by omega, by omega⟩
  have hinj : Function.Injective (fun d : ℤ => 2*i₀+1+2*d) := by
    intro a b hab
    have h2 : 2*a = 2*b := by linarith
    exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h2
  have herase : (oddIdx (2*m)).erase (2*i₀+1)
      = ((Finset.Icc (-((m:ℤ)+i₀)) ((m:ℤ)-1-i₀)).erase 0).image (fun d : ℤ => 2*i₀+1+2*d) := by
    rw [himg, Finset.image_erase hinj (Finset.Icc (-((m:ℤ)+i₀)) ((m:ℤ)-1-i₀)) 0]
    simp only [mul_zero, add_zero]
  rw [herase, Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro d hdmem
  have hterm : ((2*i₀+1+2*d : ℤ) : ℝ) - ((2*i₀+1 : ℤ) : ℝ) = 2*(d:ℝ) := by push_cast; ring
  rw [hterm, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_dist_reindex -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Split the product over the `d`-range `Icc (-P) Q` (with `0` erased) into its positive part
`1 ≤ d ≤ Q` and negative part `-(P) ≤ d ≤ -1`; the two intervals are disjoint. -/
lemma bpOdd_split_erase {η : ℝ} (P Q : ℕ) :
    ∏ d ∈ (Finset.Icc (-(P:ℤ)) (Q:ℤ)).erase 0, (2*|(d:ℝ)| - η)
      = (∏ d ∈ Finset.Icc (1:ℤ) (Q:ℤ), (2*|(d:ℝ)| - η))
        * (∏ d ∈ Finset.Icc (-(P:ℤ)) (-1:ℤ), (2*|(d:ℝ)| - η)) := by
  have hset : (Finset.Icc (-(P:ℤ)) (Q:ℤ)).erase 0
      = Finset.Icc (1:ℤ) (Q:ℤ) ∪ Finset.Icc (-(P:ℤ)) (-1:ℤ) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hd0, h1, h2⟩
      rcases lt_or_gt_of_ne hd0 with h | h
      · right; omega
      · left; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, by omega, h2⟩
      · exact ⟨by omega, h1, by omega⟩
  have hdisj : Disjoint (Finset.Icc (1:ℤ) (Q:ℤ)) (Finset.Icc (-(P:ℤ)) (-1:ℤ)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hset, Finset.prod_union hdisj]

/-- The positive half: reindexing `d ∈ Icc 1 Q` by `d = t+1` gives `∏_{t<Q}(2t+2-η)`. -/
lemma bpOdd_pos_range {η : ℝ} (Q : ℕ) :
    (∏ d ∈ Finset.Icc (1:ℤ) (Q:ℤ), (2*|(d:ℝ)| - η))
      = ∏ t ∈ Finset.range Q, (2*(t:ℝ) + 2 - η) := by
  refine Finset.prod_bij' (fun d _ => (d - 1).toNat) (fun t _ => (t:ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    rw [Finset.mem_range]
    have hto : (((d - 1).toNat : ℤ)) = d - 1 := Int.toNat_of_nonneg (by omega)
    have : (((d - 1).toNat : ℤ)) < (Q:ℤ) := by omega
    exact_mod_cast this
  · intro t ht
    simp only [Finset.mem_range] at ht
    simp only [Finset.mem_Icc]
    omega
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    have hto : (((d - 1).toNat : ℤ)) = d - 1 := Int.toNat_of_nonneg (by omega)
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    rw [show ((t:ℤ) + 1 - 1) = (t:ℤ) by ring, Int.toNat_natCast]
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    have hto : (((d - 1).toNat : ℤ)) = d - 1 := Int.toNat_of_nonneg (by omega)
    have hcast : ((d - 1).toNat : ℝ) = (d:ℝ) - 1 := by
      rw [← Int.cast_natCast (R := ℝ), hto]
      push_cast
      ring
    have hdpos : (0:ℝ) ≤ (d:ℝ) := by
      have : (0:ℤ) ≤ d := by omega
      exact_mod_cast this
    rw [hcast, abs_of_nonneg hdpos]
    ring

/-- The negative half: `d ∈ Icc (-(P)) (-1)` maps to `Icc 1 P` by `d ↦ -d`, reducing to the
positive half. -/
lemma bpOdd_neg_range {η : ℝ} (P : ℕ) :
    (∏ d ∈ Finset.Icc (-(P:ℤ)) (-1:ℤ), (2*|(d:ℝ)| - η))
      = ∏ t ∈ Finset.range P, (2*(t:ℝ) + 2 - η) := by
  rw [← bpOdd_pos_range (η := η) P]
  refine Finset.prod_bij' (fun d _ => -d) (fun d _ => -d) ?_ ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
  · intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
  · intro d hd; ring
  · intro d hd; ring
  · intro d hd; simp only [Int.cast_neg, abs_neg]

/-- Reindexing the product of distances: with `l = 2i₀+1`, `−m ≤ i₀ ≤ m−1`, the map
`k ↦ (k−l)/2` is a bijection from `(oddIdx (2m)).erase l` onto `(Icc (−P) Q).erase 0`,
`P = m+i₀`, `Q = m−1−i₀`, sending `|k − l|` to `2|d|`; splitting the `d > 0` from the `d < 0`
half (reindexing `d ↦ −d`) and shifting `d ↦ d+1` turns it into `bpG η P Q`. -/
theorem bpOdd_dist_reindex {η : ℝ} {m : ℕ} (hm : 1 ≤ m) {i₀ : ℤ} (hi : -(m:ℤ) ≤ i₀)
    (hi' : i₀ ≤ (m:ℤ) - 1) :
    bpG η (((m:ℤ) - 1 - i₀).toNat) (((m:ℤ) + i₀).toNat)
      = ∏ k ∈ (oddIdx (2*m)).erase (2*i₀+1), (|(k:ℝ) - ((2*i₀+1 : ℤ) : ℝ)| - η) := by
  rw [bpOddL1_reindex hm hi hi']
  rw [bpOdd_split_erase]
  rw [bpOdd_pos_range (η := η), bpOdd_neg_range (η := η)]
  unfold bpG
  rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_dist_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Auxiliary: `bpOddF η n = ∏_{t<n} (2t+2−η)` is the single-factor product whose product
over the two blocks `A`, `B` gives `bpG η A B`. -/

noncomputable def bpOddF (η : ℝ) (n : ℕ) : ℝ :=
  ∏ t ∈ Finset.range n, (2*(t:ℝ) + 2 - η)

lemma bpG_eq_bpOddF (η : ℝ) (A B : ℕ) : bpG η A B = bpOddF η A * bpOddF η B := rfl

lemma bpOddF_nonneg {η : ℝ} (hη : η ≤ 2) (n : ℕ) : 0 ≤ bpOddF η n := by
  unfold bpOddF
  apply Finset.prod_nonneg
  intro t ht
  have : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg t
  linarith

lemma bpOddF_pos {η : ℝ} (hη : η < 2) (n : ℕ) : 0 < bpOddF η n := by
  unfold bpOddF
  apply Finset.prod_pos
  intro t ht
  have : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg t
  linarith

lemma bpOddF_add (η : ℝ) (i j : ℕ) :
    bpOddF η (i + j) = bpOddF η i * ∏ t ∈ Finset.range j, (2*((i+t:ℕ):ℝ) + 2 - η) := by
  unfold bpOddF
  rw [Finset.prod_range_add]

lemma bpG_comm (η : ℝ) (A B : ℕ) : bpG η A B = bpG η B A := by
  rw [bpG_eq_bpOddF, bpG_eq_bpOddF, mul_comm]

/-- Shift of the index: `bpOddF η m = (2−η)·∏_{t<m−1}(2t+4−η)`. -/
lemma bpOddF_shift (η : ℝ) (n : ℕ) :
    bpOddF η (n+1) = (∏ t ∈ Finset.range n, (2*(t:ℝ) + 4 - η)) * (2 - η) := by
  unfold bpOddF
  rw [Finset.prod_range_succ']
  congr 1
  · apply Finset.prod_congr rfl
    intro t ht
    push_cast
    ring
  · ring

/-- The balanced split is the minimum, quantitatively: at `A = m−1`, `B = m` the value
`bpG η (m−1) m` is at least `2(1−η/2)·bpNum m`, by comparing `(2t+2−η)(2t+4−η) ≥ (2t+1)(2t+3)`
term by term (difference `(1−η)(4t+5−η) ≥ 0`). -/
lemma bpG_balanced_lower {η : ℝ} (hη : η ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    2 * (1 - η/2) * bpNum m ≤ bpG η (m - 1) m := by
  have hshift : bpOddF η m = (∏ t ∈ Finset.range (m-1), (2*(t:ℝ) + 4 - η)) * (2 - η) := by
    have h := bpOddF_shift η (m-1)
    rwa [Nat.sub_add_cancel hm] at h
  have h2η : 2 * (1 - η/2) = 2 - η := by ring
  rw [h2η, bpG_eq_bpOddF, hshift]
  unfold bpNum
  have hND : bpOddF η (m-1) * (∏ t ∈ Finset.range (m-1), (2*(t:ℝ) + 4 - η))
      = ∏ t ∈ Finset.range (m-1), ((2*(t:ℝ)+2-η)*(2*(t:ℝ)+4-η)) := by
    rw [bpOddF, Finset.prod_mul_distrib]
  have hpt : (∏ t ∈ Finset.range (m-1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)))
      ≤ ∏ t ∈ Finset.range (m-1), ((2*(t:ℝ)+2-η)*(2*(t:ℝ)+4-η)) := by
    apply Finset.prod_le_prod
    · intro t ht
      have ht0 : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg t
      have ha : (0:ℝ) ≤ 2*(t:ℝ)+1 := by linarith
      have hb : (0:ℝ) ≤ 2*(t:ℝ)+3 := by linarith
      exact mul_nonneg ha hb
    · intro t ht
      have ht0 : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg t
      have h1 : (0:ℝ) ≤ 1 - η := by linarith
      have h2 : (0:ℝ) ≤ 4*(t:ℝ) + 5 - η := by linarith
      nlinarith [mul_nonneg h1 h2]
  have hmain : (∏ t ∈ Finset.range (m-1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)))
      ≤ bpOddF η (m-1) * (∏ t ∈ Finset.range (m-1), (2*(t:ℝ) + 4 - η)) := by
    rw [hND]; exact hpt
  have hpos : (0:ℝ) ≤ 2 - η := by linarith
  have e1 := mul_le_mul_of_nonneg_left hmain hpos
  have e2 : (2 - η) * (bpOddF η (m-1) * (∏ t ∈ Finset.range (m-1), (2*(t:ℝ) + 4 - η)))
      = bpOddF η (m-1) * ((∏ t ∈ Finset.range (m-1), (2*(t:ℝ) + 4 - η)) * (2 - η)) := by ring
  linarith [e1, e2]

/-- The balanced split minimises `bpG` over `A + B = 2m−1`: when `A ≤ m−1` (so `B = m + k`
with `k = m−1−A`), both factors decompose as `bpOddF A · (extra)` and `bpOddF m · (extra)`,
and the two `extra` products compare term by term. -/
lemma bpG_balanced_min {η : ℝ} (hη : η < 2) {m A B : ℕ} (hm : 1 ≤ m)
    (hAB : A + B = 2*m - 1) (hA : A ≤ m - 1) :
    bpG η (m - 1) m ≤ bpG η A B := by
  set k := (m - 1) - A with hk
  have hAk : A + k = m - 1 := by omega
  have hBk : m + k = B := by omega
  have h1 : bpOddF η (m - 1)
      = bpOddF η A * (∏ t ∈ Finset.range k, (2*((A+t:ℕ):ℝ)+2-η)) := by
    rw [← hAk]; exact bpOddF_add η A k
  have h2 : bpOddF η B
      = bpOddF η m * (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η)) := by
    rw [← hBk]; exact bpOddF_add η m k
  have hpt : (∏ t ∈ Finset.range k, (2*((A+t:ℕ):ℝ)+2-η))
      ≤ (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η)) := by
    apply Finset.prod_le_prod
    · intro t ht
      have : (0:ℝ) ≤ ((A+t:ℕ):ℝ) := Nat.cast_nonneg _
      linarith
    · intro t ht
      have hle : A + t ≤ m + t := by omega
      have hcast : ((A+t:ℕ):ℝ) ≤ ((m+t:ℕ):ℝ) := by exact_mod_cast hle
      linarith
  have hFA : (0:ℝ) ≤ bpOddF η A := bpOddF_nonneg (by linarith) A
  have hFm : (0:ℝ) ≤ bpOddF η m := bpOddF_nonneg (by linarith) m
  rw [bpG_eq_bpOddF, bpG_eq_bpOddF, h1, h2]
  have e1 : bpOddF η A * (∏ t ∈ Finset.range k, (2*((A+t:ℕ):ℝ)+2-η))
      ≤ bpOddF η A * (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η)) :=
    mul_le_mul_of_nonneg_left hpt hFA
  have e2 : bpOddF η A * (∏ t ∈ Finset.range k, (2*((A+t:ℕ):ℝ)+2-η)) * bpOddF η m
      ≤ bpOddF η A * (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η)) * bpOddF η m :=
    mul_le_mul_of_nonneg_right e1 hFm
  have e3 : bpOddF η A * (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η)) * bpOddF η m
      = bpOddF η A * (bpOddF η m * (∏ t ∈ Finset.range k, (2*((m+t:ℕ):ℝ)+2-η))) := by ring
  linarith [e2, e3]

/-- Minimisation of `bpG η A B = ∏_{t<A}(2t+2−η)·∏_{t<B}(2t+2−η)` over `A + B = 2m−1`:
the ratio of consecutive values is `(2A+2−η)/(2B−η)`, so the minimum sits at the balanced split
`{A,B} = {m−1,m}`; there `bpG η (m−1) m = (2−η)·∏_{t=1}^{m−1}(2t−η)(2t+2−η)`, and
`(2t−η)(2t+2−η) − (2t−1)(2t+1) = 4t(1−η) + (1−η)² ≥ 0` gives
`bpG η (m−1) m ≥ (2−η)·bpNum m = 2(1−η/2)·bpNum m`. -/
theorem bpOdd_dist_arith {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {m : ℕ} (hm : 1 ≤ m) {A B : ℕ}
    (hAB : A + B = 2*m - 1) :
    2 * (1 - η/2) * bpNum m ≤ bpG η A B := by
  have hη2 : η < 2 := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hlow := bpG_balanced_lower (η := η) hη1 hm
  by_cases hAle : A ≤ m - 1
  · exact le_trans hlow (bpG_balanced_min hη2 hm hAB hAle)
  · have hB : B ≤ m - 1 := by omega
    have hBA : B + A = 2*m - 1 := by omega
    have hmin := bpG_balanced_min (η := η) hη2 hm hBA hB
    calc 2 * (1 - η/2) * bpNum m ≤ bpG η (m - 1) m := hlow
      _ ≤ bpG η B A := hmin
      _ = bpG η A B := bpG_comm η B A

end Work.BW

end

/- SOURCE: Submission.Work.BW.num25_even -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `u ≥ 0`, `log (1+u) ≤ u - u²/2 + u³/3` (three-term upper bound for the log series). -/
lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 := by
  have hderiv : ∀ x : ℝ, -1 < x →
      HasDerivAt (fun x : ℝ => x - x^2/2 + x^3/3 - Real.log (1 + x)) (x^3/(1+x)) x := by
    intro x hx
    have hx0 : (1:ℝ) + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => x - x^2/2 + x^3/3) (1 - x + x^2) x := by
      have hx1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
      have hx2 : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
      have hx3 : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
      have h := (hx1.sub (hx2.div_const 2)).add (hx3.div_const 3)
      convert h using 1 <;> first | rfl | ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1/(1+x)) x := by
      have hx' : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have := hx'.log hx0
      convert this using 1 <;> first | rfl | ring
    have h := h1.sub h2
    have hv : (1 - x + x^2) - 1/(1+x) = x^3/(1+x) := by
      field_simp <;> ring_nf
    rw [hv] at h
    exact h
  have hmono : MonotoneOn (fun x : ℝ => x - x^2/2 + x^3/3 - Real.log (1 + x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · apply ContinuousOn.sub
      · fun_prop
      · apply ContinuousOn.log _ _
        · fun_prop
        · intro x hx; simp only [Set.mem_Ici] at hx; linarith
    · rw [interior_Ici]
      intro x hx
      exact (hderiv x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx0 : 0 < x := hx
      rw [(hderiv x (by linarith)).deriv]
      positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [Set.mem_Ici] at h0
  simp at h0
  linarith

/-- `4π/e² ≤ 2`, equivalently `2π ≤ e²`. -/
lemma base_ineq : 4*Real.pi/Real.exp 2 ≤ 2 := by
  rw [div_le_iff₀ (Real.exp_pos 2)]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 2 = (Real.exp 1)^2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
  have h7 : (7.29 : ℝ) < Real.exp 2 := by
    rw [he2]; nlinarith [he1, Real.exp_pos 1]
  nlinarith [Real.pi_lt_d2, h7]

/-- Induction step: `(2m+2)^{2m} ≤ (4m²-1)·(2m)^{2m-2}·e²` for `m ≥ 1`. -/
lemma core_ineq (m : ℕ) (hm : 1 ≤ m) :
    (2*(m:ℝ)+2)^(2*m) ≤ (4*(m:ℝ)^2 - 1)*(2*(m:ℝ))^(2*(m-1))*Real.exp 2 := by
  have hn1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith
  have hcast2 : ((2*m : ℕ) : ℝ) = 2*(m:ℝ) := by push_cast; ring
  have h4 : (0:ℝ) < 4*(m:ℝ)^2 - 1 := by nlinarith [hn1, sq_nonneg ((m:ℝ)-1)]
  have h4ne : (4*(m:ℝ)^2 - 1) ≠ 0 := ne_of_gt h4
  have h1m : (0:ℝ) < 1 - 1/(4*(m:ℝ)^2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [hn1, sq_nonneg ((m:ℝ)-1)]
  have hlog1 : Real.log (1 + (m:ℝ)⁻¹) ≤ (m:ℝ)⁻¹ - ((m:ℝ)⁻¹)^2/2 + ((m:ℝ)⁻¹)^3/3 :=
    log_one_add_le_cubic (by positivity)
  have hlog2 : -(1/(4*(m:ℝ)^2 - 1)) ≤ Real.log (1 - 1/(4*(m:ℝ)^2)) := by
    have h := Real.one_sub_inv_le_log_of_pos h1m
    have heq : (1:ℝ) - (1 - 1/(4*(m:ℝ)^2))⁻¹ = -(1/(4*(m:ℝ)^2 - 1)) := by
      field_simp <;> ring_nf
    rwa [heq] at h
  have hpoly : (1:ℝ)/(m:ℝ) - 2/(3*(m:ℝ)^2) ≥ 1/(4*(m:ℝ)^2 - 1) := by
    have hnum : (0:ℝ) ≤ 12*(m:ℝ)^3 - 11*(m:ℝ)^2 - 3*(m:ℝ) + 2 := by
      have hfac : 12*(m:ℝ)^3 - 11*(m:ℝ)^2 - 3*(m:ℝ) + 2
          = ((m:ℝ)-1)*(12*(m:ℝ)^2 + (m:ℝ) - 2) := by ring
      rw [hfac]
      apply mul_nonneg (by linarith)
      nlinarith [hn1]
    have h3m2 : (0:ℝ) < 3*(m:ℝ)^2 := by positivity
    have hL : (1:ℝ)/(m:ℝ) - 2/(3*(m:ℝ)^2) = (3*(m:ℝ) - 2)/(3*(m:ℝ)^2) := by
      field_simp <;> ring
    rw [ge_iff_le, hL, div_le_div_iff₀ h4 h3m2]
    nlinarith [hnum]
  have hkey : (2*(m:ℝ)) * Real.log (1 + (m:ℝ)⁻¹) ≤ 2 + Real.log (1 - 1/(4*(m:ℝ)^2)) := by
    have step1 : (2*(m:ℝ)) * Real.log (1 + (m:ℝ)⁻¹) ≤ 2 - 1/(m:ℝ) + 2/(3*(m:ℝ)^2) := by
      refine (mul_le_mul_of_nonneg_left hlog1 (by positivity)).trans (le_of_eq ?_)
      field_simp <;> ring_nf
    linarith [step1, hpoly, hlog2]
  have hcore : (1 + (m:ℝ)⁻¹)^(2*m) ≤ Real.exp 2 * (1 - 1/(4*(m:ℝ)^2)) := by
    have hA : (1 + (m:ℝ)⁻¹)^(2*m)
        = Real.exp ((2*(m:ℝ)) * Real.log (1 + (m:ℝ)⁻¹)) := by
      rw [← Real.exp_log (pow_pos (by positivity) _), Real.log_pow, hcast2]
    have hB : Real.exp 2 * (1 - 1/(4*(m:ℝ)^2))
        = Real.exp (2 + Real.log (1 - 1/(4*(m:ℝ)^2))) := by
      rw [Real.exp_add, Real.exp_log h1m]
    rw [hA, hB, Real.exp_le_exp]
    exact hkey
  calc (2*(m:ℝ)+2)^(2*m)
      = (2*(m:ℝ))^(2*m) * (1 + (m:ℝ)⁻¹)^(2*m) := by
        rw [← mul_pow]
        congr 1
        field_simp <;> ring_nf
    _ = (2*(m:ℝ))^(2*(m-1)) * (2*(m:ℝ))^2 * (1 + (m:ℝ)⁻¹)^(2*m) := by
        rw [show 2*m = 2*(m-1)+2 by omega, pow_add]
    _ ≤ (2*(m:ℝ))^(2*(m-1)) * (2*(m:ℝ))^2 * (Real.exp 2 * (1 - 1/(4*(m:ℝ)^2))) := by
        apply mul_le_mul_of_nonneg_left hcore
        positivity
    _ = (4*(m:ℝ)^2 - 1)*(2*(m:ℝ))^(2*(m-1))*Real.exp 2 := by
        field_simp <;> ring_nf

/-- Double-factorial growth used by BW (25): for `X = 2m`, `2·(2m−3)!!(2m−1)!! ≥ 4πX^{X−2}/e^X`,
checked numerically for all `m ≥ 1` (worst margin `e²/(2π) ≈ 1.176`, at `m = 1`; growing in `m`).
Notice `(2m−3)!!(2m−1)!! = ∏_{t=1}^{m−1}(4t²−1) = ∏_{t=0}^{m−2}((2t+1)(2t+3))`. -/
theorem num25_even (m : ℕ) (hm : 1 ≤ m) :
    4 * Real.pi * (2 * m : ℝ) ^ (2 * m - 2) / Real.exp (2 * m : ℝ)
      ≤ 2 * ∏ t ∈ Finset.range (m - 1), ((2 * (t : ℝ) + 1) * (2 * (t : ℝ) + 3)) := by
  have key : ∀ k : ℕ, 1 ≤ k →
      4 * Real.pi * (2*(k:ℝ))^(2*(k-1)) / Real.exp (2*(k:ℝ))
        ≤ 2 * ∏ t ∈ Finset.range (k - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using base_ineq
    | succ n hn ih =>
      have hstep := core_ineq n hn
      have hsucc : (∏ t ∈ Finset.range n, ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)))
          = (∏ t ∈ Finset.range (n - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)))
            * ((2*((n-1:ℕ):ℝ)+1)*(2*((n-1:ℕ):ℝ)+3)) := by
        nth_rewrite 1 [show n = (n-1)+1 by omega]
        rw [Finset.prod_range_succ]
      have hc : ((n-1:ℕ):ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
      have hf : (2*((n-1:ℕ):ℝ)+1)*(2*((n-1:ℕ):ℝ)+3) = 4*(n:ℝ)^2 - 1 := by
        rw [hc]; ring
      have hRn : (2 * ∏ t ∈ Finset.range ((n+1) - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3)))
          = (2 * ∏ t ∈ Finset.range (n - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3))) * (4*(n:ℝ)^2 - 1) := by
        rw [show (n+1)-1 = n by omega, hsucc, hf]
        ring
      have hb : (0:ℝ) ≤ 4*(n:ℝ)^2 - 1 := by
        have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        nlinarith [sq_nonneg ((n:ℝ) - 1), h]
      have hLstep : 4*Real.pi*(2*(n:ℝ)+2)^(2*n)/Real.exp (2*(n:ℝ)+2)
          ≤ (4*(n:ℝ)^2 - 1) * (4*Real.pi*(2*(n:ℝ))^(2*(n-1))/Real.exp (2*(n:ℝ))) := by
        have h1 : 4*Real.pi*(2*(n:ℝ)+2)^(2*n)/Real.exp (2*(n:ℝ)+2)
            ≤ 4*Real.pi*((4*(n:ℝ)^2-1)*(2*(n:ℝ))^(2*(n-1))*Real.exp 2)/Real.exp (2*(n:ℝ)+2) := by
          apply div_le_div_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hstep (by positivity)
          · exact (Real.exp_pos _).le
        refine h1.trans (le_of_eq ?_)
        rw [show (2*(n:ℝ)+2) = 2*(n:ℝ) + 2 by ring, Real.exp_add]
        field_simp
      have hcast : ((n+1:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; ring
      have he : 2*((n+1)-1) = 2*n := by omega
      have hb2 : (2:ℝ)*((n:ℝ)+1) = 2*(n:ℝ)+2 := by ring
      have h2 : 4*Real.pi*(2*((n+1:ℕ):ℝ))^(2*((n+1)-1))/Real.exp (2*((n+1:ℕ):ℝ))
          = 4*Real.pi*(2*(n:ℝ)+2)^(2*n)/Real.exp (2*(n:ℝ)+2) := by
        rw [hcast, he, hb2]
      rw [h2, hRn]
      calc 4*Real.pi*(2*(n:ℝ)+2)^(2*n)/Real.exp (2*(n:ℝ)+2)
          ≤ (4*(n:ℝ)^2 - 1) * (4*Real.pi*(2*(n:ℝ))^(2*(n-1))/Real.exp (2*(n:ℝ))) := hLstep
        _ ≤ (4*(n:ℝ)^2 - 1) * (2 * ∏ t ∈ Finset.range (n - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3))) := by
              apply mul_le_mul_of_nonneg_left ih hb
        _ = (2 * ∏ t ∈ Finset.range (n - 1), ((2*(t:ℝ)+1)*(2*(t:ℝ)+3))) * (4*(n:ℝ)^2 - 1) := by ring
  have h2 : 2*m - 2 = 2*(m-1) := by omega
  rw [h2]
  exact key m hm

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_num25 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Double-factorial growth, BW (25) step (iii): with `X = 2m`,
`4πX^{X−2}/e^X ≤ 2·(2m−1)!!(2m−3)!! = 2·bpNum m`. (Same content as the sibling node
`Work.BW.num25_even`, which is currently still `sorry`: if that node has been proved, derive this by
`simpa [bpNum]`; otherwise prove it directly.) Tight at `m = 1` (margin `e²/(2π) ≈ 1.176`), growing
in `m`. Suggested route: `bpNum m = ∏_{t=1}^{m−1}(4t²−1) ≥ 2^{2m−3}((m−1)!)²·(1/2)` from
`∏(1−1/(4t²)) ≥ 1 − (1/4)Σ_t 1/t² ≥ 1/2`, plus `(m−1)! ≥ (e²/2)m^{m−1}e^{−m}` (induction, base
`m = 2`, step needs `(1+1/m)^m ≤ e`), and `e⁴ ≥ 16π`. -/
theorem bpOdd_num25 (m : ℕ) (hm : 1 ≤ m) :
    4 * Real.pi * ((2*m : ℕ) : ℝ) ^ (2*m - 2) / Real.exp (((2*m : ℕ) : ℝ)) ≤ 2 * bpNum m := by
  simpa [bpNum, Nat.cast_mul] using num25_even m hm

end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_card -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The odd integers in `[−X, X]` are `X` in number, for even `X`; `oddIdx X` is the index set of
`bprodOdd`. Route: `X = 2m`, bijection `j ↦ 2j+1` from `Icc (−m) (m−1)`, or peel `±(M+1)`. -/
theorem bpOdd_card {X : ℕ} (hXe : Even X) : (oddIdx X).card = X := by
  obtain ⟨m, rfl⟩ := hXe
  have hm : m + m = 2 * m := by ring
  rw [hm]
  have himg : oddIdx (2*m) =
      (Finset.Icc (-(m:ℤ)) ((m:ℤ)-1)).image (fun j : ℤ => 2*j+1) := by
    ext k
    rw [mem_oddIdx_iff, Finset.mem_image]
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, rfl⟩, h1, h2⟩
      exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, heq⟩
      exact ⟨⟨j, heq.symm⟩, by omega, by omega⟩
  rw [himg]
  have hinj : Function.Injective (fun j : ℤ => 2*j+1) := by intro a b h; linarith
  rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
  have h2 : ((m:ℤ) - 1 + 1 - (-(m:ℤ))) = ((2*m : ℕ) : ℤ) := by push_cast; ring
  rw [h2, Int.toNat_natCast]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprodOdd_norm_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

lemma two_le_abs_sub_odd {k l : ℤ} (hk : Odd k) (hl : Odd l) (hne : k ≠ l) :
    (2:ℝ) ≤ |(k:ℝ) - (l:ℝ)| := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hl
  have hab : a ≠ b := by rintro rfl; exact hne (by rw [ha, hb])
  have h1 : k - l = 2 * (a - b) := by omega
  have h2 : (2:ℤ) ≤ |k - l| := by
    rw [h1, abs_mul]
    have h3 : (1:ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    have h4 : |(2:ℤ)| = 2 := by norm_num
    rw [h4]
    linarith
  have h5 : ((|k - l| : ℤ) : ℝ) = |(k:ℝ) - (l:ℝ)| := by
    rw [Int.cast_abs]
    push_cast
    ring
  calc (2:ℝ) = ((2:ℤ):ℝ) := by norm_num
    _ ≤ ((|k - l| : ℤ) : ℝ) := by exact_mod_cast h2
    _ = |(k:ℝ) - (l:ℝ)| := h5

lemma bpU_le_norm {η : ℝ} (hη' : η < 1/2) {l k : ℤ} (hko : Odd k) (hlo : Odd l) {z : ℂ}
    (hz : ‖z - (l:ℂ)‖ = η) : bpU η l k ≤ ‖z - (k:ℂ)‖ := by
  have hcast : ‖(k:ℂ) - (l:ℂ)‖ = |(k:ℝ) - (l:ℝ)| := by
    have h1 : (k:ℂ) - (l:ℂ) = ((k - l : ℤ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_intCast]
    congr 1
    push_cast
    ring
  have hdist : |(k:ℝ) - (l:ℝ)| - η ≤ ‖z - (k:ℂ)‖ := by
    have h1 : |(k:ℝ) - (l:ℝ)| - η ≤ ‖(k:ℂ) - z‖ := by
      have h2 := norm_sub_norm_le ((k:ℂ) - (l:ℂ)) (z - (l:ℂ))
      have h3 : ((k:ℂ) - (l:ℂ)) - (z - (l:ℂ)) = (k:ℂ) - z := by ring
      rw [h3, hcast, hz] at h2
      exact h2
    rwa [norm_sub_rev] at h1
  unfold bpU
  refine max_le ?_ hdist
  rcases eq_or_ne k l with rfl | hne
  · exact le_of_eq hz.symm
  · have h2 := two_le_abs_sub_odd hko hlo hne
    linarith

lemma bpU_eq_of_ne {η : ℝ} (hη' : η < 1/2) {l k : ℤ} (hk : Odd k) (hl : Odd l) (hne : k ≠ l) :
    bpU η l k = |(k:ℝ) - (l:ℝ)| - η := by
  unfold bpU
  rw [max_eq_right]
  linarith [two_le_abs_sub_odd hk hl hne]

lemma prod_bpU {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {X : ℕ} {l : ℤ} (hlo : Odd l)
    (hlmem : l ∈ oddIdx X) :
    ∏ k ∈ oddIdx X, bpU η l k = η * ∏ k ∈ (oddIdx X).erase l, (|(k:ℝ) - (l:ℝ)| - η) := by
  have h1 : (∏ k ∈ (oddIdx X).erase l, bpU η l k) * bpU η l l = ∏ k ∈ oddIdx X, bpU η l k :=
    Finset.prod_erase_mul (oddIdx X) (fun k => bpU η l k) hlmem
  rw [← h1]
  have h2 : bpU η l l = η := by
    unfold bpU
    rw [sub_self, abs_zero, zero_sub, max_eq_left (by linarith)]
  have h3 : ∏ k ∈ (oddIdx X).erase l, bpU η l k
      = ∏ k ∈ (oddIdx X).erase l, (|(k:ℝ) - (l:ℝ)| - η) := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    exact bpU_eq_of_ne hη' (mem_oddIdx.mp (Finset.mem_of_mem_erase hk)).1 hlo
      (fun h => by rw [h] at hk; simp at hk)
  rw [h2, h3]
  ring

lemma bpDen_lt {R η : ℝ} (hη : 0 < η) {X : ℕ} (hX : 2 ≤ X) (hXR : (X:ℝ) + η ≤ R)
    {l k : ℤ} (hl : |l| ≤ (X:ℤ)) (hk : k ∈ oddIdx X) :
    |(k:ℝ)| * (|(l:ℝ)| + η) < R^2 := by
  have hkI := mem_oddIdx_iff.mp hk
  have hkab : |(k:ℝ)| ≤ (X:ℝ) := by
    have h1 : |k| ≤ (X:ℤ) := abs_le.mpr ⟨hkI.2.1, hkI.2.2⟩
    exact_mod_cast h1
  have hlab : |(l:ℝ)| ≤ (X:ℝ) := by exact_mod_cast hl
  have h2 : |(k:ℝ)| * (|(l:ℝ)| + η) ≤ (X:ℝ) * ((X:ℝ) + η) :=
    mul_le_mul hkab (by linarith) (by positivity) (by positivity)
  have h3 : (X:ℝ) * ((X:ℝ) + η) < ((X:ℝ) + η)^2 := by
    nlinarith [hη, (Nat.cast_nonneg X : (0:ℝ) ≤ (X:ℝ))]
  have h4 : ((X:ℝ) + η)^2 ≤ R^2 := by
    have h5 : (0:ℝ) ≤ (X:ℝ) + η := by linarith
    nlinarith [mul_self_le_mul_self h5 hXR]
  linarith

theorem bprodOdd_lower {R η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {X : ℕ} (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X:ℝ) + η ≤ R) {l : ℤ} (hlo : Odd l) (hl : |l| ≤ (X:ℤ))
    {z : ℂ} (hz : ‖z - (l:ℂ)‖ = η) :
    R^X * η * (∏ k ∈ (oddIdx X).erase l, (|(k:ℝ) - (l:ℝ)| - η)) / (∏ k ∈ oddIdx X, bpD R η l k)
      ≤ ‖bprodOdd R X z‖ := by
  have hR : 0 < R := by
    have h1 : (2:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
    linarith
  have hlmem : l ∈ oddIdx X := by
    rw [mem_oddIdx_iff]
    exact ⟨hlo, (abs_le.mp hl).1, (abs_le.mp hl).2⟩
  have hfac : ∀ k ∈ oddIdx X, R * bpU η l k / bpD R η l k ≤ ‖bfac R k z‖ := by
    intro k hk
    have hko : Odd k := (mem_oddIdx.mp hk).1
    exact bpOdd_bfac_lower (le_of_lt hη) hR hz (le_trans (le_of_lt hη) (le_max_left _ _))
      (bpU_le_norm hη' hko hlo hz) (bpDen_lt hη hX hXR hl hk)
  have hfac0 : ∀ k ∈ oddIdx X, 0 ≤ R * bpU η l k / bpD R η l k := by
    intro k hk
    exact div_nonneg (mul_nonneg (le_of_lt hR) (le_trans (le_of_lt hη) (le_max_left _ _)))
      (le_of_lt (bpD_pos (le_of_lt hη) (bpDen_lt hη hX hXR hl hk)))
  have hstep : ∏ k ∈ oddIdx X, (R * bpU η l k / bpD R η l k) ≤ ∏ k ∈ oddIdx X, ‖bfac R k z‖ :=
    Finset.prod_le_prod hfac0 hfac
  have hstep' : R^X * (∏ k ∈ oddIdx X, bpU η l k) / (∏ k ∈ oddIdx X, bpD R η l k)
      ≤ ∏ k ∈ oddIdx X, ‖bfac R k z‖ := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      bpOdd_card hXe] at hstep
    exact hstep
  have hU : ∏ k ∈ oddIdx X, bpU η l k = η * ∏ k ∈ (oddIdx X).erase l, (|(k:ℝ) - (l:ℝ)| - η) :=
    prod_bpU hη hη' hlo hlmem
  calc R^X * η * (∏ k ∈ (oddIdx X).erase l, (|(k:ℝ) - (l:ℝ)| - η)) / (∏ k ∈ oddIdx X, bpD R η l k)
      = R^X * (∏ k ∈ oddIdx X, bpU η l k) / (∏ k ∈ oddIdx X, bpD R η l k) := by rw [hU]; ring
    _ ≤ ∏ k ∈ oddIdx X, ‖bfac R k z‖ := hstep'
    _ = ‖bprodOdd R X z‖ := by rw [bprodOdd_eq_prod, norm_prod]

/-- BW (25) lower half. Route (verified numerically, worst margin `e²/(2π) ≈ 1.176` at `X=2`, `R→∞`):
write `X = 2m` (`m ≥ 1`), `ω := {k odd : |k| ≤ X}`. Each factor satisfies
`‖bfac R k z‖ = R‖z−k‖/‖R²−kz‖ ≥ R(|k−l|−η)/(|R²−kl|+|k|η)` (for `k ≠ l`; for `k = l` the numerator is
`Rη`), so `‖bprodOdd R X z‖ ≥ R^X η ∏_{k∈ω,k≠l}(|k−l|−η) / ∏_{k∈ω}(|R²−kl|+|k|η)`.
Now (i) `∏_{k∈ω}(|R²−kl|+|k|η) ≤ R^{2X}/(1−η/2)`: pair `k,−k`, the pair product equals
`R⁴(1+2|k|η/R² + |k|²(η²−l²)/R⁴) ≤ R⁴(1+2|k|η/R²)`, and `∏(1+a_j) ≤ 1/(1−Σa_j)` with `Σ a_j = ηX²/(2R²) ≤ η/2`.
(ii) `∏_{k∈ω,k≠l}(|k−l|−η) ≥ 2(1−η/2)(2m−1)!!(2m−3)!!`: writing `k = 2j+1` for `j ∈ [−m, m−1]` and
`l = 2i₀+1`, the distances `|k−l| = 2|j−i₀|` form the multiset `{2t : 1≤t≤A} ∪ {2t : 1≤t≤B}` with
`A+B = 2m−1`. Since `Ψ(η) := ∏(d−η)/(1−η/2)` is decreasing in `η` (log-derivative
`1/(2−η) − Σ 1/(d−η) ≤ 0`), it suffices to check `η = 1/2`; there the value is
`∏_{t≤A}(2t−1/2)∏_{t≤B}(2t−1/2)`, minimised at the balanced split `A=m, B=m−1` (the ratio of
consecutive values is `(2A+3/2)/(2(2m−1−A)−1/2) ≥ 1` for `A ≥ m−1`), giving `(2m−1)!!(2m−3)!!`
because `2t−1/2 ≥ 2t−1`.
(iii) `2(2m−3)!!(2m−1)!! ≥ 4πX^{X−2}/e^X`: the sibling node `num25_even` states exactly this; a
self-contained route is `(2m−3)!!(2m−1)!! = ∏_{t=1}^{m−1}(4t²−1) ≥ 2^{2m−3}((m−1)!)²·(1/2)`, from
`∏(1−1/(4t²)) ≥ 1 − (1/4)Σ_t 1/t² ≥ 1/2` and `(m−1)! ≥ (e²/2)m^{m−1}e^{−m}` (induction, base
`m = 2`; `m = 1` is immediate), plus `e⁴ ≥ 16π`.
Assembly: `η(1−η/2)^X·2(2m−1)!!(2m−3)!!/R^X ≥ 4πη(1−η/2)²X^{X−2}/(e^X R^X)`.

Key facts: `0 < η`, `η < 1/2`, `X` even `≥ 2`, `(X:ℝ) + η ≤ R`, `l` odd with `|l| ≤ X`, `‖z − l‖ = η`;
`|z| ≤ |l| + η ≤ X + η ≤ R`, so no denominator `R²−kz` vanishes and `bprodOdd R X z ≠ 0`. A useful
reindexing identity: `bprodOdd R X z = ∏_{i ∈ range m} (bfac R (2i+1) z * bfac R (-(2i+1)) z)`. -/
theorem bprodOdd_norm_ge {R η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) {X : ℕ} (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X : ℝ) + η ≤ R) {l : ℤ} (hlo : Odd l) (hl : |l| ≤ (X : ℤ))
    {z : ℂ} (hz : ‖z - (l : ℂ)‖ = η) :
    4 * Real.pi * η * (1 - η / 2) ^ 2 * (X : ℝ) ^ (X - 2) / (Real.exp (X : ℝ) * R ^ X)
      ≤ ‖bprodOdd R X z‖ := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hXe
  have hm : 1 ≤ m := by omega
  have hR : 0 < R := by
    have h1 : (2:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast hX
    linarith
  have hloc : Odd l := hlo
  obtain ⟨i₀, hi₀⟩ := hloc
  have hlZ : |(2*i₀ + 1 : ℤ)| ≤ 2*(m:ℤ) := by rw [← hi₀]; simpa using hl
  have hA := (abs_le.mp hlZ).1
  have hB := (abs_le.mp hlZ).2
  have hpi₁ : -(m:ℤ) ≤ i₀ := by omega
  have hpi₂ : i₀ ≤ (m:ℤ) - 1 := by omega
  have hA0 : 0 ≤ (m:ℤ) - 1 - i₀ := by omega
  have hB0 : 0 ≤ (m:ℤ) + i₀ := by omega
  have hre := bpOdd_dist_reindex (η := η) hm hpi₁ hpi₂
  rw [← hi₀] at hre
  have hAB := toNat_add_toNat m i₀ hA0 hB0 hm
  have harith := bpOdd_dist_arith hη hη' hm hAB
  have hPge : 2*(1-η/2)*bpNum m ≤ ∏ k ∈ (oddIdx (2*m)).erase l, (|(k:ℝ)-(l:ℝ)|-η) := by
    rw [← hre]
    exact harith
  have hLP := bprodOdd_lower hη hη' hX hXe hXR hlo hl hz
  have hDle := bpOdd_den_prod_le hη hη' hX hXe hXR hlo hl
  have hNum := bpOdd_num25 m hm
  set P : ℝ := ∏ k ∈ (oddIdx (2*m)).erase l, (|(k:ℝ) - (l:ℝ)| - η) with hPdef
  set D : ℝ := ∏ k ∈ oddIdx (2*m), bpD R η l k with hDdef
  set K₀ : ℝ := 4 * Real.pi * (((2*m : ℕ)) : ℝ) ^ (2*m - 2) / Real.exp ((((2*m : ℕ)) : ℝ))
    with hKdef
  have hLP' : R^(2*m) * η * P / D ≤ ‖bprodOdd R (2*m) z‖ := by
    rw [hPdef, hDdef]
    exact hLP
  have hDle' : D ≤ R^(2*(2*m)) / (1-η/2) := by rw [hDdef]; exact hDle
  have hPge' : 2*(1-η/2)*bpNum m ≤ P := by rw [hPdef]; exact hPge
  have hNum' : K₀ ≤ 2*bpNum m := by rw [hKdef]; exact hNum
  have hDpos : 0 < D := by
    rw [hDdef]
    exact Finset.prod_pos (fun k hk => bpD_pos (le_of_lt hη) (bpDen_lt hη hX hXR hl hk))
  have hRpow : 0 < R^(2*m) := pow_pos hR _
  have hpow : R^(2*(2*m)) = R^(2*m) * R^(2*m) := by
    rw [show 2*(2*m) = 2*m + 2*m by omega, pow_add]
  have hN : 4 * Real.pi * η * (1-η/2)^2 * (((2*m:ℕ)):ℝ)^(2*m-2) / Real.exp ((((2*m:ℕ)):ℝ))
      = η * (1-η/2)^2 * K₀ := by
    rw [hKdef]; ring
  have hgoal : 4 * Real.pi * η * (1-η/2)^2 * (((2*m:ℕ)):ℝ)^(2*m-2)
        /(Real.exp ((((2*m:ℕ)):ℝ)) * R^(2*m))
      = (η * (1-η/2)^2 * K₀)/R^(2*m) := by
    rw [← div_div, hN]
  have key : (η * (1-η/2)^2 * K₀)/R^(2*m) ≤ R^(2*m)*η*P/D := by
    rw [le_div_iff₀ hDpos, div_mul_eq_mul_div, div_le_iff₀ hRpow]
    have hDle'' : D ≤ R^(2*m)*R^(2*m)/(1-η/2) := by rw [← hpow]; exact hDle'
    have h1 : η*(1-η/2)^2*K₀ * D ≤ η*(1-η/2)^2*K₀ * (R^(2*m)*R^(2*m)/(1-η/2)) :=
      mul_le_mul_of_nonneg_left hDle'' (by positivity)
    have hne : (1 - η/2) ≠ 0 := by linarith
    have h2 : η*(1-η/2)^2*K₀ * (R^(2*m)*R^(2*m)/(1-η/2))
        = η*(1-η/2)*K₀*(R^(2*m)*R^(2*m)) := by
      field_simp
    have hle : (1-η/2)*K₀ ≤ P := by
      have ha : (1-η/2)*K₀ ≤ (1-η/2)*(2*bpNum m) :=
        mul_le_mul_of_nonneg_left hNum' (by linarith)
      have hb : (1-η/2)*(2*bpNum m) = 2*(1-η/2)*bpNum m := by ring
      linarith [hPge']
    have h3 : η*(1-η/2)*K₀*(R^(2*m)*R^(2*m)) ≤ R^(2*m)*η*P*R^(2*m) := by
      have hB' : η*((1-η/2)*K₀)*(R^(2*m)*R^(2*m)) ≤ η*P*(R^(2*m)*R^(2*m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt hη)) (by positivity)
      nlinarith [hB']
    linarith
  rw [hgoal]
  exact le_trans key hLP'


end Work.BW

end

/- SOURCE: Submission.Work.BW.bpOdd_den_prod_le_fix -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The odd integers in `[-(2m), 2m]` split into the positive odds `2i+1` and their negatives,
for `i < m`. -/
private lemma bwLocal524_oddIdx_two_mul (m : ℕ) :
    oddIdx (2*m) = ((Finset.range m).image (fun i : ℕ => (2*(i:ℤ)+1)))
      ∪ ((Finset.range m).image (fun i : ℕ => -(2*(i:ℤ)+1))) := by
  ext k
  rw [mem_oddIdx_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_range]
  push_cast
  constructor
  · rintro ⟨⟨j, rfl⟩, h1, h2⟩
    rcases le_or_gt 0 j with hj | hj
    · left
      refine ⟨j.toNat, ?_, ?_⟩
      · have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
        omega
      · have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
        omega
    · right
      refine ⟨(-j-1).toNat, ?_, ?_⟩
      · have : ((-j-1).toNat : ℤ) = -j-1 := Int.toNat_of_nonneg (by omega)
        omega
      · have : ((-j-1).toNat : ℤ) = -j-1 := Int.toNat_of_nonneg (by omega)
        omega
  · rintro (⟨x, hx, hk⟩ | ⟨x, hx, hk⟩)
    · refine ⟨⟨(x:ℤ), by omega⟩, ?_, ?_⟩ <;> omega
    · refine ⟨⟨-(x:ℤ)-1, by omega⟩, ?_, ?_⟩ <;> omega

/-- Reindexing the product over `oddIdx (2m)` into pair products over `k = ±(2i+1)`, `i < m`. -/
private lemma bwLocal524_oddIdx_prod_two_mul (m : ℕ) (g : ℤ → ℝ) :
    ∏ k ∈ oddIdx (2*m), g k
      = ∏ i ∈ Finset.range m, (g (2*(i:ℤ)+1) * g (-(2*(i:ℤ)+1))) := by
  rw [bwLocal524_oddIdx_two_mul m]
  have hdisj : Disjoint ((Finset.range m).image (fun i : ℕ => (2*(i:ℤ)+1)))
      ((Finset.range m).image (fun i : ℕ => -(2*(i:ℤ)+1))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨x, -, hx⟩ := ha
    obtain ⟨y, -, hy⟩ := hb
    omega
  rw [Finset.prod_union hdisj]
  have hinj1 : Set.InjOn (fun i : ℕ => (2*(i:ℤ)+1)) ↑(Finset.range m) := by
    intro a _ b _ hab
    simp only at hab
    omega
  have hinj2 : Set.InjOn (fun i : ℕ => -(2*(i:ℤ)+1)) ↑(Finset.range m) := by
    intro a _ b _ hab
    simp only at hab
    omega
  rw [Finset.prod_image hinj1, Finset.prod_image hinj2]
  rw [Finset.prod_mul_distrib]


/-- Sum of the first `m` odd numbers: `∑_{i<m}(2i+1) = m²`. -/
private lemma bwLocal524_sum_range_two_mul_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, (2*(i:ℝ)+1) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Denominator product bound, BW (25) step (i): for `0 < η < 1/2`, `X ≥ 2` even, `X + η ≤ R` and odd
`l` with `|l| ≤ X`: `∏_{k ∈ oddIdx X} (|R² − k·l| + |k|·η) ≤ R^{2X}/(1 − η/2)`.
Route: pair `k` with `−k` (using `R² ≥ X² ≥ |k·l|`, so `|R² − k·l| = R² − k·l`), the pair product
equals `(R²+kη)² − (kl)² ≤ R⁴(1 + 2kη/R²)` (as `η < |l|`), there are `X/2 = m` pairs, and
`∏(1+a_j) ≤ 1/(1−Σa_j)` with `Σa_j = 2η·Σ_{i<m}(2i+1)/R² = ηX²/(2R²) ≤ η/2` since `X ≤ R`. -/
theorem bpOdd_den_prod_le_fix {R η : ℝ} (hη : 0 < η) (hη' : η < 1/2) {X : ℕ} (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X:ℝ) + η ≤ R) {l : ℤ} (hlo : Odd l) (hl : |l| ≤ (X:ℤ)) :
    ∏ k ∈ oddIdx X, bpD R η l k ≤ R^(2*X) / (1 - η/2) := by
  obtain ⟨m, hm⟩ := hXe
  subst hm
  rw [show m + m = 2*m from by omega, show 2*(2*m) = 4*m from by omega]
  have hcastZ : ((m+m : ℕ) : ℤ) = 2*(m:ℤ) := by push_cast; ring
  have hl2 : |l| ≤ 2*(m:ℤ) := by rw [hcastZ] at hl; exact hl
  have hcastR : ((m+m : ℕ) : ℝ) = 2*(m:ℝ) := by push_cast; ring
  have hXR2 : 2*(m:ℝ) + η ≤ R := by rw [hcastR] at hXR; exact hXR
  have hlR : |(l:ℝ)| ≤ 2*(m:ℝ) := by rw [← Int.cast_abs]; exact_mod_cast hl2
  have hR : 0 < R := by
    have : (0:ℝ) ≤ 2*(m:ℝ) := by positivity
    linarith
  have h2mR : 2*(m:ℝ) ≤ R := by linarith
  have hXsq : (2*(m:ℝ))^2 ≤ R^2 := pow_le_pow_left₀ (by positivity) h2mR 2
  have h4m2 : 4*(m:ℝ)^2 ≤ R^2 := by nlinarith [hXsq]
  have hsum1 : ∑ i ∈ Finset.range m, (2*(i:ℝ)+1) = (m:ℝ)^2 := bwLocal524_sum_range_two_mul_add_one m
  have hsum2 : ∑ i ∈ Finset.range m, 2*(2*(i:ℝ)+1)*η/R^2 = 2*η*(m:ℝ)^2/R^2 := by
    rw [show ∑ i ∈ Finset.range m, 2*(2*(i:ℝ)+1)*η/R^2
        = ∑ i ∈ Finset.range m, (2*η/R^2)*(2*(i:ℝ)+1) from by
          apply Finset.sum_congr rfl; intro i _; ring]
    rw [← Finset.mul_sum, hsum1]
    ring
  have hsum_le : ∑ i ∈ Finset.range m, 2*(2*(i:ℝ)+1)*η/R^2 ≤ η/2 := by
    rw [hsum2, div_le_iff₀ (by positivity : (0:ℝ) < R^2)]
    nlinarith [h4m2, hη]
  have hpair : ∀ i ∈ Finset.range m,
      bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1))
        ≤ R^4 * (1 + 2*(2*(i:ℝ)+1)*η/R^2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hki : |(((2*(i:ℤ)+1 : ℤ)) : ℝ)| = 2*(i:ℝ)+1 := by
      have hcast : (((2*(i:ℤ)+1 : ℤ)) : ℝ) = 2*(i:ℝ)+1 := by push_cast; ring
      rw [hcast, abs_of_nonneg (by positivity)]
    have hkl : |(((2*(i:ℤ)+1 : ℤ)) : ℝ)| * |(l:ℝ)| ≤ R^2 := by
      rw [hki]
      have h2 : 2*(i:ℝ)+1 ≤ 2*(m:ℝ) := by
        have hlt : (i:ℝ) + 1 ≤ (m:ℝ) := by
          have h := Nat.succ_le_of_lt hi
          have hc : ((i+1 : ℕ) : ℝ) ≤ ((m:ℕ):ℝ) := by exact_mod_cast h
          simpa using hc
        linarith
      have h3 : (0:ℝ) ≤ |(l:ℝ)| := abs_nonneg _
      calc (2*(i:ℝ)+1) * |(l:ℝ)| ≤ (2*(m:ℝ)) * (2*(m:ℝ)) :=
              mul_le_mul h2 hlR h3 (by positivity)
        _ = (2*(m:ℝ))^2 := by ring
        _ ≤ R^2 := hXsq
    have hlη : η ≤ |(l:ℝ)| := by
      have h1 : (1:ℝ) ≤ |(l:ℝ)| := by
        rw [← Int.cast_abs]
        have : (1:ℤ) ≤ |l| := by
          have h0 : (0:ℤ) < |l| := abs_pos.mpr (by rintro rfl; simp at hlo)
          omega
        exact_mod_cast this
      linarith
    have h := bpD_pair_mul_le (R:=R) (η:=η) (l:=l) (k:=2*(i:ℤ)+1) (le_of_lt hη) hR hkl hlη
    rw [hki] at h
    have heq : R^4 + 2 * R^2 * (2*(i:ℝ)+1) * η = R^4 * (1 + 2*(2*(i:ℝ)+1)*η/R^2) := by
      field_simp
    exact le_trans h (le_of_eq heq)
  have ha_nonneg : ∀ i ∈ Finset.range m, 0 ≤ 2*(2*(i:ℝ)+1)*η/R^2 := by
    intro i _
    have : (0:ℝ) < 2*(i:ℝ)+1 := by positivity
    positivity
  have hprod1 : ∏ i ∈ Finset.range m, (1 + 2*(2*(i:ℝ)+1)*η/R^2)
      ≤ 1/(1 - ∑ i ∈ Finset.range m, 2*(2*(i:ℝ)+1)*η/R^2) :=
    prod_one_add_le_inv_one_sub_sum _ _ ha_nonneg (by linarith [hsum_le, hη'])
  have hbpd_nn : ∀ k : ℤ, 0 ≤ bpD R η l k := by
    intro k
    have h1 : (0:ℝ) ≤ |R^2 - (k:ℝ)*(l:ℝ)| := abs_nonneg _
    have h2 : (0:ℝ) ≤ |(k:ℝ)| * η := mul_nonneg (abs_nonneg _) (le_of_lt hη)
    unfold bpD
    linarith
  have hpair_nn : ∀ i ∈ Finset.range m,
      0 ≤ bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1)) :=
    fun i _ => mul_nonneg (hbpd_nn _) (hbpd_nn _)
  calc ∏ k ∈ oddIdx (2*m), bpD R η l k
      = ∏ i ∈ Finset.range m, (bpD R η l (2*(i:ℤ)+1) * bpD R η l (-(2*(i:ℤ)+1))) :=
        bwLocal524_oddIdx_prod_two_mul m (fun k => bpD R η l k)
    _ ≤ ∏ i ∈ Finset.range m, (R^4 * (1 + 2*(2*(i:ℝ)+1)*η/R^2)) :=
          Finset.prod_le_prod hpair_nn hpair
    _ = (R^4)^m * ∏ i ∈ Finset.range m, (1 + 2*(2*(i:ℝ)+1)*η/R^2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ (R^4)^m * (1/(1 - ∑ i ∈ Finset.range m, 2*(2*(i:ℝ)+1)*η/R^2)) :=
          mul_le_mul_of_nonneg_left hprod1 (pow_nonneg (pow_nonneg (le_of_lt hR) 4) m)
    _ ≤ (R^4)^m * (1/(1 - η/2)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pow_nonneg (le_of_lt hR) 4) m)
          exact one_div_le_one_div_of_le (by linarith [hη']) (by linarith [hsum_le])
    _ = R^(4*m)/(1-η/2) := by rw [← pow_mul, mul_one_div]

end Work.BW

end

/- SOURCE: Submission.Work.BW.even_step_Y -/
section

-- Sorry-free helpers from the existing (25) development; the only `sorry` in that chain is
-- `Work.BW.bpOdd_den_prod_le`, whose *statement* is re-proved below (imported as
-- `Work.BW.bpOdd_den_prod_le_fix`) so that this file's theorem uses no `sorryAx`.

namespace Work.BW

/-- `1 ≤ pS r d h` for `r ≥ 1`, `d ≥ 1`, `h ≥ 1`. -/
private lemma bwLocal525_even_step_Y_one_le_pS {r d h : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    1 ≤ pS r d h := by
  rw [pS]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show (1 : ℕ) ≤ 16 by norm_num) hr) hd) hh
  simpa using h

/-- `4S^{(J)} ≤ X + 2` with `X = evX r J S = 2⌊2ξ^{-rJ}S⌋`: the floor loses at most `1`. This is the
`X + 2` in the `X`-hypothesis of `(25)`. -/
private lemma bwLocal525_even_step_Y_four_SJ_le_X_add_two {r J : ℕ} {S : ℝ} :
    4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) ≤ (evX r J S : ℝ) + 2 := by
  have h := Nat.lt_floor_add_one (2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S))
  have hX : (evX r J S : ℝ)
      = 2 * ((⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℕ) : ℝ) := by
    rw [evX, evSP]; push_cast; ring
  rw [hX]
  have h' : 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)
      < ((⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℕ) : ℝ) + 1 := h
  linarith

/-! ### Sorry-free re-proof of the `(25)` chain used by the `Y`-estimate

`Work.BW.bprodOdd_ratio_le_exp_evY` gives exactly what we need, but it descends from
`Work.BW.bpOdd_den_prod_le`, which is still `sorry`. The chain
`bprodOdd_norm_ge` → `bprod_ratio25` → `bprodOdd_ratio_le_exp_evY` is re-proved here with only that
one missing lemma replaced by its sorry-free copy `bpOdd_den_prod_le_fix`; every other ingredient is
reused verbatim from the (sorry-free) modules above. -/

theorem even_step_Y_bprodOdd_norm_ge {R η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) {X : ℕ} (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X : ℝ) + η ≤ R) {l : ℤ} (hlo : Odd l) (hl : |l| ≤ (X : ℤ))
    {z : ℂ} (hz : ‖z - (l : ℂ)‖ = η) :
    4 * Real.pi * η * (1 - η / 2) ^ 2 * (X : ℝ) ^ (X - 2) / (Real.exp (X : ℝ) * R ^ X)
      ≤ ‖bprodOdd R X z‖ := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hXe
  have hm : 1 ≤ m := by omega
  have hR : 0 < R := by
    have h1 : (2:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast hX
    linarith
  have hloc : Odd l := hlo
  obtain ⟨i₀, hi₀⟩ := hloc
  have hlZ : |(2*i₀ + 1 : ℤ)| ≤ 2*(m:ℤ) := by rw [← hi₀]; simpa using hl
  have hA := (abs_le.mp hlZ).1
  have hB := (abs_le.mp hlZ).2
  have hpi₁ : -(m:ℤ) ≤ i₀ := by omega
  have hpi₂ : i₀ ≤ (m:ℤ) - 1 := by omega
  have hA0 : 0 ≤ (m:ℤ) - 1 - i₀ := by omega
  have hB0 : 0 ≤ (m:ℤ) + i₀ := by omega
  have hre := bpOdd_dist_reindex (η := η) hm hpi₁ hpi₂
  rw [← hi₀] at hre
  have hAB := toNat_add_toNat m i₀ hA0 hB0 hm
  have harith := bpOdd_dist_arith hη hη' hm hAB
  have hPge : 2*(1-η/2)*bpNum m ≤ ∏ k ∈ (oddIdx (2*m)).erase l, (|(k:ℝ)-(l:ℝ)|-η) := by
    rw [← hre]
    exact harith
  have hLP := bprodOdd_lower hη hη' hX hXe hXR hlo hl hz
  have hDle := bpOdd_den_prod_le_fix hη hη' hX hXe hXR hlo hl
  have hNum := bpOdd_num25 m hm
  set P : ℝ := ∏ k ∈ (oddIdx (2*m)).erase l, (|(k:ℝ) - (l:ℝ)| - η) with hPdef
  set D : ℝ := ∏ k ∈ oddIdx (2*m), bpD R η l k with hDdef
  set K₀ : ℝ := 4 * Real.pi * (((2*m : ℕ)) : ℝ) ^ (2*m - 2) / Real.exp ((((2*m : ℕ)) : ℝ))
    with hKdef
  have hLP' : R^(2*m) * η * P / D ≤ ‖bprodOdd R (2*m) z‖ := by
    rw [hPdef, hDdef]
    exact hLP
  have hDle' : D ≤ R^(2*(2*m)) / (1-η/2) := by rw [hDdef]; exact hDle
  have hPge' : 2*(1-η/2)*bpNum m ≤ P := by rw [hPdef]; exact hPge
  have hNum' : K₀ ≤ 2*bpNum m := by rw [hKdef]; exact hNum
  have hDpos : 0 < D := by
    rw [hDdef]
    exact Finset.prod_pos (fun k hk => bpD_pos (le_of_lt hη) (bpDen_lt hη hX hXR hl hk))
  have hRpow : 0 < R^(2*m) := pow_pos hR _
  have hpow : R^(2*(2*m)) = R^(2*m) * R^(2*m) := by
    rw [show 2*(2*m) = 2*m + 2*m by omega, pow_add]
  have hN : 4 * Real.pi * η * (1-η/2)^2 * (((2*m:ℕ)):ℝ)^(2*m-2) / Real.exp ((((2*m:ℕ)):ℝ))
      = η * (1-η/2)^2 * K₀ := by
    rw [hKdef]; ring
  have hgoal : 4 * Real.pi * η * (1-η/2)^2 * (((2*m:ℕ)):ℝ)^(2*m-2)
        /(Real.exp ((((2*m:ℕ)):ℝ)) * R^(2*m))
      = (η * (1-η/2)^2 * K₀)/R^(2*m) := by
    rw [← div_div, hN]
  have key : (η * (1-η/2)^2 * K₀)/R^(2*m) ≤ R^(2*m)*η*P/D := by
    rw [le_div_iff₀ hDpos, div_mul_eq_mul_div, div_le_iff₀ hRpow]
    have hDle'' : D ≤ R^(2*m)*R^(2*m)/(1-η/2) := by rw [← hpow]; exact hDle'
    have h1 : η*(1-η/2)^2*K₀ * D ≤ η*(1-η/2)^2*K₀ * (R^(2*m)*R^(2*m)/(1-η/2)) :=
      mul_le_mul_of_nonneg_left hDle'' (by positivity)
    have hne : (1 - η/2) ≠ 0 := by linarith
    have h2 : η*(1-η/2)^2*K₀ * (R^(2*m)*R^(2*m)/(1-η/2))
        = η*(1-η/2)*K₀*(R^(2*m)*R^(2*m)) := by
      field_simp
    have hle : (1-η/2)*K₀ ≤ P := by
      have ha : (1-η/2)*K₀ ≤ (1-η/2)*(2*bpNum m) :=
        mul_le_mul_of_nonneg_left hNum' (by linarith)
      have hb : (1-η/2)*(2*bpNum m) = 2*(1-η/2)*bpNum m := by ring
      linarith [hPge']
    have h3 : η*(1-η/2)*K₀*(R^(2*m)*R^(2*m)) ≤ R^(2*m)*η*P*R^(2*m) := by
      have hB' : η*((1-η/2)*K₀)*(R^(2*m)*R^(2*m)) ≤ η*P*(R^(2*m)*R^(2*m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt hη)) (by positivity)
      nlinarith [hB']
    linarith
  rw [hgoal]
  exact le_trans key hLP'



private lemma bwLocal525_key_arith (A B E R t : ℝ) (X : ℕ) (hX : 2 ≤ X) (hA : A ≠ 0) (hB : B ≠ 0)
    (hE : E ≠ 0) (hR : R ≠ 0) (hX0 : (X : ℝ) ≠ 0) :
    (A * B ^ 2 * (X : ℝ) ^ (X - 2) / (E * R ^ X)) *
        (A⁻¹ * B⁻¹ ^ 2 * (X : ℝ) ^ 2 * E * t ^ X)
      = t ^ X * ((X : ℝ) / R) ^ X := by
  have hsub : X - 2 + 2 = X := Nat.sub_add_cancel hX
  have hpow : (X : ℝ) ^ (X - 2) * (X : ℝ) ^ 2 = (X : ℝ) ^ X := by rw [← pow_add, hsub]
  rw [div_eq_mul_inv, mul_inv, inv_pow, div_pow, ← hpow]
  field_simp

/-- BW (25) (p. 52): lacunary analogue of (24): `X ≥ 2` even, `l` odd, `|l| ≤ X`: `|B'(x;X)/B'(z;X)| ≤ (4πη)^{-1}(1−η/2)^{-2}X²e^X(max(1,|x|/X))^X`. (Checked numerically.) -/
theorem even_step_Y_bprod_ratio25 (R η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (X : ℕ) (hX : 2 ≤ X)
    (hXe : Even X) (hXR : (X : ℝ) + η ≤ R) (l : ℤ) (hlo : Odd l) (hl : |l| ≤ X) (z : ℂ)
    (hz : ‖z - l‖ = η) (x : ℝ) (hx : |x| ≤ R) :
    ‖bprodOdd R X x‖ ≤ ‖bprodOdd R X z‖ * ((4 * Real.pi * η)⁻¹ * (1 - η / 2)⁻¹ ^ 2 *
      (X : ℝ) ^ 2 * Real.exp X * (max 1 (|x| / X)) ^ X) := by
  -- Upper bound for `‖B' x‖` (BW (23')), from the sibling node `bprod_real_le`.
  have hXR' : (X : ℝ) < R := by linarith
  have hA : ‖bprodOdd R X (x : ℂ)‖ ≤ (max (X : ℝ) |x| / R) ^ X := by
    have h := (bprod_real_le R X hXR' x hx).2 hXe
    rwa [max_comm] at h
  -- Lower bound for `‖B' z‖` (BW (25), lower half).
  have hB : 4 * Real.pi * η * (1 - η / 2) ^ 2 * (X : ℝ) ^ (X - 2) / (Real.exp (X : ℝ) * R ^ X)
      ≤ ‖bprodOdd R X z‖ := even_step_Y_bprodOdd_norm_ge hη hη' hX hXe hXR hlo hl hz
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXne : (X : ℝ) ≠ 0 := ne_of_gt hXpos
  have hRpos : (0 : ℝ) < R := by linarith [hXR]
  have hRne : R ≠ 0 := ne_of_gt hRpos
  -- `max(X,|x|)/R = max(1,|x|/X) * (X/R)`.
  have hmaxeq : max (X : ℝ) |x| / R = (max 1 (|x| / X)) * ((X : ℝ) / R) := by
    rw [div_eq_mul_inv]
    rw [max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ R⁻¹)]
    rw [max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (X : ℝ) / R)]
    congr 1
    · rw [div_eq_mul_inv, one_mul]
    · field_simp
  -- The two product identities together give the theorem.
  have hkey := bwLocal525_key_arith (4 * Real.pi * η) (1 - η / 2) (Real.exp (X : ℝ)) R
    (max 1 (|x| / X)) X hX (by positivity) (by linarith) (Real.exp_ne_zero _) hRne hXne
  have hC0 : 0 ≤ (4 * Real.pi * η)⁻¹ * (1 - η / 2)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp X
      * (max 1 (|x| / X)) ^ X := by
    have h1 : (0 : ℝ) < 4 * Real.pi * η := by positivity
    have h2 : (0 : ℝ) < 1 - η / 2 := by linarith
    positivity
  calc ‖bprodOdd R X x‖
      ≤ (max (X : ℝ) |x| / R) ^ X := hA
    _ = (max 1 (|x| / X)) ^ X * ((X : ℝ) / R) ^ X := by rw [hmaxeq, mul_pow]
    _ = (4 * Real.pi * η * (1 - η / 2) ^ 2 * (X : ℝ) ^ (X - 2) / (Real.exp (X : ℝ) * R ^ X))
          * ((4 * Real.pi * η)⁻¹ * (1 - η / 2)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp X
              * (max 1 (|x| / X)) ^ X) := hkey.symm
    _ ≤ ‖bprodOdd R X z‖ * ((4 * Real.pi * η)⁻¹ * (1 - η / 2)⁻¹ ^ 2 * (X : ℝ) ^ 2
          * Real.exp X * (max 1 (|x| / X)) ^ X) := mul_le_mul_of_nonneg_right hB hC0


private lemma bwLocal525_pxi_pos_local {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  rw [pxi]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hle : (0.536 : ℝ) / r ≤ 0.536 / 2 := by
    rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

/-- `ξ = pxi r ≤ 1`. -/
private lemma bwLocal525_pxi_le_one_local (r : ℕ) : pxi r ≤ 1 := by
  rw [pxi]
  have h : (0 : ℝ) ≤ 0.536 / r := div_nonneg (by norm_num) (Nat.cast_nonneg r)
  linarith

/-- The logarithm of the `(25)`-constant
`(4π/3)⁻¹(5/6)⁻²X²e^X(max 1 (|x|/X))^X` is at most `X + 2 log X + 3`, for `X ≥ 2` and
`|x| ≤ X + 2`. -/
private lemma bwLocal525_evY_arith {X : ℕ} {x : ℝ} (hX : 2 ≤ X) (hx : |x| ≤ (X : ℝ) + 2) :
    Real.log ((4 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3) / 2)⁻¹ ^ 2 * (X : ℝ) ^ 2 *
        Real.exp (X : ℝ) * (max 1 (|x| / (X : ℝ))) ^ X)
      ≤ (X : ℝ) + 2 * Real.log (X : ℝ) + 3 := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXne : (X : ℝ) ≠ 0 := ne_of_gt hX0
  set A : ℝ := (4 * Real.pi * (1 / 3))⁻¹ with hA
  set B : ℝ := (1 - (1 / 3) / 2)⁻¹ ^ 2 with hB
  set D : ℝ := max 1 (|x| / (X : ℝ)) with hD
  have hAp : 0 < A := by rw [hA]; positivity
  have hBp : 0 < B := by rw [hB]; positivity
  have hDp : 0 < D := by rw [hD]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA1 : A ≤ 1 := by
    rw [hA]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have hB1 : B ≤ Real.exp 1 := by
    rw [hB]
    have h : ((1 : ℝ) - (1 / 3) / 2)⁻¹ ^ 2 = (36 / 25 : ℝ) := by norm_num
    rw [h]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    linarith
  have hD1 : D ≤ 1 + 2 / (X : ℝ) := by
    rw [hD]
    refine max_le ?_ ?_
    · have : (0 : ℝ) ≤ 2 / (X : ℝ) := by positivity
      linarith
    · rw [div_le_iff₀ hX0]
      have he : (1 + 2 / (X : ℝ)) * (X : ℝ) = (X : ℝ) + 2 := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hXne]
      rw [he]
      exact hx
  have hlogA : Real.log A ≤ 0 := Real.log_nonpos (le_of_lt hAp) hA1
  have hlogB : Real.log B ≤ 1 := by
    have h := Real.log_le_log hBp hB1
    rwa [Real.log_exp] at h
  have hlogD : Real.log D ≤ 2 / (X : ℝ) := by
    have h1 : Real.log D ≤ Real.log (1 + 2 / (X : ℝ)) := Real.log_le_log hDp hD1
    have h2 : Real.log (1 + 2 / (X : ℝ)) ≤ 2 / (X : ℝ) := by
      have hpos : (0 : ℝ) < 1 + 2 / (X : ℝ) := by
        have h2p : (0 : ℝ) < 2 / (X : ℝ) := div_pos (by norm_num) hX0
        linarith
      have hh := Real.log_le_sub_one_of_pos hpos
      linarith
    linarith
  have hXD : (X : ℝ) * Real.log D ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hlogD (le_of_lt hX0)
    have he : (X : ℝ) * (2 / (X : ℝ)) = 2 := by
      rw [mul_comm, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hXne]
    rwa [he] at h
  have h1 : Real.log (A * B * (X : ℝ) ^ 2 * Real.exp (X : ℝ) * D ^ X)
      = Real.log (A * B * (X : ℝ) ^ 2 * Real.exp (X : ℝ)) + Real.log (D ^ X) :=
    Real.log_mul (by positivity) (by positivity)
  have h2 : Real.log (A * B * (X : ℝ) ^ 2 * Real.exp (X : ℝ))
      = Real.log (A * B * (X : ℝ) ^ 2) + Real.log (Real.exp (X : ℝ)) :=
    Real.log_mul (by positivity) (by positivity)
  have h3 : Real.log (A * B * (X : ℝ) ^ 2) = Real.log (A * B) + Real.log ((X : ℝ) ^ 2) :=
    Real.log_mul (by positivity) (by positivity)
  have h4 : Real.log (A * B) = Real.log A + Real.log B :=
    Real.log_mul (by positivity) (by positivity)
  have hDx : Real.log (D ^ X) = (X : ℝ) * Real.log D := Real.log_pow D X
  have hX2 : Real.log ((X : ℝ) ^ 2) = 2 * Real.log (X : ℝ) := Real.log_pow (X : ℝ) 2
  have hexpX : Real.log (Real.exp (X : ℝ)) = (X : ℝ) := Real.log_exp (X : ℝ)
  have hK : Real.log (A * B * (X : ℝ) ^ 2 * Real.exp (X : ℝ) * D ^ X)
      = Real.log A + Real.log B + 2 * Real.log (X : ℝ) + (X : ℝ) + (X : ℝ) * Real.log D := by
    rw [h1, h2, h3, h4, hDx, hX2, hexpX]
  rw [hK]
  linarith

/-- BW `(25)` in the power form needed for the even step of the Kummer descent: for `X ≥ 2` even,
`l` odd with `|l| ≤ X`, `‖z − l‖ = 1/3`, `X + 2 ≤ R` and `|x| ≤ X + 2`, the `(Tp+1)`-st power of
`B'(x;X)` is bounded by that of `B'(z;X)` times `exp((Tp+1)(X + 2 log X + 3))`. -/
private lemma bwLocal525_bprodOdd_ratio_pow_le (R : ℝ) (X Tp : ℕ) (l : ℤ) (z : ℂ) (x : ℝ)
    (hX : 2 ≤ X) (hXe : Even X) (hXR2 : (X : ℝ) + 2 ≤ R)
    (hlo : Odd l) (hl : |l| ≤ (X : ℤ)) (hz : ‖z - (l : ℂ)‖ = 1 / 3)
    (hx : |x| ≤ (X : ℝ) + 2) :
    ‖bprodOdd R X (x : ℂ) ^ (Tp + 1)‖ ≤ ‖bprodOdd R X z ^ (Tp + 1)‖ *
      Real.exp (((Tp : ℝ) + 1) * ((X : ℝ) + 2 * Real.log (X : ℝ) + 3)) := by
  have hXR : (X : ℝ) + 1 / 3 ≤ R := by linarith
  have hxR : |x| ≤ R := le_trans hx hXR2
  have h25 := even_step_Y_bprod_ratio25 R (1 / 3) (by norm_num) (by norm_num) X hX hXe hXR l hlo hl z hz x hxR
  set K : ℝ := (4 * Real.pi * (1 / 3))⁻¹ * (1 - (1 / 3) / 2)⁻¹ ^ 2 * (X : ℝ) ^ 2 *
      Real.exp (X : ℝ) * (max 1 (|x| / (X : ℝ))) ^ X with hK
  have hKpos : 0 < K := by
    rw [hK]
    have := Real.pi_pos
    positivity
  have hKpow : K ^ (Tp + 1) = Real.exp (((Tp : ℝ) + 1) * Real.log K) := by
    have h1 : ((Tp + 1 : ℕ) : ℝ) = (Tp : ℝ) + 1 := by push_cast; ring
    conv_lhs => rw [show K = Real.exp (Real.log K) from (Real.exp_log hKpos).symm]
    rw [← Real.exp_nat_mul, h1]
  have hKle : K ^ (Tp + 1) ≤
      Real.exp (((Tp : ℝ) + 1) * ((X : ℝ) + 2 * Real.log (X : ℝ) + 3)) := by
    rw [hKpow, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (bwLocal525_evY_arith hX hx) (by positivity)
  have hpow : ‖bprodOdd R X (x : ℂ) ^ (Tp + 1)‖ ≤ ‖bprodOdd R X z ^ (Tp + 1)‖ * K ^ (Tp + 1) := by
    rw [norm_pow, norm_pow]
    have hp := pow_le_pow_left₀ (norm_nonneg _) h25 (Tp + 1)
    rwa [mul_pow] at hp
  calc ‖bprodOdd R X (x : ℂ) ^ (Tp + 1)‖
      ≤ ‖bprodOdd R X z ^ (Tp + 1)‖ * K ^ (Tp + 1) := hpow
    _ ≤ ‖bprodOdd R X z ^ (Tp + 1)‖ *
          Real.exp (((Tp : ℝ) + 1) * ((X : ℝ) + 2 * Real.log (X : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left hKle (norm_nonneg _)

/-- `(25)` combined with the definition of `evY`: for `l` odd with `|l| ≤ X`, `z` on `C_l`
(`‖z−l‖ = η = 1/3`) and `|s| ≤ X+2`, one has
`‖B'(s;X)‖^{T'+1} ≤ ‖B'(z;X)‖^{T'+1}·exp(evY)`. Indeed `(25)` gives
`‖B'(s;X)‖ ≤ ‖B'(z;X)‖·(4πη)^{-1}(1−η/2)^{-2}X²e^X(max(1,|s|/X))^X`, with
`(max(1,|s|/X))^X ≤ (1+2/X)^X ≤ e^2` (from `1+u ≤ e^u`), and then raising to the power `T'+1` and
using `log((4πη)^{-1}) + 2log(1−η/2)^{-1} + 2 ≤ 1 ≤ 3` gives `exp(evY)` with
`evY = (T'+1)(X + 2log X + 3)`. -/
theorem even_step_Y_ratio_le_exp_evY {r : ℕ} (hr : 2 ≤ r) {d h J : ℕ} {σ : Fin r → ℝ} {sz : ℝ}
    {l : ℤ} {z : ℂ} (hlo : Odd l) (hlX : |l| ≤ (evX r J (pS r d h : ℝ) : ℤ))
    (hz : ‖z - (l : ℂ)‖ = 1 / 3) (hsz : |sz| ≤ (evX r J (pS r d h : ℝ) : ℝ) + 2)
    (hS : 1 ≤ (pS r d h : ℝ)) :
    ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) (sz : ℂ) ^
        (evTp r J (pT r d σ : ℝ) + 1)‖
      ≤ ‖bprodOdd (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ)) z ^
        (evTp r J (pT r d σ : ℝ) + 1)‖ * Real.exp (evY r d h σ J) := by
  have hpx : 0 < pxi r := bwLocal525_pxi_pos_local hr
  have hpxle : pxi r ≤ 1 := bwLocal525_pxi_le_one_local r
  have hxiinv : (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hpx (r * J))).mpr (pow_le_one₀ (le_of_lt hpx) hpxle)
  have hP1 : 1 ≤ evSP r J (pS r d h : ℝ) := by
    rw [evSP]
    apply Nat.le_floor
    have hxiinv0 : (0 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := le_trans (by norm_num) hxiinv
    have hmul : (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) * (pS r d h : ℝ) := by
      have h := mul_le_mul hxiinv hS (by norm_num : (0 : ℝ) ≤ 1) hxiinv0
      simpa using h
    exact le_trans (by norm_num : ((1 : ℕ) : ℝ) ≤ 2)
      (by
        have h := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        simpa using h)
  have hP1r : (1 : ℝ) ≤ (evSP r J (pS r d h : ℝ) : ℝ) := by exact_mod_cast hP1
  have hX2 : 2 ≤ evX r J (pS r d h : ℝ) := by rw [evX]; omega
  have hXe : Even (evX r J (pS r d h : ℝ)) := by rw [evX]; exact even_two_mul _
  have hXR2 : (evX r J (pS r d h : ℝ) : ℝ) + 2 ≤ evR r J (pS r d h : ℝ) := by
    rw [evX, evR]; push_cast; linarith
  have hszR : |sz| ≤ (evX r J (pS r d h : ℝ) : ℝ) + 2 := hsz
  have := bwLocal525_bprodOdd_ratio_pow_le (evR r J (pS r d h : ℝ)) (evX r J (pS r d h : ℝ))
    (evTp r J (pT r d σ : ℝ)) l z sz hX2 hXe hXR2 hlo hlX hz hszR
  simpa only [evY, Nat.cast_add, Nat.cast_one] using this


/-- The `Y`-hypothesis of `extrap_core` in the even step in the `Finset`-product form used by the
assembly: `(25)` for the lacunary Blaschke product `B'(·;X)` at the odd points `|l| ≤ X` and `z` on
`C_l` (`‖z−l‖ = η = 1/3`), with `X = 2S'`, `R = 7.2S'`, `T' = ⌊(1−ξ)ξ^rT^{(J)}⌋`,
`Y = (T'+1)(X + 2logX + 3)`. -/
theorem even_step_Y {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) ≤ 4 * SJ K r b v J) :
    ∀ l ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd,
      ∀ z : ℂ, ‖z - (l : ℂ)‖ = 1 / 3 →
        ‖∏ l' ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd,
            bfac (evR r J (acS K r b v)) l' (s : ℂ) ^ (evTp r J (acT K σ) + 1)‖
          ≤ ‖∏ l' ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd,
            bfac (evR r J (acS K r b v)) l' z ^ (evTp r J (acT K σ) + 1)‖
            * Real.exp (evY r (dK K) (acH K b v) σ J) := by
  classical
  intro l hl z hz
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := Module.finrank_pos
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  -- `S = pS r (dK K) (acH K b v) ≥ 1`.
  have hS1 : (1 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := by
    exact_mod_cast bwLocal525_even_step_Y_one_le_pS (by omega : 1 ≤ r) hd (by omega : 1 ≤ acH K b v)
  -- `Odd l` and `|l| ≤ X` from membership in the filtered `Icc`.
  have hlo : Odd l := (Finset.mem_filter.mp hl).2
  have hmem := (Finset.mem_filter.mp hl).1
  rw [Finset.mem_Icc] at hmem
  have hlX : |l| ≤ (evX r J (pS r (dK K) (acH K b v) : ℝ) : ℤ) := by
    rw [abs_le]
    exact hmem
  -- `|s| ≤ 4S^{(J)} ≤ X + 2`.
  have hsX : |(((s : ℤ) : ℝ))| ≤ (evX r J (pS r (dK K) (acH K b v) : ℝ) : ℝ) + 2 := by
    rw [← Int.cast_abs]
    refine le_trans ?_ (bwLocal525_even_step_Y_four_SJ_le_X_add_two (r := r) (J := J)
      (S := (pS r (dK K) (acH K b v) : ℝ)))
    simpa only [SJ, acS] using hs
  -- Rewrite the two `Finset`-products as powers of the lacunary Blaschke product `B'`.
  have hprodL :
      (∏ l' ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ))
            ((evX r J (acS K r b v)) : ℕ)).filter Odd,
          bfac (evR r J (acS K r b v)) l' (s : ℂ) ^ (evTp r J (acT K σ) + 1))
        = bprodOdd (evR r J (acS K r b v)) (evX r J (acS K r b v)) (s : ℂ)
            ^ (evTp r J (acT K σ) + 1) := by
    rw [Finset.prod_pow]; rfl
  have hprodR :
      (∏ l' ∈ (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ))
            ((evX r J (acS K r b v)) : ℕ)).filter Odd,
          bfac (evR r J (acS K r b v)) l' z ^ (evTp r J (acT K σ) + 1))
        = bprodOdd (evR r J (acS K r b v)) (evX r J (acS K r b v)) z
            ^ (evTp r J (acT K σ) + 1) := by
    rw [Finset.prod_pow]; rfl
  rw [hprodL, hprodR]
  have hchild := even_step_Y_ratio_le_exp_evY (r := r) hr (d := dK K) (h := acH K b v) (J := J)
    (σ := σ) (sz := ((s : ℤ) : ℝ)) hlo hlX hz hsX hS1
  have hcast : ((((s : ℤ) : ℝ)) : ℂ) = (s : ℂ) := by simp
  rw [hcast] at hchild
  exact hchild

end Work.BW

end

/- SOURCE: Submission.Work.BW.extrap_even_step -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The even step of the Kummer descent (BW pp. 57–58)

`extrap_even_step` extends BW's (29) from odd `s` to all `s` in the ball, at descent level `J+1`,
by the §19 Cauchy/Blaschke extrapolation run with the *lacunary* Blaschke product `B'(·;X)` whose
zeros are the known odd integers (`X = 2S'`, `S' = ⌊2S^{(J)}⌋`, `R = 7.2S'`, `η = 1/3`, `κ = 1`,
`δ = 5S'`).  The four estimates `(16)`, `(21)`, `(23')`, `(25)` at level `J+1` are `even_step_U`,
`even_step_V`, `even_step_W`, `even_step_Y`; the two numerical conditions of `extrap_core` are
`even_step_arith`; `est1415_gap` plus `(14)`, `(15)` provide the bridge `g(s) ≠ 0 ⟹ f(s) ≠ 0`. -/

namespace Work.BW

open Complex MvPolynomial

/-- `z ↦ ptC ℓ z n` is entire. -/
lemma hes_differentiable_ptC {r : ℕ} (ℓ : Fin r → ℂ) (n : Fin (r + 1)) :
    Differentiable ℂ (fun z : ℂ => ptC ℓ z n) := by
  induction n using Fin.cases with
  | zero => simpa [ptC] using (differentiable_id : Differentiable ℂ fun z : ℂ => z)
  | succ j =>
      have h : (fun z : ℂ => ptC ℓ z j.succ) = fun z : ℂ => Complex.exp (z * ℓ j) := by
        funext z
        simp only [ptC, Fin.cons_succ]
      rw [h]
      exact (differentiable_id.mul (differentiable_const (ℓ j))).cexp

/-- `z ↦ P(z, e^{zℓ₁}, …)` is entire. -/
lemma hes_differentiable_fAt {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    Differentiable ℂ (fun z : ℂ => fAt ℓ P z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [fAt] using (differentiable_const a)
  | add p q hp hq =>
      have h : (fun z : ℂ => fAt ℓ (p + q) z)
          = (fun z : ℂ => fAt ℓ p z) + fun z : ℂ => fAt ℓ q z := by
        funext z
        simp only [fAt, MvPolynomial.eval_add, Pi.add_apply]
      rw [h]
      exact hp.add hq
  | mul_X p m hp =>
      have h : (fun z : ℂ => fAt ℓ (p * MvPolynomial.X m) z)
          = fun z : ℂ => fAt ℓ p z * ptC ℓ z m := by
        funext z
        simp only [fAt, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [h]
      exact hp.mul (hes_differentiable_ptC ℓ m)

/-- `0 < ξ = 1 − 0.536/r` for `r ≥ 2`. -/
lemma hes_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr' : (0 : ℝ) < (r : ℝ) := by positivity
  have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [pxi, sub_pos, div_lt_one hr']
  linarith

/-- `ξ ≤ 1`. -/
lemma hes_pxi_le_one (r : ℕ) : pxi r ≤ 1 := by
  rw [pxi, sub_le_iff_le_add]
  have : (0 : ℝ) ≤ 0.536 / r := by positivity
  linarith

/-- `ξ^m ≤ 1`. -/
lemma hes_pxi_pow_le_one {r : ℕ} (hr : 2 ≤ r) (m : ℕ) : pxi r ^ m ≤ 1 :=
  pow_le_one₀ (le_of_lt (hes_pxi_pos hr)) (hes_pxi_le_one r)

/-- `ξ^{rJ} ≤ 1`. -/
lemma hes_pxi_rJ_le_one {r : ℕ} (hr : 2 ≤ r) (J : ℕ) : pxi r ^ (r * J) ≤ 1 :=
  hes_pxi_pow_le_one hr (r * J)

/-- `1 ≤ ξ^{-rJ}` (so `S^{(J)} ≥ S`). -/
lemma hes_one_le_xi_zpow {r : ℕ} (hr : 2 ≤ r) (J : ℕ) :
    1 ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
  have h : pxi r ^ (-((r * J : ℕ) : ℤ)) = (pxi r ^ (r * J))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [h]
  exact (one_le_inv₀ (pow_pos (hes_pxi_pos hr) _)).mpr (hes_pxi_rJ_le_one hr J)

/-- `ξ^{-rJ}·2^{-J} = (2ξ^r)^{-J} ≤ 1`. -/
lemma hes_xi_zpow_two_zpow_le_one {r : ℕ} (hr : 2 ≤ r) (J : ℕ) :
    pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ)) ≤ 1 := by
  have h1 : 1 ≤ 2 * pxi r ^ r := le_trans (by norm_num) (num_xi hr).2.2.2.2
  have key : ((2 * pxi r ^ r) ^ J)⁻¹
      = pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, mul_inv_rev]
    rw [← pow_mul]
  rw [← key]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- `a ≤ 4S^{(J)}` implies `a / 2^{J+1} ≤ 2S` (the range hypothesis of `(16)`/`(21)` at level
`J+1`). -/
lemma hes_div_two_pow_le_of_le_four {r : ℕ} (hr : 2 ≤ r) {J : ℕ} {a S : ℝ}
    (ha : a ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)) (hS : 0 ≤ S) :
    a / 2 ^ (J + 1) ≤ 2 * S := by
  have hp : (0 : ℝ) < 2 ^ (J + 1) := by positivity
  refine le_trans (div_le_div_of_nonneg_right ha hp.le) ?_
  have h4 : 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) / 2 ^ (J + 1)
      = 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ))) * S := by
    have h2 : (2 : ℝ) ^ (J + 1) = 2 ^ J * 2 := by ring
    have h3 : (2 : ℝ) ^ (-(J : ℤ)) = ((2 : ℝ) ^ J)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [h2, h3]
    ring_nf
  rw [h4]
  have hdec : pxi r ^ (-((r * J : ℕ) : ℤ)) * (2 : ℝ) ^ (-(J : ℤ)) ≤ 1 :=
    hes_xi_zpow_two_zpow_le_one hr J
  nlinarith [hdec, hS]

/-- `S' = ⌊2S^{(J)}⌋ ≥ 1216` for `S ≥ 608`. -/
lemma hes_evSP_ge {r : ℕ} (hr : 2 ≤ r) (J : ℕ) {S : ℝ} (hS : 608 ≤ S) : 1216 ≤ evSP r J S := by
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hzpow : (0 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_nonneg.mpr (pow_nonneg (hes_pxi_pos hr).le _)
  rw [evSP]
  refine (Nat.le_floor_iff (by positivity)).mpr ?_
  have h1 : (1 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) := hes_one_le_xi_zpow hr J
  have h3 : (608 : ℝ) ≤ pxi r ^ (-((r * J : ℕ) : ℤ)) * S := by
    have := mul_le_mul h1 hS (by norm_num : (0 : ℝ) ≤ 608)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) h1)
    simpa using this
  calc (1216 : ℝ) = 2 * 608 := by norm_num
    _ ≤ 2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) := mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- `4S^{(J)} ≤ X + 2` with `X = 2⌊2S^{(J)}⌋`. -/
lemma hes_four_SJ_le_X_add_two {r J : ℕ} {S : ℝ} :
    4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S) ≤ (evX r J S : ℝ) + 2 := by
  rw [evX, evSP]
  have h := Nat.lt_floor_add_one (2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S))
  have h2 : ((2 * ⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℕ) : ℝ)
      = 2 * (⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℝ) := by push_cast; ring
  rw [h2]
  linarith

end Work.BW

namespace Work.BW

theorem extrap_even_step {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J + 1 ≤ pI r (dK K))
    (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r (dK K) σ j : ℝ))
    (μ' : Fin r → ℕ)
    (hodd : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) μ')
      (oddBallZ (4 * SJ K r b v J)) 1 (pxi r ^ r * TJ K σ J)) :
    VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) μ')
      (ballZ (4 * SJ K r b v J)) 1 (pxi r ^ (r + 1) * TJ K σ J) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hdK : 1 ≤ dK K := Module.finrank_pos
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  have hσge : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hnum := num_T hr hdK h19 σ hσge
  have hS608 : (608 : ℝ) ≤ acS K r b v := by
    change (608 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ)
    exact_mod_cast hnum.2.2.2
  have hSpos : 0 < acS K r b v := by linarith
  have hSnn : 0 ≤ acS K r b v := hSpos.le
  have hDnn : 0 ≤ acD K σ := by
    change 0 ≤ pD r (dK K) σ
    rw [pD]
    have hlog : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      apply Real.log_pos
      have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have h3 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hdK
      nlinarith
    have hprod : 0 < ∏ j, σ j :=
      Finset.prod_pos (fun j _ => lt_of_lt_of_le (div_pos one_pos (by exact_mod_cast hdK)) (hσge j))
    have h1 : 0 ≤ 2 * (r : ℝ) ^ r * (32 * (dK K : ℝ)) ^ (r + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg r) r))
        (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg (dK K))) (r + 1))
    exact mul_nonneg (mul_nonneg h1 hlog.le) hprod.le
  have hTJ0 : 0 ≤ TJ K σ J := by
    rw [TJ]
    exact mul_nonneg (pow_nonneg (hes_pxi_pos hr).le _) (Nat.cast_nonneg _)
  have hTJleT : TJ K σ J ≤ acT K σ := by
    have hp : pxi r ^ (r * J) ≤ 1 := hes_pxi_rJ_le_one hr J
    have hle : 0 ≤ pxi r ^ (r * J) := pow_nonneg (hes_pxi_pos hr).le _
    change pxi r ^ (r * J) * (pT r (dK K) σ : ℝ) ≤ (pT r (dK K) σ : ℝ)
    have hTnn : (0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := Nat.cast_nonneg _
    exact mul_le_of_le_one_left hTnn hp
  have hTleT : pxi r * TJ K σ J ≤ acT K σ :=
    le_trans (mul_le_of_le_one_left hTJ0 (hes_pxi_le_one r)) hTJleT
  have harith := even_step_arith (r := r) (d := dK K) (h := acH K b v) (σ := σ)
    hr hdK h19 hσge J hJ hnd
  intro s hs t0 t ht
  have hgoal : fAt (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) μ' t0 t)
      ((s : ℂ) / (1 : ℂ)) = 0 := by
    by_cases hso : Odd s
    · -- ### odd points: this is BW (29) itself
      have hs' : s ∈ oddBallZ (4 * SJ K r b v J) := ⟨hso, hs⟩
      have hpow : pxi r ^ (r + 1) ≤ pxi r ^ r := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (hes_pxi_pos hr).le r) (hes_pxi_le_one r)
      have hle : pxi r ^ (r + 1) * TJ K σ J ≤ pxi r ^ r * TJ K σ J :=
        mul_le_mul_of_nonneg_right hpow hTJ0
      simpa using hodd s hs' t0 t (le_trans ht hle)
    · -- ### even points: the Cauchy/Blaschke extrapolation
      by_contra hne
      have hne' : acg φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ) ≠ 0 := by
        simpa [acg] using hne
      set Zfin : Finset ℤ :=
        (Finset.Icc (-(((evX r J (acS K r b v)) : ℕ) : ℤ)) ((evX r J (acS K r b v)) : ℕ)).filter Odd
        with hZfin
      -- the four estimates
      have hU : ∀ z : ℂ, ‖z‖ = evR r J (acS K r b v) →
          ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t z‖ ≤
            ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ)‖
              * Real.exp (evU r (dK K) (acH K b v) σ J) :=
        even_step_U H J hJ μ' s hs t0 t ht hne'
      have hV : ∀ l ∈ Zfin, ∀ m ≤ evTp r J (acT K σ),
          ‖taylorC (acf φ α b k L ι v σ p (J + 1) μ' t0 t) m (l : ℂ)‖ ≤
            ‖acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ)‖
              * Real.exp (evV r (dK K) (acH K b v) σ J) := by
        rw [hZfin]
        exact even_step_V H J hJ μ' hodd s hs t0 t ht hne'
      have hW : ‖∏ l ∈ Zfin, bfac (evR r J (acS K r b v)) l (s : ℂ) ^
            (evTp r J (acT K σ) + 1)‖
          ≤ Real.exp (-(evW r (dK K) (acH K b v) σ J)) := by
        rw [hZfin]
        exact even_step_W H J s hs
      have hY : ∀ l ∈ Zfin, ∀ z : ℂ, ‖z - (l : ℂ)‖ = 1 / 3 →
          ‖∏ l' ∈ Zfin, bfac (evR r J (acS K r b v)) l' (s : ℂ) ^ (evTp r J (acT K σ) + 1)‖
            ≤ ‖∏ l' ∈ Zfin, bfac (evR r J (acS K r b v)) l' z ^ (evTp r J (acT K σ) + 1)‖
              * Real.exp (evY r (dK K) (acH K b v) σ J) := by
        rw [hZfin]
        exact even_step_Y H J s hs
      -- ### the `(14)`/`(15)` bridge: `g(s) ≠ 0` gives `f(s) ≠ 0`
      have htr : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ pxi r * TJ K σ J := by
        have hp1 : pxi r ^ (r + 1) ≤ pxi r := by
          rw [pow_succ]
          exact mul_le_of_le_one_left (hes_pxi_pos hr).le (hes_pxi_pow_le_one hr r)
        exact le_trans ht (mul_le_mul_of_nonneg_right hp1 hTJ0)
      have hs16 : ((|s| : ℤ) : ℝ) / 2 ^ (J + 1) ≤ 4 * acS K r b v := by
        have ha : ((|s| : ℤ) : ℝ) ≤ 4 * (pxi r ^ (-((r * J : ℕ) : ℤ)) * acS K r b v) := by
          simpa [SJ, ballZ] using hs
        have h2 := hes_div_two_pow_le_of_le_four hr ha hSnn
        linarith
      have hfne : acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ) ≠ 0 := by
        intro hf0
        have hgap := est1415_gap H (J + 1) hJ (pxi r * TJ K σ J) hTleT s hs16
        have h14 := est14 H (J + 1) hJ μ' (pxi r * TJ K σ J) hTleT t0 t htr ((s : ℂ))
        have h15 := est15 H (J + 1) μ' (pxi r * TJ K σ J) hTleT t0 t htr s hne'
        rw [hf0, zero_sub, norm_neg] at h14
        have hmono := le_trans h15 h14
        have hnorm : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by
          rw [Complex.norm_intCast, Int.cast_abs]
        rw [hnorm] at hmono
        exact absurd (Real.exp_le_exp.mp hmono) (not_le.mpr hgap)
      -- ### the geometry of the parameters
      have hSPge : 1216 ≤ evSP r J (acS K r b v) := hes_evSP_ge hr J hS608
      have hSPgeR : (1216 : ℝ) ≤ (evSP r J (acS K r b v) : ℝ) := by exact_mod_cast hSPge
      have hSP1 : (1 : ℝ) ≤ (evSP r J (acS K r b v) : ℝ) := by linarith
      have hX2 : (evX r J (acS K r b v) : ℝ) = 2 * (evSP r J (acS K r b v) : ℝ) := by
        rw [evX]; push_cast; ring
      have hR7 : evR r J (acS K r b v) = 7.2 * (evSP r J (acS K r b v) : ℝ) := rfl
      have hdel5 : evdelta r J (acS K r b v) = 5 * (evSP r J (acS K r b v) : ℝ) := rfl
      have h4SJ : 4 * SJ K r b v J ≤ (evX r J (acS K r b v) : ℝ) + 2 := hes_four_SJ_le_X_add_two
      have hszX : ((|s| : ℤ) : ℝ) ≤ (evX r J (acS K r b v) : ℝ) + 2 := le_trans hs h4SJ
      have hZ : ∀ l ∈ Zfin, ((|l| : ℤ) : ℝ) + 1 / 3 < evR r J (acS K r b v) := by
        intro l hl
        have hlX : ((|l| : ℤ) : ℝ) ≤ (evX r J (acS K r b v) : ℝ) :=
          abs_le_of_mem_Icc (Finset.mem_of_mem_filter l hl)
        have hlX2 : ((|l| : ℤ) : ℝ) ≤ 2 * (evSP r J (acS K r b v) : ℝ) := by
          rw [hX2] at hlX
          exact hlX
        rw [hR7]
        linarith
      have hsR : ‖(s : ℂ)‖ + evdelta r J (acS K r b v) ≤ evR r J (acS K r b v) := by
        have hnorm : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by
          rw [Complex.norm_intCast, Int.cast_abs]
        have hszX' : ((|s| : ℤ) : ℝ) ≤ 2 * (evSP r J (acS K r b v) : ℝ) + 2 := by
          rw [← hX2]; exact hszX
        rw [hnorm, hdel5, hR7]
        linarith
      have hdelta : 0 < evdelta r J (acS K r b v) := by
        rw [hdel5]; linarith
      have hsZ : ∀ l ∈ Zfin, (1 : ℝ) ≤ ‖(s : ℂ) - (l : ℂ)‖ := by
        intro l hl
        have hlo : Odd l := (Finset.mem_filter.mp hl).2
        have hne' : s ≠ l := by intro h; subst h; exact hso hlo
        have hone : (1 : ℤ) ≤ |s - l| := by
          have h0 : (0 : ℤ) < |s - l| := abs_pos.mpr (sub_ne_zero.mpr hne')
          omega
        have hnorm : ‖(s : ℂ) - (l : ℂ)‖ = ((|s - l| : ℤ) : ℝ) := by
          have h1 : (s : ℂ) - (l : ℂ) = ((s - l : ℤ) : ℂ) := (Int.cast_sub s l).symm
          rw [h1, Complex.norm_intCast, Int.cast_abs]
        rw [hnorm]
        exact_mod_cast hone
      -- ### the numerical conditions
      have h1 : Real.log (evR r J (acS K r b v) / evdelta r J (acS K r b v))
          + evU r (dK K) (acH K b v) σ J - evW r (dK K) (acH K b v) σ J < -Real.log 2 := harith.1
      have h2 : Real.log ((Zfin.card : ℝ) * ((evTp r J (acT K σ) : ℝ) + 1))
          + Real.log ((1 / 3) / (1 - 1 / 3)) + evV r (dK K) (acH K b v) σ J
          + evY r (dK K) (acH K b v) σ J < -Real.log 2 := by
        have hc : Zfin.card = evX r J (acS K r b v) := by
          rw [hZfin]
          exact card_filter_odd_Icc (by rw [evX]; exact even_two_mul _)
        rw [hc]
        simpa only [Nat.cast_add, Nat.cast_one] using harith.2
      -- ### the extrapolation
      have hcore : acf φ α b k L ι v σ p (J + 1) μ' t0 t (s : ℂ) = 0 :=
        extrap_core (fun z => acf φ α b k L ι v σ p (J + 1) μ' t0 t z)
          (hes_differentiable_fAt (ellM φ α b k v L) (QJ φ b k L ι v σ p (J + 1) μ' t0 t))
          (evR r J (acS K r b v)) (1 / 3) 1 (evdelta r J (acS K r b v))
          (by norm_num) (by norm_num) Zfin hZ (evTp r J (acT K σ)) (s : ℂ)
          hdelta hsR (by norm_num) hsZ
          (evU r (dK K) (acH K b v) σ J) (evV r (dK K) (acH K b v) σ J)
          (evW r (dK K) (acH K b v) σ J) (evY r (dK K) (acH K b v) σ J)
          hU hV hW hY h1 h2
      exact hfne hcore
  simpa using hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.descent_round -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `descent_round`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-! ### Helpers for the descent round -/

/-- `ξ = 1 − 0.536/r > 0` for `r ≥ 2`. -/
lemma descent_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h : (0.536 : ℝ) / (r : ℝ) ≤ 0.536 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr'
  unfold pxi
  linarith

/-- `VanSet` is antitone in the point set and in the multiplicity bound `Tt`. -/
lemma VanSet_mono {r : ℕ} {ℓ : Fin r → ℂ}
    {Qf : ℕ → (Fin (r - 1) → ℕ) → MvPolynomial (Fin (r + 1)) ℂ}
    {pts pts' : Set ℤ} {q : ℕ} {Tt Tt' : ℝ}
    (h : VanSet ℓ Qf pts q Tt) (hsub : pts' ⊆ pts) (hT : Tt' ≤ Tt) :
    VanSet ℓ Qf pts' q Tt' :=
  fun s hs t0 t ht => h s (hsub hs) t0 t (le_trans ht hT)

lemma ballZ_subset {X X' : ℝ} (h : X' ≤ X) : ballZ X' ⊆ ballZ X := fun _ hs => le_trans hs h

lemma acS_nonneg {K : Type*} [Field K] [NumberField K] {n : ℕ} (r : ℕ) (b : Fin n → ℤ) (v : ℕ) :
    (0 : ℝ) ≤ acS K r b v := by
  simp only [acS]; exact Nat.cast_nonneg _

lemma SJ_nonneg {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v J : ℕ)
    (hr : 2 ≤ r) : 0 ≤ SJ K r b v J := by
  simp only [SJ]
  exact mul_nonneg (le_of_lt (zpow_pos (descent_pxi_pos hr) _)) (acS_nonneg r b v)

/-- `S^{(J+1)} = ξ^{-r} S^{(J)}`. -/
lemma SJ_succ {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v J : ℕ)
    (hr : 2 ≤ r) : SJ K r b v (J + 1) = pxi r ^ (-(r : ℤ)) * SJ K r b v J := by
  simp only [SJ]
  have hne : pxi r ≠ 0 := ne_of_gt (descent_pxi_pos hr)
  have hexp : -(((r * (J + 1) : ℕ)) : ℤ) = -(r : ℤ) + (-(((r * J : ℕ)) : ℤ)) := by
    rw [Nat.mul_add, Nat.mul_one]
    push_cast
    ring
  rw [hexp, zpow_add₀ hne]
  ring

/-- `2S^{(J+1)} = 2ξ^{-r}S^{(J)} ≤ 4S^{(J)}` (`num_xi`: `ξ^{-r} ≤ 1.87`). -/
lemma two_mul_SJ_succ_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v J : ℕ)
    (hr : 2 ≤ r) : 2 * SJ K r b v (J + 1) ≤ 4 * SJ K r b v J := by
  rw [SJ_succ b v J hr]
  have h1 : pxi r ^ (-(r : ℤ)) ≤ (1.87 : ℝ) := (num_xi hr).1
  have hS : 0 ≤ SJ K r b v J := SJ_nonneg b v J hr
  nlinarith

/-- `T^{(J+1)} = ξ^{r} T^{(J)}`. -/
lemma TJ_succ {K : Type*} [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) (J : ℕ) :
    TJ K σ (J + 1) = pxi r ^ r * TJ K σ J := by
  simp only [TJ, Nat.mul_add, Nat.mul_one, pow_add]
  ring

/-- `ξT^{(J+1)} = ξ^{r+1}T^{(J)}`. -/
lemma pxi_mul_TJ_succ {K : Type*} [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ) (J : ℕ) :
    pxi r * TJ K σ (J + 1) = pxi r ^ (r + 1) * TJ K σ J := by
  rw [TJ_succ σ J, ← mul_assoc, ← pow_succ']


theorem descent_round {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J + 1 ≤ pI r (dK K)) (hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r (dK K) σ j : ℝ))
    (μ : Fin r → ℕ) (hμ : ∀ j, μ j < 2 ^ J) (hne : QJ φ b k L ι v σ p J μ 0 0 ≠ 0)
    (hinv : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 * SJ K r b v J)) 1 (pxi r * TJ K σ J)) :
    ∃ μ' : Fin r → ℕ, (∀ j, μ' j < 2 ^ (J + 1)) ∧ QJ φ b k L ι v σ p (J + 1) μ' 0 0 ≠ 0 ∧
      VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (J + 1) μ') (ballZ (2 * SJ K r b v (J + 1))) 1
        (pxi r * TJ K σ (J + 1)) := by
  have hJ' : J ≤ pI r (dK K) := Nat.le_trans (Nat.le_succ J) hJ
  have hr : 2 ≤ r := H.hr
  -- BW §20, p. 58: choose the parity vector `ε` of the descended polynomial first.
  obtain ⟨ε, hεne⟩ :=
    Qdesc_parity_ne_zero φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ hμ hne
  refine ⟨fun j => μ j + 2 ^ J * (ε j : ℕ), ?_, ?_, ?_⟩
  · -- the residues stay below `2^{J+1}`
    intro j
    dsimp only
    have hεj : (ε j : ℕ) ≤ 1 := by have := (ε j).isLt; omega
    have h1 : 2 ^ J * (ε j : ℕ) ≤ 2 ^ J := by
      calc 2 ^ J * (ε j : ℕ) ≤ 2 ^ J * 1 := Nat.mul_le_mul_left _ hεj
        _ = 2 ^ J := Nat.mul_one _
    have h2 : μ j < 2 ^ J := hμ j
    have hp : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    omega
  · exact hεne
  · -- BW §19: integer extrapolation `j = 1, …, r-1` at level `J`
    have hP : ∀ n, n + 1 ≤ r - 1 →
        VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ)
          (ballZ (2 ^ (n + 1) * SJ K r b v J)) 1 (pxi r ^ (n + 1) * TJ K σ J) := by
      intro n
      induction n with
      | zero => intro _; simpa using hinv
      | succ m ih =>
        intro hle
        have h1 : m + 1 ≤ r - 1 := by omega
        have h2 : m + 1 + 2 ≤ r := by omega
        exact extrap_int_step H J hJ' hnd μ (m + 1) h2 (ih h1)
    have hRm1 : r - 2 + 1 = r - 1 := by omega
    have hhalf : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ)
        (ballZ (4 * SJ K r b v J)) 2 (pxi r ^ r * TJ K σ J) :=
      extrap_half_step H J hJ' hnd μ
        (by simpa only [hRm1] using hP (r - 2) (by omega))
    have hodd : VanSet (fun i => lamP φ α v L i)
        (QJ φ b k L ι v σ p (J + 1) (fun j => μ j + 2 ^ J * (ε j : ℕ)))
        (oddBallZ (4 * SJ K r b v J)) 1 (pxi r ^ r * TJ K σ J) :=
      kummer_odd_step H J μ hμ (4 * SJ K r b v J) (pxi r ^ r * TJ K σ J) hhalf ε
    have heven : VanSet (fun i => lamP φ α v L i)
        (QJ φ b k L ι v σ p (J + 1) (fun j => μ j + 2 ^ J * (ε j : ℕ)))
        (ballZ (4 * SJ K r b v J)) 1 (pxi r ^ (r + 1) * TJ K σ J) :=
      extrap_even_step H J hJ hnd (fun j => μ j + 2 ^ J * (ε j : ℕ)) hodd
    -- shrink the ball and the multiplicity bound to the level `J+1` values
    exact VanSet_mono heven
      (ballZ_subset (two_mul_SJ_succ_le b v J hr))
      (le_of_eq (pxi_mul_TJ_succ σ J))

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qpoly_degreeOf -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

namespace Work.BW

/-! ### Helper lemmas for the degree bounds of the §13 auxiliary polynomial `Qpoly`.

`Qpoly` is a finite sum of terms of the shape

`C c * (aeval (X₀ + C a) q) * ∏ j, X_{j+1} ^ k_j`

where `q = hasseDeriv t₀ (Δ(·;h) ^ (λ₋₁+1))`.  The two lemmas below bound the `Y₀`-degree
of `aeval (X₀ + C a) q` by `q.natDegree` (using the fact that `Y₀ + a` has degree `1` in
`Y₀`) and its degree in every `Y_{j+1}` by `0` (since `Y₀ + a` does not involve `Y_{j+1}`). -/

/-- The `i`-degree of `aeval x q` is at most `q.natDegree * (degreeOf i x)`. -/
lemma aeval_degreeOf_le {σ : Type*} [DecidableEq σ] (i : σ) (x : MvPolynomial σ ℂ)
    (q : Polynomial ℚ) :
    (Polynomial.aeval x q).degreeOf i ≤ q.natDegree * x.degreeOf i := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro n hn
  rw [Finset.mem_range] at hn
  have hnle : n ≤ q.natDegree := Nat.lt_succ_iff.mp hn
  calc (q.coeff n • x ^ n).degreeOf i
      ≤ (x ^ n).degreeOf i := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_apply]
        exact MvPolynomial.degreeOf_C_mul_le _ _ _
    _ ≤ n * x.degreeOf i := MvPolynomial.degreeOf_pow_le i x n
    _ ≤ q.natDegree * x.degreeOf i := Nat.mul_le_mul_right _ hnle

/-- A finite sum of polynomials whose `i`-degree is bounded by `d` has `i`-degree `≤ d`. -/
lemma degreeOf_finset_sum_le {σ ι : Type*} [DecidableEq σ] (i : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) (d : ℕ) (h : ∀ x ∈ s, (f x).degreeOf i ≤ d) :
    (Finset.sum s f).degreeOf i ≤ d :=
  (MvPolynomial.degreeOf_sum_le i s f).trans (Finset.sup_le h)

/-- `natDegree (Δ(·;h)) ≤ h`, since `Δ(·;h) = (h!)⁻¹ ∏_{i<h} (X + C (i+1))`. -/
lemma natDegree_deltaPoly_le (h : ℕ) : (deltaPoly h).natDegree ≤ h := by
  unfold deltaPoly
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have : ∀ x ∈ Finset.range h, (Polynomial.X + Polynomial.C ((x:ℚ)+1)).natDegree = 1 :=
    fun x _ => Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl this]
  simp

/-- `natDegree (hasseDeriv t₀ (Δ(·;h) ^ (λ₋₁+1))) ≤ h (D₀+1)` for `λ₋₁ < D₀+1`:
the Hasse derivative does not increase the degree, `Δ ^ m` has degree `≤ m h`, and
`m = λ₋₁+1 ≤ D₀+1`. -/
lemma hasseDeriv_deltaPoly_natDegree_le (h D0 : ℕ) (lm1 : Fin (D0+1)) (t0 : ℕ) :
    (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm1 : ℕ) + 1))).natDegree ≤ h * (D0 + 1) := by
  refine (Polynomial.natDegree_hasseDeriv_le _ _).trans ?_
  refine (Nat.sub_le _ _).trans ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  refine (Nat.mul_le_mul_left _ (natDegree_deltaPoly_le h)).trans ?_
  refine (Nat.mul_le_mul_right h (Nat.succ_le_succ (Nat.lt_succ_iff.mp lm1.isLt))).trans ?_
  exact le_of_eq (Nat.mul_comm _ _)

/-- The `Y₀`-degree of a single summand of `Qpoly` is `≤ h (D₀+1)`. -/
lemma Qpoly_summand_degreeOf_zero {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (α' : Fin r → K) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj) :
    (MvPolynomial.C (φ (p lm) *
        (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
      * Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
      * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ))).degreeOf (0 : Fin (r+1))
      ≤ h * (D0 + 1) := by
  set c : ℂ := φ (p lm) *
    (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 with hc
  set A : MvPolynomial (Fin (r+1)) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hA
  set B : MvPolynomial (Fin (r+1)) ℂ := ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ))
    with hB
  have hx0 : (MvPolynomial.X (0 : Fin (r+1)) +
      MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf (0:Fin (r+1)) ≤ 1 := by
    refine (MvPolynomial.degreeOf_add_le (0 : Fin (r+1)) (MvPolynomial.X (0 : Fin (r+1)))
      (MvPolynomial.C ((lm.1 : ℕ) : ℂ))).trans ?_
    rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_C]
    simp
  have hA0 : A.degreeOf 0 ≤ h * (D0 + 1) := by
    rw [hA]
    refine (aeval_degreeOf_le 0 _ _).trans ?_
    refine (Nat.mul_le_mul_left _ hx0).trans ?_
    rw [mul_one]
    exact hasseDeriv_deltaPoly_natDegree_le h D0 lm.2.1 t0
  have hB0 : B.degreeOf 0 ≤ 0 := by
    rw [hB]
    have h := MvPolynomial.degreeOf_prod_le (0 : Fin (r+1)) (Finset.univ : Finset (Fin r))
        (fun b : Fin r => (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ)) : MvPolynomial (Fin (r+1)) ℂ))
    rw [Finset.sum_eq_zero
      (fun b _ => MvPolynomial.degreeOf_X_pow_of_ne _ (Fin.succ_ne_zero b).symm)] at h
    exact h
  calc (MvPolynomial.C c * A * B).degreeOf (0 : Fin (r+1))
      ≤ (MvPolynomial.C c * A).degreeOf (0 : Fin (r+1)) + B.degreeOf (0 : Fin (r+1)) :=
        MvPolynomial.degreeOf_mul_le (0 : Fin (r+1)) _ _
    _ ≤ A.degreeOf (0 : Fin (r+1)) + B.degreeOf (0 : Fin (r+1)) :=
        add_le_add (MvPolynomial.degreeOf_C_mul_le A (0 : Fin (r+1)) c) (le_refl _)
    _ ≤ A.degreeOf (0 : Fin (r+1)) + 0 := add_le_add (le_refl _) hB0
    _ ≤ h * (D0 + 1) := hA0

/-- The `Y_{j+1}`-degree of a single summand of `Qpoly` is `≤ D_j`. -/
lemma Qpoly_summand_degreeOf_succ {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (α' : Fin r → K) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj) (j : Fin r) :
    (MvPolynomial.C (φ (p lm) *
        (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
      * Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
      * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ))).degreeOf j.succ ≤ Dj j := by
  set c : ℂ := φ (p lm) *
    (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 with hc
  set A : MvPolynomial (Fin (r+1)) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (r+1)) + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hA
  set B : MvPolynomial (Fin (r+1)) ℂ := ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ))
    with hB
  have hxj : (MvPolynomial.X (0 : Fin (r+1)) +
      MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf j.succ = 0 := by
    apply le_antisymm
    · refine (MvPolynomial.degreeOf_add_le j.succ (MvPolynomial.X (0 : Fin (r+1)))
        (MvPolynomial.C ((lm.1 : ℕ) : ℂ))).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne (Fin.succ_ne_zero j), MvPolynomial.degreeOf_C]
      simp
    · exact Nat.zero_le _
  have hAj : A.degreeOf j.succ ≤ 0 := by
    rw [hA]
    refine (aeval_degreeOf_le j.succ _ _).trans ?_
    rw [hxj, Nat.mul_zero]
  have hBj : B.degreeOf j.succ ≤ Dj j := by
    rw [hB]
    have hsum : (∑ b ∈ (Finset.univ : Finset (Fin r)),
        (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ)) : MvPolynomial (Fin (r+1)) ℂ).degreeOf
          j.succ) = (lm.2.2 j : ℕ) := by
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro b _ hb
        exact MvPolynomial.degreeOf_X_pow_of_ne _ (fun hh => hb (Fin.succ_inj.mp hh).symm)
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · exact MvPolynomial.degreeOf_X_self_pow _ _
    have h := MvPolynomial.degreeOf_prod_le j.succ (Finset.univ : Finset (Fin r))
        (fun b : Fin r => (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ)) : MvPolynomial (Fin (r+1)) ℂ))
    rw [hsum] at h
    exact h.trans (Nat.lt_succ_iff.mp (lm.2.2 j).isLt)
  calc (MvPolynomial.C c * A * B).degreeOf j.succ
      ≤ (MvPolynomial.C c * A).degreeOf j.succ + B.degreeOf j.succ :=
        MvPolynomial.degreeOf_mul_le j.succ _ _
    _ ≤ A.degreeOf j.succ + B.degreeOf j.succ :=
        add_le_add (MvPolynomial.degreeOf_C_mul_le A j.succ c) (le_refl _)
    _ ≤ 0 + Dj j := add_le_add hAj hBj
    _ ≤ Dj j := le_of_eq (zero_add _)

/-- BW §13: the auxiliary polynomial `Qpoly` (defined in `Submission.Work.BW.analytic_core`,
with `Qval = eval (ptS (lamP …) s) (Qpoly …)`) has `Y₀`-degree `≤ h(D₀+1)` and, for every
`j : Fin r`, `Y_{j+1}`-degree `≤ D_j` — the degree bounds required by BW §13. -/
theorem Qpoly_degreeOf {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    (Qpoly φ b k L ι α' h D0 Dj p t0 t).degreeOf 0 ≤ h * (D0 + 1) ∧
    ∀ j : Fin r, (Qpoly φ b k L ι α' h D0 Dj p t0 t).degreeOf j.succ ≤ Dj j := by
  classical
  constructor
  · rw [Qpoly]
    apply degreeOf_finset_sum_le
    intro lm _
    exact Qpoly_summand_degreeOf_zero φ b k L ι α' h D0 Dj p t0 t lm
  · intro j
    rw [Qpoly]
    apply degreeOf_finset_sum_le
    intro lm _
    exact Qpoly_summand_degreeOf_succ φ b k L ι α' h D0 Dj p t0 t lm j

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # `Y₀`-shadow of the descended polynomial `Q^{(J)}` (BW §20)

Definitions used by `Work.BW.yfree_contradiction` (BW's degenerate-level argument: if every
`D_j < 2^J` then `Q^{(J)}_μ(·;0)` is a polynomial in `Y₀` alone — the substitution
`Y_{j+1}^{λ_j/2^J}` is trivial — and the curve value `fAt ℓ (Q^{(J)}) z` is the value of an
explicit univariate polynomial `ycQ`).

* `ycP h d t = (hasseDeriv t (Δ(·;h)^d))` with `ℚ`-coefficients pushed to `ℂ`;
* `ycY0 h d t a c = ycP h d t` composed with `X ↦ a X + c`;
* `ycQ φ h D0 Dj p J μ t0` is `Q^{(J)}_μ(·; t0, 0)` with the torus monomials dropped.
-/

namespace Work.BW

open MvPolynomial

/-- `(1/t!) (d/dz)^t (Δ(z;h)^d)`, with coefficients pushed from `ℚ` to `ℂ`. -/
noncomputable def ycP (h d t : ℕ) : Polynomial ℂ :=
  (Polynomial.hasseDeriv t (deltaPoly h ^ d)).map (algebraMap ℚ ℂ)

/-- The `Y₀`-part `(1/t!)(d/dz)^t (Δ(z;h)^d)|_{z = aY₀+c}` of a summand of `Q^{(J)}`. -/
noncomputable def ycY0 (h d t : ℕ) (a c : ℂ) : Polynomial ℂ :=
  (ycP h d t).comp (Polynomial.C a * Polynomial.X + Polynomial.C c)

/-- The univariate shadow of `Q^{(J)}_μ(·; t0, 0)`: the sum over the auxiliary index set of the
selected `λ` with the torus monomials dropped (they are `1` when `D_j < 2^J`). -/
noncomputable def ycQ {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) : Polynomial ℂ :=
  ∑ lm : AuxIdx r h D0 Dj,
    if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
      Polynomial.C (φ (p lm) * (ulcm h : ℂ) ^ t0) *
        ycY0 h ((lm.2.1 : ℕ) + 1) t0 (((2 : ℂ) ^ J)⁻¹) ((lm.1 : ℕ) : ℂ)
    else 0

lemma ycP_zero (h d : ℕ) : ycP h d 0 = (deltaPoly h ^ d).map (algebraMap ℚ ℂ) := by
  simp [ycP]

lemma ycY0_eval (h d t : ℕ) (a c z : ℂ) :
    (ycY0 h d t a c).eval z = (ycP h d t).eval (a * z + c) := by
  rw [ycY0, Polynomial.eval_comp]
  congr 1
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- `Polynomial.aeval` into `ℂ[X]` is "map the coefficients to `ℂ`, then compose". -/
lemma yc_aeval_eq_comp (q : Polynomial ℚ) (x : Polynomial ℂ) :
    Polynomial.aeval x q = (q.map (algebraMap ℚ ℂ)).comp x := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.aeval_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.monomial_comp]
    simp [Polynomial.C_eq_algebraMap]

/-- Evaluation of the affine substitution at `z`. -/
lemma yc_eval_lin1 (z a c : ℂ) :
    Polynomial.eval z (Polynomial.C a * Polynomial.X + Polynomial.C c) = a * z + c := by
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Evaluation of the affine `Y₀`-substitution on the curve. -/
lemma yc_eval_lin {r : ℕ} (ℓ : Fin r → ℂ) (z a c : ℂ) :
    MvPolynomial.eval (ptC ℓ z)
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c) = a * z + c := by
  simp [ptC]

/-- Bridge between the multivariate value of a single summand of `Qdesc` and the univariate
polynomial `ycY0`. -/
lemma yc_eval_aeval {r : ℕ} (ℓ : Fin r → ℂ) (z a c : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ z)
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X (0 : Fin (r + 1)) +
          MvPolynomial.C c) q)
      = ((q.map (algebraMap ℚ ℂ)).comp
          (Polynomial.C a * Polynomial.X + Polynomial.C c)).eval z := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.aeval_add, Polynomial.map_add, Polynomial.add_comp,
      MvPolynomial.eval_add, Polynomial.eval_add, hp, hq]
  | monomial n a' =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.monomial_comp,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.algebraMap_apply,
      MvPolynomial.eval_C, yc_eval_lin, yc_eval_lin1]

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_roots_mult_eq_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- A polynomial `Q` over `ℂ` whose Hasse derivatives of all orders `< m` vanish at `a` has a zero
of order at least `m` at `a`, i.e. `(X - C a)^m ∣ Q`.

This is the Hasse-derivative form of the Taylor expansion: composing with `X + C a` (the `taylor`
shift) turns the condition on the Hasse derivatives into the vanishing of the lowest `m`
coefficients, which is exactly divisibility by `X^m`, transported back along the algebra
equivalence `X ↦ X + C a`. -/
theorem yc_hasseDeriv_roots_dvd (Q : ℂ[X]) (a : ℂ) (m : ℕ)
    (h : ∀ j, j < m → (hasseDeriv j Q).eval a = 0) :
    (X - C a) ^ m ∣ Q := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro d hd
  rw [← taylor_apply, taylor_coeff]
  exact h d hd

/-- A product of divisors that are pairwise coprime divides the target: specialised to the
`X - C (s i)` powers appearing in the root-counting argument. -/
theorem yc_prod_X_sub_C_pow_dvd (Q : ℂ[X]) (m : ℕ) {M : ℕ} (s : Fin M → ℂ)
    (hinj : Function.Injective s)
    (h : ∀ i, (X - C (s i)) ^ m ∣ Q) :
    (∏ i : Fin M, (X - C (s i)) ^ m) ∣ Q := by
  refine Fintype.prod_dvd_of_coprime ?_ h
  intro i j hij
  exact ((pairwise_coprime_X_sub_C hinj) hij).pow

/-- The degree of `∏ i, (X - C (s i))^m` is `m * M`: each factor is monic of degree `m`, and the
degree of a product of monics is the sum of the degrees. -/
theorem yc_natDegree_prod_X_sub_C_pow (m M : ℕ) (s : Fin M → ℂ) :
    (∏ i : Fin M, (X - C (s i)) ^ m).natDegree = m * M := by
  rw [natDegree_prod_of_monic (s := Finset.univ)]
  · simp [Nat.mul_comm]
  · intro i _
    exact (monic_X_sub_C (s i)).pow m

/-- Multiplicity form of the obstruction used at the degenerate (Y-free) descent levels: a
polynomial `Q ∈ ℂ[X]` which has a zero of multiplicity `≥ m` at each of `M` distinct points, and
whose degree is `< m * M`, is identically zero. -/
theorem yc_roots_mult_eq_zero (Q : Polynomial ℂ) (m M : ℕ) (s : Fin M → ℂ)
    (hinj : Function.Injective s)
    (hroot : ∀ i : Fin M, ∀ j : ℕ, j < m → Polynomial.eval (s i) (Polynomial.hasseDeriv j Q) = 0)
    (hdeg : Q.natDegree < m * M) : Q = 0 := by
  by_contra hQ
  -- Each point `s i` is a zero of multiplicity `≥ m`, hence `(X - C (s i))^m ∣ Q`.
  have hdvd : (∏ i : Fin M, (X - C (s i)) ^ m) ∣ Q :=
    yc_prod_X_sub_C_pow_dvd Q m s hinj (fun i => yc_hasseDeriv_roots_dvd Q (s i) m (hroot i))
  -- The product of the `M` pairwise-coprime factors is monic of degree exactly `m * M`.
  have hmonic : (∏ i : Fin M, (X - C (s i)) ^ m).Monic :=
    monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (s i)).pow m)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hQ
  rw [yc_natDegree_prod_X_sub_C_pow m M s] at hle
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_num -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-!
# `Work.BW.yc_num` — the pure numeric core of the Y-free counting inequality

BW §20 (Baker–Wüstholz, *Logarithmic forms and group varieties*, Crelle 442 (1993))
compares a count of lattice points, `h·(D₀+1)`, against the size of the box cut out by
`ξ`, `T` and `S = 16 r d h`. In the degenerate (`Y`-free) level, whose level-index `Y`
vanishes, the comparison reduces to the single real inequality

`h·(D₀+1) < ξ·T·(4S − 1)`,   `D₀ = pD0 r d σ`, `T = pT r d σ`, `S = pS r d h`, `ξ = pxi r`,

under the standing normalisations `r ≥ 2`, `d ≥ 1`, `σ_j ≥ 1/d`.

The mathematics is entirely quantitative, with a very large margin (~1300·r·d·log(2rd)):
`D₀ ≤ r·pD/(2 log(2rd))`, `T > 11.75·r·pD − 1`, `4S − 1 ≥ 63 r d h`, `ξ ≥ 0.7`, and
`pD ≥ 1` (indeed `pD ≥ 2 r² d log(2rd)`). The only genuinely nonlinear step is isolated in
`yc_num_arith`.
-/

/-- Pure numeric core of `yc_num`: with `r ≥ 2`, `d ≥ 1`, `h ≥ 1`, `L ≥ 4/3` and `Y ≥ 0.18`,
`h·(Y/(2L) + 1) < 0.7·(11.75·Y − 1)·(63·r·d·h)`. The worst case is the corner
`r = 2, d = 1, Y = 0.18, L = 4/3`, where the two sides are `1.0675` and `98.343`. -/
lemma yc_num_arith {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) {Y L : ℝ}
    (hL : (4 : ℝ) / 3 ≤ L) (hY : (0.18 : ℝ) ≤ Y) :
    (h : ℝ) * (Y / (2 * L) + 1) < 0.7 * (11.75 * Y - 1) * (63 * (r : ℝ) * (d : ℝ) * (h : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  have hstep : Y / (2 * L) ≤ 3 * Y / 8 := by
    have h2L : (8 : ℝ) / 3 ≤ 2 * L := by linarith
    have h0 : (0 : ℝ) ≤ Y := by linarith
    calc Y / (2 * L) ≤ Y / ((8 : ℝ) / 3) := div_le_div_of_nonneg_left h0 (by norm_num) h2L
      _ = 3 * Y / 8 := by ring
  have hrd2 : (2 : ℝ) ≤ (r : ℝ) * (d : ℝ) := by nlinarith [hr2, hd1]
  have hcore : Y / (2 * L) + 1 < 44.1 * ((r : ℝ) * (d : ℝ)) * (11.75 * Y - 1) := by
    have hprod : (0 : ℝ) ≤ ((r : ℝ) * (d : ℝ) - 2) * (Y - 0.18) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hstep, hY, hrd2, hprod]
  calc (h : ℝ) * (Y / (2 * L) + 1)
      < (h : ℝ) * (44.1 * ((r : ℝ) * (d : ℝ)) * (11.75 * Y - 1)) :=
        mul_lt_mul_of_pos_left hcore hhpos
    _ = 0.7 * (11.75 * Y - 1) * (63 * (r : ℝ) * (d : ℝ) * (h : ℝ)) := by ring

/-- The pure numeric core of the Y-free counting inequality (BW §20, degenerate level): for `r ≥ 2`, `d ≥ 1`, `h ≥ 1` and `σ_j ≥ 1/d`, the reduced bound `h(D₀+1) < ξ·T·(4S−1)` holds, where `D₀ = pD0 r d σ`, `T = pT r d σ`, `S = pS r d h` and `ξ = pxi r`. -/
theorem yc_num {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (h : ℝ) * ((pD0 r d σ : ℝ) + 1) <
      pxi r * (pT r d σ : ℝ) * (4 * (pS r d h : ℝ) - 1) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  -- positivity of `pD`
  have hPge : (1 : ℝ) ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hPpos : (0 : ℝ) < pD r d σ := by linarith
  -- the logarithm `L = log (2rd)`
  have hLge : (4 : ℝ) / 3 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := log_2rd_ge hr hd
  have hLpos : (0 : ℝ) < Real.log (2 * (r : ℝ) * (d : ℝ)) := by linarith
  -- `D₀ = ⌊rD/(2L)⌋ ≤ rD/(2L)`
  have hD0le : (pD0 r d σ : ℝ) ≤ (r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))) := by
    rw [pD0]
    apply Nat.floor_le
    exact div_nonneg (mul_nonneg (by linarith) (le_of_lt hPpos)) (by linarith)
  -- `T = ⌊11.75 rD⌋ > 11.75 rD − 1`
  have hTgt : (11.75 : ℝ) * ((r : ℝ) * pD r d σ) - 1 < (pT r d σ : ℝ) := by
    have h := Nat.lt_floor_add_one ((11.75 : ℝ) * (r : ℝ) * pD r d σ)
    rw [pT]
    linarith
  -- `4S − 1 = 64 r d h − 1 ≥ 63 r d h`
  have hone : (1 : ℝ) ≤ (r : ℝ) * (d : ℝ) * (h : ℝ) := by
    have hrd : (1 : ℝ) ≤ (r : ℝ) * (d : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le hrd hh1
  have hS : 63 * (r : ℝ) * (d : ℝ) * (h : ℝ) ≤ 4 * (pS r d h : ℝ) - 1 := by
    have hcast : ((pS r d h : ℕ) : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
      simp only [pS]; push_cast; ring
    rw [hcast]
    nlinarith [hone]
  have hSnn : (0 : ℝ) ≤ 4 * (pS r d h : ℝ) - 1 := by linarith [hS, hone]
  -- `ξ ≥ 0.7`, and the numeric core
  have hY : (0.18 : ℝ) ≤ (r : ℝ) * pD r d σ := by nlinarith [hr2, hPge]
  have harith := yc_num_arith (r := r) (d := d) (h := h) hr hd hh
    (Y := (r : ℝ) * pD r d σ) (L := Real.log (2 * (r : ℝ) * (d : ℝ))) hLge hY
  calc (h : ℝ) * ((pD0 r d σ : ℝ) + 1)
      ≤ (h : ℝ) * ((r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hhpos)
    _ < 0.7 * (11.75 * ((r : ℝ) * pD r d σ) - 1) * (63 * (r : ℝ) * (d : ℝ) * (h : ℝ)) := harith
    _ ≤ 0.7 * (pT r d σ : ℝ) * (63 * (r : ℝ) * (d : ℝ) * (h : ℝ)) := by
        have h1 : (0.7 : ℝ) * (11.75 * ((r : ℝ) * pD r d σ) - 1) < 0.7 * (pT r d σ : ℝ) :=
          mul_lt_mul_of_pos_left hTgt (by norm_num)
        have hpos : (0 : ℝ) < 63 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by linarith [hone]
        exact le_of_lt (mul_lt_mul_of_pos_right h1 hpos)
    _ ≤ 0.7 * (pT r d σ : ℝ) * (4 * (pS r d h : ℝ) - 1) := by
        exact mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ pxi r * (pT r d σ : ℝ) * (4 * (pS r d h : ℝ) - 1) := by
        have hxi : (0.7 : ℝ) ≤ pxi r := pxi_ge hr
        have hTnn : (0 : ℝ) ≤ (pT r d σ : ℝ) := Nat.cast_nonneg _
        have h1 : (0.7 : ℝ) * (pT r d σ : ℝ) ≤ pxi r * (pT r d σ : ℝ) :=
          mul_le_mul_of_nonneg_right hxi hTnn
        exact mul_le_mul_of_nonneg_right h1 hSnn

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_geom -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pure real-arithmetic core of `yc_geom`.  For `0 < ξ ≤ 1`, `0 ≤ T`, `0 ≤ S` and any
`r, J`, writing `ζ = ξ^{rJ} ∈ (0,1]`:
* `(⌊ξT^{(J)}⌋+1) ≥ ξT^{(J)} = ξζT` because `⌊x⌋ + 1 ≥ x`;
* `2⌊2S^{(J)}⌋+1 ≥ 4S^{(J)} − 1 = 4ζ^{-1}S − 1` because `⌊y⌋ > y − 1`;
* the product is `≥ ξζT·(4ζ^{-1}S − 1) = ξT(4S − ζ) ≥ ξT(4S − 1)` since `ζ ≤ 1`. -/
private lemma bwLocal532_yc_geom_aux {ξ T S : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hT : 0 ≤ T)
    (_hS : 0 ≤ S) (r J : ℕ) :
    ξ * T * (4 * S - 1) ≤
      ((⌊ξ * (ξ ^ (r * J) * T)⌋₊ : ℝ) + 1) *
        (2 * (⌊2 * (ξ ^ (-((r * J : ℕ) : ℤ)) * S)⌋₊ : ℝ) + 1) := by
  have hζpos : 0 < ξ ^ (r * J) := pow_pos hξ0 _
  have hζle : ξ ^ (r * J) ≤ 1 := pow_le_one₀ (le_of_lt hξ0) hξ1
  have hzpow : ξ ^ (-((r * J : ℕ) : ℤ)) = (ξ ^ (r * J))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow]
  have hA : ξ * (ξ ^ (r * J) * T) ≤ ((⌊ξ * (ξ ^ (r * J) * T)⌋₊ : ℝ) + 1) :=
    le_of_lt (Nat.lt_floor_add_one _)
  have hB : 4 * (ξ ^ (r * J))⁻¹ * S - 1 ≤ 2 * (⌊2 * ((ξ ^ (r * J))⁻¹ * S)⌋₊ : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (2 * ((ξ ^ (r * J))⁻¹ * S))
    linarith
  have hxnn : 0 ≤ ξ * (ξ ^ (r * J) * T) := by positivity
  have hBnn : 0 ≤ 2 * (⌊2 * ((ξ ^ (r * J))⁻¹ * S)⌋₊ : ℝ) + 1 := by positivity
  have hξT : 0 ≤ ξ * T := by positivity
  calc ξ * T * (4 * S - 1)
      ≤ ξ * T * (4 * S - ξ ^ (r * J)) := by
        apply mul_le_mul_of_nonneg_left _ hξT
        linarith
    _ = ξ * (ξ ^ (r * J) * T) * (4 * (ξ ^ (r * J))⁻¹ * S - 1) := by
        field_simp
    _ ≤ (⌊ξ * (ξ ^ (r * J) * T)⌋₊ + 1) * (2 * ⌊2 * ((ξ ^ (r * J))⁻¹ * S)⌋₊ + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hA hBnn
        have h2 := mul_le_mul_of_nonneg_left hB hxnn
        calc ξ * (ξ ^ (r * J) * T) * (4 * (ξ ^ (r * J))⁻¹ * S - 1)
            = (ξ * (ξ ^ (r * J) * T)) * (4 * (ξ ^ (r * J))⁻¹ * S - 1) := by ring
          _ ≤ (ξ * (ξ ^ (r * J) * T)) * (2 * ⌊2 * ((ξ ^ (r * J))⁻¹ * S)⌋₊ + 1) := h2
          _ ≤ ((⌊ξ * (ξ ^ (r * J) * T)⌋₊ : ℝ) + 1) *
                (2 * ⌊2 * ((ξ ^ (r * J))⁻¹ * S)⌋₊ + 1) := h1

/-- The uniform (all-`J`) geometric lower bound for the Y-free counting inequality: for `r ≥ 2` and every descent level `J`, the product `(⌊ξT^{(J)}⌋+1)(2⌊2S^{(J)}⌋+1)` dominates the reduced bound `ξ·T·(4S−1)`. Uses `S^{(J)}T^{(J)} = ST`: with `ζ = ξ^{rJ} ∈ (0,1]`, `S^{(J)} = ζ^{-1}S` and `T^{(J)} = ζT`, the two factors are `≥ ξζT` and `≥ 4ζ^{-1}S − 1`. -/
theorem yc_geom {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v J : ℕ)
    (σ : Fin r → ℝ) (hr : 2 ≤ r) :
    pxi r * (pT r (dK K) σ : ℝ) * (4 * (pS r (dK K) (acH K b v) : ℝ) - 1)
      ≤ ((⌊pxi r * TJ K σ J⌋₊ : ℝ) + 1) * (2 * (⌊2 * SJ K r b v J⌋₊ : ℝ) + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hξ0 : 0 < pxi r := by
    rw [pxi]
    have h : (0.536 : ℝ) / r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  have hξ1 : pxi r ≤ 1 := by
    rw [pxi]
    have h : (0 : ℝ) ≤ (0.536 : ℝ) / r := by positivity
    linarith
  have key := bwLocal532_yc_geom_aux hξ0 hξ1
    (show (0 : ℝ) ≤ (pT r (dK K) σ : ℝ) by positivity)
    (show (0 : ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) by positivity) r J
  show pxi r * (pT r (dK K) σ : ℝ) * (4 * (pS r (dK K) (acH K b v) : ℝ) - 1)
      ≤ ((⌊pxi r * (pxi r ^ (r * J) * (pT r (dK K) σ : ℝ))⌋₊ : ℝ) + 1) *
        (2 * (⌊2 * (pxi r ^ (-((r * J : ℕ) : ℤ)) *
          (pS r (dK K) (acH K b v) : ℝ))⌋₊ : ℝ) + 1)
  exact key

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_count -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The counting inequality at the degenerate (Y-free) descent level `J`: the product of the
number of admissible points `2⌊2S^{(J)}⌋+1` and of the admissible derivative orders
`⌊ξT^{(J)}⌋+1` exceeds the `Y₀`-degree bound `h(D₀+1)`. Here `S^{(J)} = ξ^{-rJ}S`,
`T^{(J)} = ξ^{rJ}T` (so `S^{(J)}T^{(J)} = ST`), `S = 16rdh`, `T = ⌊11.75 r D⌋` and `ξ = 1-0.536/r`. -/
theorem yc_count {K : Type*} [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) (hr : 2 ≤ r) (hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j) (J : ℕ) :
    acH K b v * (pD0 r (dK K) σ + 1) <
      (⌊pxi r * TJ K σ J⌋₊ + 1) * (2 * ⌊2 * SJ K r b v J⌋₊ + 1) := by
  have hd : 1 ≤ dK K := by rw [dK]; exact Module.finrank_pos
  rcases Nat.eq_zero_or_pos (acH K b v) with h0 | hpos
  · rw [h0, Nat.zero_mul]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  · have hN := yc_num (r := r) (d := dK K) (h := acH K b v) hr hd hpos σ hσ
    have hG := yc_geom (K := K) b v J σ hr
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    linarith [hN, hG]

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_hasseDeriv_comp_affine -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- Iterated formal derivative along a substitution `X ↦ P` whose derivative is the constant
`a`: it pulls out the scalar `a ^ n`.  This is the chain rule iterated for a constant-derivative
inner polynomial. -/
private lemma bwLocal534_iterate_derivative_comp_of_derivative_eq_C (q P : Polynomial ℂ) (a : ℂ)
    (hP : Polynomial.derivative P = Polynomial.C a) (n : ℕ) :
    Polynomial.derivative^[n] (q.comp P) =
      Polynomial.C (a ^ n) * (Polynomial.derivative^[n] q).comp P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, hP,
      ← Function.iterate_succ_apply' (f := Polynomial.derivative) (n := n) (x := q),
      ← mul_assoc, ← map_mul, ← pow_succ]

/-- The Hasse derivative along an affine substitution `X ↦ aX + c`: it commutes with the
substitution up to the scalar `a^n`. -/
theorem yc_hasseDeriv_comp_affine (q : Polynomial ℂ) (a c : ℂ) (n : ℕ) :
    Polynomial.hasseDeriv n (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.C (a ^ n) *
        (Polynomial.hasseDeriv n q).comp (Polynomial.C a * Polynomial.X + Polynomial.C c) := by
  have hP : Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.C c)
      = Polynomial.C a := by simp
  have hg := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) n)
    (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
  have hq := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) n) q
  have hg' : n.factorial • Polynomial.hasseDeriv n
        (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.derivative^[n] (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c)) := hg
  have hq' : n.factorial • Polynomial.hasseDeriv n q = Polynomial.derivative^[n] q := hq
  have hLHS : Polynomial.C ((n.factorial : ℕ) : ℂ) *
        Polynomial.hasseDeriv n (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.C (a ^ n) *
        (Polynomial.derivative^[n] q).comp (Polynomial.C a * Polynomial.X + Polynomial.C c) := by
    rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul, hg',
      bwLocal534_iterate_derivative_comp_of_derivative_eq_C q
        (Polynomial.C a * Polynomial.X + Polynomial.C c) a hP n]
  have hRHS : Polynomial.C ((n.factorial : ℕ) : ℂ) *
        (Polynomial.C (a ^ n) *
          (Polynomial.hasseDeriv n q).comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.C (a ^ n) *
        (Polynomial.derivative^[n] q).comp (Polynomial.C a * Polynomial.X + Polynomial.C c) := by
    have hfacq : Polynomial.C ((n.factorial : ℕ) : ℂ) * Polynomial.hasseDeriv n q
        = Polynomial.derivative^[n] q := by
      rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul, hq']
    rw [mul_left_comm, ← Polynomial.C_mul_comp, hfacq]
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    (hLHS.trans hRHS.symm)

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_main_identity -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- At a degenerate level `J` (every `D_j < 2^J`) every exponent `λ_j / 2^J` in `Qdesc` is `0`,
so the torus monomials of `Q^{(J)}` are trivial and the curve value `fAt ℓ (Q^{(J)}_μ(·;t0,0))`
is the value of the univariate shadow `ycQ` of `yc_defs`. -/
theorem yc_main_identity {K : Type*} [Field K] {n r : ℕ} (ℓ : Fin r → ℂ) (φ : K →+* ℂ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ)
    (hDj : ∀ j, (Dj j : ℝ) < 2 ^ J) (z : ℂ) :
    fAt ℓ (Qdesc φ b k L ι h D0 Dj p J μ t0 0) z = (ycQ φ h D0 Dj p J μ t0).eval z := by
  have hnat : ∀ j : Fin r, Dj j < 2 ^ J := fun j => by exact_mod_cast hDj j
  rw [fAt, Qdesc, ycQ]
  rw [MvPolynomial.eval_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc, if_pos hc]
    have hzero : ∀ j : Fin r, (lm.2.2 j : ℕ) / 2 ^ J = 0 := by
      intro j
      apply Nat.div_eq_of_lt
      have h1 := (lm.2.2 j).isLt
      have h2 := hnat j
      omega
    have hΔ : (∏ m : Fin (r - 1),
        Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((0 : Fin (r - 1) → ℕ) m)) = 1 := by
      refine Finset.prod_eq_one (fun m _ => ?_)
      exact Delta_zero _
    have hX : (∏ j : Fin r,
        (MvPolynomial.X j.succ : MvPolynomial (Fin (r + 1)) ℂ) ^ ((lm.2.2 j : ℕ) / 2 ^ J)) = 1 := by
      refine Finset.prod_eq_one (fun j _ => ?_)
      rw [hzero j, pow_zero]
    rw [hΔ, hX, mul_one]
    simp only [mul_one]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, yc_eval_aeval]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    simp [ycY0, ycP]
  · rw [if_neg hc, if_neg hc]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.yc_deriv_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- Hasse derivative of the affine substitution `X ↦ aX + c`: the `n`-th Hasse derivative of
`q(X)` composed with `X ↦ aX + c` is `a^n` times the `n`-th Hasse derivative of `q` evaluated
at `aX + c`.  Proved via the iterated ordinary derivative. -/
lemma hasseDeriv_comp_affine_aux (q : ℂ[X]) (a c : ℂ) (n : ℕ) :
    Polynomial.hasseDeriv n (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.C (a ^ n) *
        (Polynomial.hasseDeriv n q).comp (Polynomial.C a * Polynomial.X + Polynomial.C c) := by
  have iter : (Polynomial.derivative)^[n] (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c))
      = Polynomial.C (a ^ n) * ((Polynomial.derivative)^[n] q).comp
          (Polynomial.C a * Polynomial.X + Polynomial.C c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp]
      have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.C c)
          = Polynomial.C a := by simp
      have hiter : Polynomial.derivative ((Polynomial.derivative)^[n] q)
          = (Polynomial.derivative)^[n.succ] q :=
        (Function.iterate_succ_apply' Polynomial.derivative n q).symm
      rw [hd, hiter, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ]
  have hfac : ∀ (p : ℂ[X]),
      Polynomial.hasseDeriv n p = Polynomial.C (((n.factorial : ℂ))⁻¹) * (Polynomial.derivative)^[n] p := by
    intro p
    have h : Polynomial.C (((n.factorial : ℂ))) * Polynomial.hasseDeriv n p
        = (Polynomial.derivative)^[n] p := by
      have h0 := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) n) p
      rw [← Nat.cast_smul_eq_nsmul ℂ n.factorial (Polynomial.hasseDeriv n)] at h0
      rw [LinearMap.smul_apply] at h0
      simpa only [Polynomial.smul_eq_C_mul] using h0
    have hnz : ((n.factorial : ℂ)) ≠ 0 := by simp [Nat.factorial_ne_zero]
    rw [← h, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hnz, Polynomial.C_1, one_mul]
  rw [hfac (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C c)), hfac q, iter]
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  ring

/-- `hasseDeriv` commutes with left multiplication by a constant. -/
lemma hasseDeriv_C_mul' (t : ℕ) (R : ℂ) (P : ℂ[X]) :
    Polynomial.hasseDeriv t (Polynomial.C R * P)
      = Polynomial.C R * Polynomial.hasseDeriv t P := by
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]

/-- The `t`-th Hasse derivative of `ycP h d 0` is `ycP h d t`. -/
lemma ycP_hasseDeriv (h d t : ℕ) :
    Polynomial.hasseDeriv t (ycP h d 0) = ycP h d t := by
  simp only [ycP, Polynomial.hasseDeriv_zero, LinearMap.id_coe, id_eq,
    Polynomial.hasseDeriv_map]

/-- The `t₀`-th Hasse derivative of the `Y₀`-shadow `ycY0 h d 0 a c` is `a^{t₀}` times
`ycY0 h d t₀ a c`. -/
lemma ycY0_hasseDeriv (h d t0 : ℕ) (a c : ℂ) :
    Polynomial.hasseDeriv t0 (ycY0 h d 0 a c)
      = Polynomial.C (a ^ t0) * ycY0 h d t0 a c := by
  have h1 := hasseDeriv_comp_affine_aux (ycP h d 0) a c t0
  simp only [ycY0] at h1 ⊢
  rw [h1, ycP_hasseDeriv]

/-- The twist `Q^{(J)}_μ(·;t0,0)` is, up to the scalar `(ulcm h)^{t0}`, the `t0`-th Hasse
derivative of the univariate shadow of `Q^{(J)}_μ(·;0)` (with `ycQ` as defined in `yc_defs`). -/
theorem yc_deriv_eq {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) :
    Polynomial.C ((ulcm h : ℂ) ^ t0) * Polynomial.hasseDeriv t0 (ycQ φ h D0 Dj p J μ 0)
      = Polynomial.C ((((2 : ℂ) ^ J)⁻¹) ^ t0) * ycQ φ h D0 Dj p J μ t0 := by
  classical
  unfold ycQ
  rw [Finset.mul_sum]
  rw [map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro lm _
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc, if_pos hc]
    rw [hasseDeriv_C_mul', ycY0_hasseDeriv]
    simp only [Polynomial.C_mul, pow_zero, mul_one]
    ring
  · rw [if_neg hc, if_neg hc]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.yfree_contradiction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2000000

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `yfree_contradiction`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-! ### Helpers for `yfree_contradiction`

The degenerate-level argument: at a level `J` where every `D_j < 2^J`, the exponents
`λ_j / 2^J` of `Qdesc` vanish, so `Q^{(J)}_μ(·;t₀,0)` is a polynomial in `Y₀` alone and its curve
values are those of the univariate polynomial `ycQ` (`yc_defs`).  Its `t₀`-th Hasse derivative is
the next twist (`yc_deriv_eq`), so (29) at level `J` says that `ycQ` has a zero of multiplicity
`⌊ξT^{(J)}⌋+1` at each of the `2⌊2S^{(J)}⌋+1` points `s ∈ ballZ (2S^{(J)})`.  Since the degree
bound `h(D₀+1)` is smaller than the product `yc_count`, `ycQ = 0`, and `Q` vanishes on all of
`ℂ` on the curve; being a polynomial in `Y₀` alone it must be zero, contradicting `hne`. -/

open MvPolynomial

/-- A finite sum of univariate polynomials of degree `≤ d` has degree `≤ d`. -/
lemma yc_natDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- `fAt` at a natural argument is evaluation at `ptS`. -/
lemma yc_fAt_natCast {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) (s : ℕ) :
    fAt ℓ P (s : ℂ) = MvPolynomial.eval (ptS ℓ s) P := rfl

/-- The `Y₀`-degree bound for the univariate shadow of `Q^{(J)}_μ(·;0)`. -/
lemma ycQ_natDegree {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) :
    (ycQ φ h D0 Dj p J μ 0).natDegree ≤ h * (D0 + 1) := by
  classical
  rw [ycQ]
  refine yc_natDegree_finset_sum_le _ _ _ fun lm _ => ?_
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hC : (Polynomial.C (φ (p lm) * (ulcm h : ℂ) ^ 0)).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have hY : (ycY0 h ((lm.2.1 : ℕ) + 1) 0 (((2 : ℂ) ^ J)⁻¹) ((lm.1 : ℕ) : ℂ)).natDegree
        ≤ h * (D0 + 1) := by
      rw [ycY0]
      refine Polynomial.natDegree_comp_le.trans ?_
      have hp : (ycP h ((lm.2.1 : ℕ) + 1) 0).natDegree ≤ h * (D0 + 1) := by
        rw [ycP, Polynomial.hasseDeriv_zero]
        refine Polynomial.natDegree_map_le.trans ?_
        refine Polynomial.natDegree_pow_le.trans ?_
        refine (Nat.mul_le_mul_left _ (natDegree_deltaPoly_le h)).trans ?_
        refine (Nat.mul_le_mul_right h
          (Nat.succ_le_succ (Nat.lt_succ_iff.mp lm.2.1.isLt))).trans ?_
        exact le_of_eq (Nat.mul_comm _ _)
      have hq : (Polynomial.C (((2 : ℂ) ^ J)⁻¹) * Polynomial.X +
          Polynomial.C ((lm.1 : ℕ) : ℂ)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine Polynomial.natDegree_mul_le.trans ?_
          simp
        · simp
      calc (ycP h ((lm.2.1 : ℕ) + 1) 0).natDegree *
            (Polynomial.C (((2 : ℂ) ^ J)⁻¹) * Polynomial.X +
              Polynomial.C ((lm.1 : ℕ) : ℂ)).natDegree
          ≤ (h * (D0 + 1)) * 1 := Nat.mul_le_mul hp hq
        _ = h * (D0 + 1) := Nat.mul_one _
    omega
  · rw [if_neg hc]
    simp

/-- At a degenerate level, `Q^{(J)}_μ(·;t₀,t)` is constant in `Y₁,…,Y_r`. -/
lemma yc_yfree {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (hDj : ∀ j, (Dj j : ℝ) < 2 ^ J) (i : Fin r) :
    (Qdesc φ b k L ι h D0 Dj p J μ t0 t).degreeOf i.succ = 0 := by
  classical
  rw [Qdesc]
  refine le_antisymm ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro lm _
  have he : ∀ j, (lm.2.2 j : ℕ) / 2 ^ J = 0 := by
    intro j
    have h1 : (lm.2.2 j : ℕ) ≤ Dj j := Nat.lt_succ_iff.mp (lm.2.2 j).isLt
    have h2 : Dj j < 2 ^ J := by exact_mod_cast hDj j
    exact Nat.div_eq_of_lt (lt_of_le_of_lt h1 h2)
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc]
    set c : ℂ := φ (p lm) *
      (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 with hcdef
    set A : MvPolynomial (Fin (r + 1)) ℂ :=
      Polynomial.aeval
        (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r + 1)) +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ))
        (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hAdef
    set B : MvPolynomial (Fin (r + 1)) ℂ :=
      ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J) with hBdef
    have hB1 : B = 1 := by
      rw [hBdef]
      exact Finset.prod_eq_one fun j _ => by rw [he j, pow_zero]
    have hA0 : A.degreeOf i.succ ≤ 0 := by
      rw [hAdef]
      refine (aeval_degreeOf_le i.succ _ _).trans ?_
      have hx : (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r + 1)) +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf i.succ = 0 := by
        refine le_antisymm ?_ (Nat.zero_le _)
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
        have h1 : (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
            MvPolynomial.X (0 : Fin (r + 1))).degreeOf i.succ ≤ 0 :=
          (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
            (le_of_eq (MvPolynomial.degreeOf_X_of_ne (Fin.succ_ne_zero i)))
        have h2 : (MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf i.succ ≤ 0 := by
          rw [MvPolynomial.degreeOf_C]
        omega
      rw [hx, Nat.mul_zero]
    rw [hB1, mul_one]
    calc (MvPolynomial.C c * A).degreeOf i.succ
        ≤ (MvPolynomial.C c).degreeOf i.succ + A.degreeOf i.succ :=
          MvPolynomial.degreeOf_mul_le _ _ _
      _ ≤ 0 + 0 := add_le_add (by rw [MvPolynomial.degreeOf_C]) hA0
      _ = 0 := by simp
  · rw [if_neg hc]
    simp

/-- The `2P+1` integer points `-P, …, P`, as complex numbers. -/
def ycPt (P : ℕ) (i : Fin (2 * P + 1)) : ℂ :=
  ((((i : ℕ) : ℤ) - (P : ℤ) : ℤ) : ℂ)

lemma ycPt_injective (P : ℕ) : Function.Injective (ycPt P) := by
  intro i j hij
  have h1 : ((((i : ℕ) : ℤ) - (P : ℤ) : ℤ) : ℂ) =
      (((((j : ℕ) : ℤ) - (P : ℤ) : ℤ)) : ℂ) := hij
  have h1' : (((i : ℕ) : ℤ) - (P : ℤ)) = (((j : ℕ) : ℤ) - (P : ℤ)) := by
    exact_mod_cast h1
  have h2 : (i : ℕ) = (j : ℕ) := by omega
  exact Fin.ext h2

lemma ycPt_ball (P : ℕ) (i : Fin (2 * P + 1)) :
    (((|(((i : ℕ) : ℤ) - (P : ℤ))| : ℤ) : ℝ)) ≤ (P : ℝ) := by
  have habs : |(((i : ℕ) : ℤ) - (P : ℤ))| ≤ (P : ℤ) := by
    rw [abs_le]
    have hi : ((i : ℕ) : ℤ) ≤ 2 * (P : ℤ) := by
      have h := i.isLt
      omega
    constructor <;> omega
  exact_mod_cast habs


/-- Degenerate levels: if every `D_j < 2^J` then `Q^{(J)}_μ(·;0)` is a polynomial in `Y₀` alone (`Qdesc_degreeOf`) of degree `≤ h(D₀+1)`, and (29) at level `J` gives it `2⌊2S^{(J)}⌋+1` integer zeros each of multiplicity `> ξT^{(J)}` (`∂₀^{t₀}` = multiple of `Q^{(J)}(·;t₀,0)`, `applyDer_Qdesc_span`); since `S^{(J)}T^{(J)} = ST` and `ξ^{-rJ} > 11·75rD` when `ξT^{(J)} < 1`, the count exceeds `h(D₀+1)`, so `Q^{(J)}_μ(·;0) = 0`. Extends H3's `mvpoly_eq_zero_of_ptS_vanishing` to multiplicities. This is how BW's construction itself refutes the hypotheses in the small-σ regime (where BW's literal §20 estimates fail for large `J`). -/
theorem yfree_contradiction {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ)
    (hdeg : ∀ j, (pDj r (dK K) σ j : ℝ) < 2 ^ J) (hne : QJ φ b k L ι v σ p J μ 0 0 ≠ 0)
    (hinv : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 * SJ K r b v J)) 1 (pxi r * TJ K σ J)) :
    False := by
  classical
  have hr : 2 ≤ r := H.hr
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  -- ### 1.  `σ_j ≥ 1/d` from the basic hypothesis `BH`
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := by
    intro j
    have hF := H.hBH.2.2.2.2.2.1 j
    simp only [hmod] at hF
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hF)
  -- ### 2.  positivity of `ξ`, and of the two floors
  have hξpos : 0 < pxi r := by
    have h1 : (0.536 : ℝ) / r ≤ 0.268 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    simp only [pxi]
    linarith
  have hξnn : 0 ≤ pxi r := le_of_lt hξpos
  have hSJnn : 0 ≤ SJ K r b v J := by
    simp only [SJ, acS]
    exact mul_nonneg (zpow_nonneg hξnn (-((r * J : ℕ) : ℤ))) (Nat.cast_nonneg _)
  have hTJnn : 0 ≤ TJ K σ J := by
    simp only [TJ, acT]
    exact mul_nonneg (zpow_nonneg hξnn (r * J)) (Nat.cast_nonneg _)
  -- ### 3.  the counting inequality, and the degree bound for the shadow
  have hcount := yc_count (K := K) b v σ hr hσ J
  have hdegQ : (ycQ φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ 0).natDegree <
      (⌊pxi r * TJ K σ J⌋₊ + 1) * (2 * ⌊2 * SJ K r b v J⌋₊ + 1) :=
    lt_of_le_of_lt (ycQ_natDegree φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ) hcount
  have hfloor : ((⌊2 * SJ K r b v J⌋₊ : ℕ) : ℝ) ≤ 2 * SJ K r b v J :=
    Nat.floor_le (mul_nonneg (by norm_num) hSJnn)
  -- ### 4.  (29) at level `J`: the shadow has a zero of multiplicity `⌊ξT^{(J)}⌋+1`
  --          at each of the points `ycPt`
  have hroot : ∀ (i : Fin (2 * ⌊2 * SJ K r b v J⌋₊ + 1)) (j : ℕ),
      j < ⌊pxi r * TJ K σ J⌋₊ + 1 →
      Polynomial.eval (ycPt ⌊2 * SJ K r b v J⌋₊ i)
        (Polynomial.hasseDeriv j
          (ycQ φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ 0)) = 0 := by
    intro i j hj
    -- the derivative order is admissible
    have hjcast : (j : ℝ) ≤ pxi r * TJ K σ J := by
      have h1 : (j : ℝ) ≤ ((⌊pxi r * TJ K σ J⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp hj)
      exact h1.trans (Nat.floor_le (mul_nonneg hξnn hTJnn))
    -- the point lies in the ball `|s| ≤ 2S^{(J)}`
    have hmem : (((i : ℕ) : ℤ) - (⌊2 * SJ K r b v J⌋₊ : ℤ)) ∈ ballZ (2 * SJ K r b v J) := by
      simp only [ballZ, Set.mem_setOf_eq]
      exact le_trans (ycPt_ball ⌊2 * SJ K r b v J⌋₊ i) hfloor
    -- (29) at level `J`
    have hvan := hinv (((i : ℕ) : ℤ) - (⌊2 * SJ K r b v J⌋₊ : ℤ)) hmem j 0
      (by simpa using hjcast)
    -- the `j`-th twist of the shadow vanishes at the point
    have hzero : Polynomial.eval (ycPt ⌊2 * SJ K r b v J⌋₊ i)
        (ycQ φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ j) = 0 := by
      rw [← yc_main_identity (fun i => lamP φ α v L i) φ b k L ι (acH K b v)
        (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ j hdeg (ycPt ⌊2 * SJ K r b v J⌋₊ i)]
      simp only [QJ, Nat.cast_one, div_one] at hvan
      exact hvan
    -- `yc_deriv_eq` identifies the twist with the Hasse derivative
    have hder := congrArg (Polynomial.eval (ycPt ⌊2 * SJ K r b v J⌋₊ i))
      (yc_deriv_eq (K := K) φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ j)
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at hder
    rw [hzero, mul_zero] at hder
    exact (mul_eq_zero.mp hder).resolve_left
      (pow_ne_zero _ (by exact_mod_cast ulcm_ne_zero (acH K b v)))
  -- ### 5.  the shadow is zero
  have hQ0 : ycQ φ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ 0 = 0 :=
    yc_roots_mult_eq_zero _ _ _ (ycPt ⌊2 * SJ K r b v J⌋₊)
      (ycPt_injective _) hroot hdegQ
  -- ### 6.  `Q^{(J)}_μ(·;0)` is constant in `Y₁,…,Y_r`
  have hyfree : ∀ j : Fin (r + 1), j ≠ 0 →
      (QJ φ b k L ι v σ p J μ 0 0).degreeOf j = 0 := by
    intro j hj
    revert hj
    refine Fin.cases ?_ (fun i _ => ?_) j
    · intro hj
      exact absurd rfl hj
    · exact yc_yfree φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ 0 0 hdeg i
  -- ### 7.  so it vanishes on the whole curve `s ↦ (s, α'^s)`
  have hvan : ∀ s : ℕ, MvPolynomial.eval (ptS (fun i => lamP φ α v L i) s)
      (QJ φ b k L ι v σ p J μ 0 0) = 0 := by
    intro s
    have hmain := yc_main_identity (fun i => lamP φ α v L i) φ b k L ι (acH K b v)
      (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ 0 hdeg (s : ℂ)
    rw [hQ0] at hmain
    simp only [Polynomial.eval_zero] at hmain
    rw [← yc_fAt_natCast (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ 0 0) s]
    exact hmain
  -- ### 8.  a `Y₀`-polynomial vanishing on the curve is zero — contradicting `hne`
  exact hne (mvpoly_eq_zero_of_ptS_vanishing (fun i => lamP φ α v L i)
    (QJ φ b k L ι v σ p J μ 0 0) hyfree (fun s _ => hvan s))

end Work.BW

end

/- SOURCE: Submission.Work.BW.Qdesc_degreeOf -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qdesc_degreeOf`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-! ### Helpers: degrees of the summands of `Qdesc` -/

/-- `deg_{Y₀}(2^{-J}Y₀ + a) ≤ 1`. -/
lemma degreeOf_scaledX0_add_C_le (r J : ℕ) (a : ℂ) :
    (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r + 1)) +
      MvPolynomial.C a).degreeOf (0 : Fin (r + 1)) ≤ 1 := by
  refine (MvPolynomial.degreeOf_add_le (0 : Fin (r + 1)) _ _).trans ?_
  rw [max_le_iff]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X_self]
  · rw [MvPolynomial.degreeOf_C]
    exact Nat.zero_le 1

/-- `deg_{Y_{j+1}}(2^{-J}Y₀ + a) = 0`. -/
lemma degreeOf_scaledX0_add_C_succ (r J : ℕ) (a : ℂ) (j : Fin r) :
    (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r + 1)) +
      MvPolynomial.C a).degreeOf j.succ = 0 := by
  have h1 : (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
      MvPolynomial.X (0 : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) ℂ).degreeOf j.succ = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X_of_ne (Fin.succ_ne_zero j)]
  have h2 : (MvPolynomial.C a : MvPolynomial (Fin (r + 1)) ℂ).degreeOf j.succ = 0 :=
    MvPolynomial.degreeOf_C _ _
  refine le_antisymm ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_add_le j.succ _ _).trans ?_
  simp [h1, h2]

/-- The `Y₀`-degree of a single summand of `Qdesc` is `≤ h (D₀+1)`. -/
lemma Qdesc_summand_degreeOf_zero {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (J : ℕ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj) :
    (MvPolynomial.C (φ (p lm) *
        (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
      * Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
            MvPolynomial.X (0 : Fin (r+1)) +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
      * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J)).degreeOf
        (0 : Fin (r+1))
      ≤ h * (D0 + 1) := by
  set c : ℂ := φ (p lm) *
    (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 with hc
  set A : MvPolynomial (Fin (r+1)) ℂ :=
    Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
          MvPolynomial.X (0 : Fin (r+1)) +
        MvPolynomial.C ((lm.1 : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hA
  set B : MvPolynomial (Fin (r+1)) ℂ :=
    ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J) with hB
  have hx0 : (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r+1)) +
      MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf (0 : Fin (r+1)) ≤ 1 :=
    degreeOf_scaledX0_add_C_le r J _
  have hA0 : A.degreeOf 0 ≤ h * (D0 + 1) := by
    rw [hA]
    refine (aeval_degreeOf_le 0 _ _).trans ?_
    refine (Nat.mul_le_mul_left _ hx0).trans ?_
    rw [mul_one]
    exact hasseDeriv_deltaPoly_natDegree_le h D0 lm.2.1 t0
  have hB0 : B.degreeOf 0 ≤ 0 := by
    rw [hB]
    have h1 := MvPolynomial.degreeOf_prod_le (0 : Fin (r+1)) (Finset.univ : Finset (Fin r))
        (fun b : Fin r => (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ) / 2 ^ J) :
          MvPolynomial (Fin (r+1)) ℂ))
    rw [Finset.sum_eq_zero
      (fun b _ => MvPolynomial.degreeOf_X_pow_of_ne _ (Fin.succ_ne_zero b).symm)] at h1
    exact h1
  calc (MvPolynomial.C c * A * B).degreeOf (0 : Fin (r+1))
      ≤ (MvPolynomial.C c * A).degreeOf (0 : Fin (r+1)) + B.degreeOf (0 : Fin (r+1)) :=
        MvPolynomial.degreeOf_mul_le _ _ _
    _ ≤ A.degreeOf (0 : Fin (r+1)) + B.degreeOf (0 : Fin (r+1)) :=
        add_le_add (MvPolynomial.degreeOf_C_mul_le A _ c) le_rfl
    _ ≤ h * (D0 + 1) + 0 := add_le_add hA0 hB0
    _ ≤ h * (D0 + 1) := le_of_eq (add_zero _)

/-- The `Y_{i+1}`-degree of a single summand of `Qdesc` is `≤ ⌊D_i / 2^J⌋`. -/
lemma Qdesc_summand_degreeOf_succ {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (J : ℕ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj) (j : Fin r) :
    (MvPolynomial.C (φ (p lm) *
        (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
      * Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
            MvPolynomial.X (0 : Fin (r+1)) +
          MvPolynomial.C ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
      * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J)).degreeOf
        j.succ
      ≤ Dj j / 2 ^ J := by
  set c : ℂ := φ (p lm) *
    (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 with hc
  set A : MvPolynomial (Fin (r+1)) ℂ :=
    Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) *
          MvPolynomial.X (0 : Fin (r+1)) +
        MvPolynomial.C ((lm.1 : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) with hA
  set B : MvPolynomial (Fin (r+1)) ℂ :=
    ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J) with hB
  have hxj : (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X (0 : Fin (r+1)) +
      MvPolynomial.C ((lm.1 : ℕ) : ℂ)).degreeOf j.succ = 0 :=
    degreeOf_scaledX0_add_C_succ r J _ j
  have hAj : A.degreeOf j.succ ≤ 0 := by
    rw [hA]
    refine (aeval_degreeOf_le j.succ _ _).trans ?_
    rw [hxj, Nat.mul_zero]
  have hBj : B.degreeOf j.succ ≤ Dj j / 2 ^ J := by
    rw [hB]
    have hsum : (∑ b ∈ (Finset.univ : Finset (Fin r)),
        (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ) / 2 ^ J) :
          MvPolynomial (Fin (r+1)) ℂ).degreeOf j.succ) = ((lm.2.2 j : ℕ) / 2 ^ J) := by
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro b _ hb
        exact MvPolynomial.degreeOf_X_pow_of_ne _
          (fun hh => hb (Fin.succ_inj.mp hh).symm)
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · exact MvPolynomial.degreeOf_X_self_pow _ _
    have h1 := MvPolynomial.degreeOf_prod_le j.succ (Finset.univ : Finset (Fin r))
        (fun b : Fin r => (MvPolynomial.X b.succ ^ ((lm.2.2 b : ℕ) / 2 ^ J) :
          MvPolynomial (Fin (r+1)) ℂ))
    rw [hsum] at h1
    exact h1.trans (Nat.div_le_div_right (Nat.lt_succ_iff.mp (lm.2.2 j).isLt))
  calc (MvPolynomial.C c * A * B).degreeOf j.succ
      ≤ (MvPolynomial.C c * A).degreeOf j.succ + B.degreeOf j.succ :=
        MvPolynomial.degreeOf_mul_le _ _ _
    _ ≤ A.degreeOf j.succ + B.degreeOf j.succ :=
        add_le_add (MvPolynomial.degreeOf_C_mul_le A _ c) le_rfl
    _ ≤ 0 + Dj j / 2 ^ J := add_le_add hAj hBj
    _ ≤ Dj j / 2 ^ J := le_of_eq (zero_add _)

/-- Degrees of `Q^{(J)}(·;0)`: `deg_{Y₀} ≤ h(D₀+1)`, `deg_{Y_j} ≤ ⌊D_j/2^J⌋` (BW §20 "the degree of Q^{(1)} in Y_j is at most ½D_j", §21 `𝒟_j = 2^{-J}D_j`). Reuses: `Qpoly_degreeOf` helpers. -/
theorem Qdesc_degreeOf {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) :
    (Qdesc φ b k L ι h D0 Dj p J μ 0 0).degreeOf 0 ≤ h * (D0 + 1) ∧
      ∀ i : Fin r, (Qdesc φ b k L ι h D0 Dj p J μ 0 0).degreeOf i.succ ≤ Dj i / 2 ^ J := by
  classical
  constructor
  · rw [Qdesc]
    apply degreeOf_finset_sum_le
    intro lm _
    split_ifs with hc
    · exact Qdesc_summand_degreeOf_zero φ b k L ι h D0 Dj p J 0 0 lm
    · simp [MvPolynomial.degreeOf_zero]
  · intro i
    rw [Qdesc]
    apply degreeOf_finset_sum_le
    intro lm _
    split_ifs with hc
    · exact Qdesc_summand_degreeOf_succ φ b k L ι h D0 Dj p J 0 0 lm i
    · simp [MvPolynomial.degreeOf_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.polyOut_of_inv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `polyOut_of_inv`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW
/-- `ptC` at a natural-number point is `ptS`. -/
lemma ptC_natCast {r : ℕ} (ℓ : Fin r → ℂ) (n : ℕ) : ptC ℓ ((n : ℂ)) = ptS ℓ n := by
  unfold ptC ptS; rfl

/-- `fAt` at a natural-number point is evaluation at `ptS`. -/
lemma fAt_natCast {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r+1)) ℂ) (n : ℕ) :
    fAt ℓ P ((n : ℂ)) = MvPolynomial.eval (ptS ℓ n) P := by
  unfold fAt; rw [ptC_natCast]

/-- BW §21 input (p. 59): `P = Q^{(I)}_μ(·;0)` with (29) at level `I = pI` satisfies `PolyOut`: nonzero, `deg_{Y₀} ≤ h(D₀+1)`, `deg_{Y_j} ≤ 2^{-I}D_j` (`Qdesc_degreeOf`), and every `∂₀^{t₀}∏∂*^{t}P` is a combination of `Q^{(I)}(·;t₀,t')`, `Σt' ≤ Σt` (`applyDer_Qdesc_span`), all vanishing at `(s, α'^s)`, `0 ≤ s ≤ 2S^{(I)}`, `t₀ + Σt ≤ ξT^{(I)}`. -/
theorem polyOut_of_inv {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (μ : Fin r → ℕ) (hne : QJ φ b k L ι v σ p (pI r (dK K)) μ 0 0 ≠ 0)
    (hinv : VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p (pI r (dK K)) μ) (ballZ (2 * SJ K r b v (pI r (dK K)))) 1
      (pxi r * TJ K σ (pI r (dK K)))) :
    PolyOut φ α b k v L ι σ (QJ φ b k L ι v σ p (pI r (dK K)) μ 0 0) := by
  classical
  obtain ⟨hg0, hgj⟩ :=
    Qdesc_degreeOf φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p (pI r (dK K)) μ
  unfold PolyOut
  refine ⟨hne, ?_, ?_, ?_⟩
  · -- `deg_{Y₀} = e`
    have h1 : ((Qdesc φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p
        (pI r (dK K)) μ 0 0).degreeOf 0 : ℝ) ≤ ((acH K b v * (pD0 r (dK K) σ + 1) : ℕ) : ℝ) :=
      by exact_mod_cast hg0
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    simpa [acH] using h1
  · -- `deg_{Y_j} = e`
    intro i
    have h1 : ((Qdesc φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p
        (pI r (dK K)) μ 0 0).degreeOf i.succ : ℝ) ≤
        ((pDj r (dK K) σ i / 2 ^ (pI r (dK K)) : ℕ) : ℝ) :=
      by exact_mod_cast hgj i
    refine le_trans h1 ?_
    refine le_trans (Nat.cast_div_le (m := pDj r (dK K) σ i) (n := 2 ^ (pI r (dK K)))) ?_
    refine le_of_eq ?_
    push_cast
    ring
  · -- the vanishing clause: expand the derivative in the `Q^{(I)}`-span and use `hinv`
    intro s hs t0 t ht
    obtain ⟨cc, hcc⟩ :=
      applyDer_Qdesc_span φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p
        (pI r (dK K)) μ t0 t 0 0
    rw [hcc]
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_eq_zero ?_
    intro t' ht'
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    have hsum : (∑ m, (t' m : ℕ)) ≤ ∑ m, t m := by
      have := (Finset.mem_filter.mp ht').2
      simpa using this
    have hmem : ((s : ℤ)) ∈ ballZ (2 * SJ K r b v (pI r (dK K))) := by
      simp only [ballZ, Set.mem_setOf_eq]
      rw [abs_of_nonneg (Int.natCast_nonneg s), Int.cast_natCast]
      calc (s : ℝ) ≤ 2 * pxi r ^ (-((r * pI r (dK K) : ℕ) : ℤ)) *
            ↑(pS r (dK K) (ph (hL b (dK K)) v)) := hs
        _ = 2 * SJ K r b v (pI r (dK K)) := by rw [SJ, acS, acH]; ring
    have hord : (((t0 + 0) + ∑ m, (t' m : ℕ) : ℕ) : ℝ) ≤ pxi r * TJ K σ (pI r (dK K)) := by
      have h1 : ((t0 + 0 + ∑ m, (t' m : ℕ) : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : t0 + 0 + ∑ m, (t' m : ℕ) ≤ t0 + ∑ m, t m)
      calc (((t0 + 0) + ∑ m, (t' m : ℕ) : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := h1
        _ ≤ pxi r * pxi r ^ (r * pI r (dK K)) * ↑(pT r (dK K) σ) := ht
        _ = pxi r * TJ K σ (pI r (dK K)) := by rw [TJ, acT]; ring
    have hz := hinv (s : ℤ) hmem (t0 + 0) (fun m => (t' m : ℕ)) hord
    simp only [Int.cast_natCast, Nat.cast_one, div_one] at hz
    rw [fAt_natCast] at hz
    rw [mul_eq_zero]
    right
    exact hz

end Work.BW

end

/- SOURCE: Submission.Work.BW.analytic_core_assembly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `analytic_core_assembly`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

===== SPLIT_analytic_core.md =====
# Split of `analytic_core` (BW §14–20) — 2026-09-27

**Source.** BW, Crelle 442 (1993), pp. 41–59, read from the GDZ scan. The page images are in
this session's scratchpad (`bwpng/p22..p41.png`, OCR in `bwocr/`). In BW's typography the `·`
in `7·2S'`, `9·274`, `5·6S` is a decimal point. For example `R = 7.2 S'`, not `7·2S'`.

**Files.** Everything is in `bw4/split/`:
* `DefsAC.lean`: definitions only, no `sorry`. Install it as `Submission/Work/BW/DefsAC.lean`,
  importing `Submission.Work.BW.analytic_core`, inside `namespace Work.BW`.
* 52 node files, one statement each, each ending `:= by sorry`. They have no import or namespace
  lines. The doc comments carry BW's reference, the proof route and the siblings to reuse.
* `ORDER.txt`: a dependency-respecting order for the node files.

**Elaboration check.** The check was run on 3.144 against the live workspace.
* The scratch file contained, in order:
  * `import Mathlib`;
  * imports of `Submission.Work.BW.{analytic_core, kummer_indep, parity_decomposition, applyDer_Qpoly_span}`;
  * `namespace Work.BW`;
  * `DefsAC`;
  * all 52 nodes.

* Result: **52 `sorry` warnings, 0 errors.** Nothing in the workspace was touched.

**`analytic_core` itself is unchanged.** `analytic_core_assembly` is the same statement with the
hypotheses bundled as `ACHyp`. The dispatched `analytic_core` is proved from it by `⟨…⟩`.

## 0. Two things BW get wrong in §19–20. Both are fixed in the split.

### (A) The level-J descent estimates fail when `T^{(J)}` is small

**BW's claim** (p. 58): "the extrapolation procedure in §19 goes through without essential change
taking `S^{(J)}` and `T^{(J)}` in place of `S` and `T`", for all `J ≤ I* = 50 log(2rd)`.

**Where it breaks.** The ℐ-bounds contain `S'(T'+1)`. BW replace this by `S'T'` at J = 0, where
`T'` is huge. At level J:
* the `+1` contributes `S' ≈ 2^j ξ^{-rJ} S`;
* this term does not scale with `ST`;
* so it beats the saving `−9·2^r SD` once `ξ^{-rJ} ≳ D`, i.e. once `T^{(J)} = ξ^{rJ}T` has dropped
  to about `r`.

**Concrete case.** At `r = 2`, `d = 1`, `σ = 1` (so `D = 3.6·10⁵`), the half-step ℐ-condition
becomes positive for `J ≥ 23`. This holds in `num.py`/`num2.py` (scratchpad). BW's `I* = 69`.

**The fix.** In that regime the Y-degrees are already 0:
* `D_j < 2^J` for all `j` happens by `J = 18` in the example;
* in general, `2^J ≤ D_j ≤ D/r` implies `ξ^{-rJ}/D ≤ (2ξ^r)^{-J}/r`.

So the split runs each round under the non-degeneracy hypothesis `hnd : ∃ j, 2^J ≤ D_j`. All
§19/§20 numerics are verified with the extra term `q = ξ^{-rJ}/D ≤ min((2ξ^r)^{-J}/r, ξ^{-rJ}/D_min)`.

The degenerate levels are closed by `yfree_contradiction`:
* `Q^{(J)}` is a polynomial in `Y₀` alone of degree `≤ h(D₀+1)`;
* it has `≥ 2⌊2S^{(J)}⌋+1` zeros, each of multiplicity `> ξT^{(J)}`;
* since `S^{(J)}T^{(J)} = ST`, the count exceeds `h(D₀+1)`, so `Q^{(J)} = 0`.

**Consequences.**
* `analytic_core` stays TRUE, and needs no case split in its statement. The assembly inducts on
  J and stops at the first Y-free level.
* This **corrects §2 of `ADJUDICATE_analytic_core.md`**. There I wrote that "no step of §14–20
  uses `D_j ≥ 2^J`". That is false for the literal estimates. The verdict stands, but through
  `yfree_contradiction`, not through running BW's §20 unchanged to `J = I`.

### (B) Small constant slips, corrected in the node statements

| BW | problem | node value |
|---|---|---|
| `log((2S'+1)(S'(2e)^{S'})^{2(T'+1)}) ≤ 3·41 S'(T'+1)` | 3·419 at `S' = 608`, `T' = 0` | 3·42 |
| same with `2·03` (p. 55, 58) | 2·033 at `T' = 0` | 2·04 |

These change the ℐ coefficients downstream:
* 3·412 becomes 3·422;
* the half-step 1·02 becomes 1·021, and its target −0·125 becomes −0·12 (the worst case is
  −0·1215);
* the even-step 2·032 becomes 2·042.

**The 2-adic term.** BW write `2hJ(D₀+1) log 2`. The true contribution is `2dJh(D₀+1) log 2`:
Tijdeman's `q^{2kl}` summed over `v | 2`, which gives `d log 2`. This is `≤ 0·985 · {0·044J/log(2rd)}SD`.
So `kumJ` is defined as BW's right-hand side, which is a valid bound (`num_kum`).

**Everything else is checked.** All other decimals (0·204, 0·205, 1·055, 1·087, 0·226/0·255/0·282,
1·133, −7·893, 16·13, 24·86, 9·274, 6·732, 12·43, 5·368, 0·535, 0·732, 1·87, 1·07, `aI + b^{-I} ≤ 1`)
were re-derived and checked numerically:
* over `r ≤ 1000`, `d ≤ 10⁶` and all `J ≤ I*`;
* each `num*` doc comment states its worst margin.

## 1. Nodes

Sizes are k lines. "Reuse" names H3's proved helpers or siblings.

### Algebra, no analysis

| node | BW | size | reuse / deps |
|---|---|---|---|
| `Qdesc_zero` | def | 0.1 | `Qpoly` |
| `Qval_eq_fAt` | (9) for `s ∈ ℤ` | 0.2 | `Qval_eq_eval_Qpoly` (`s ≥ 0`) |
| `Qdesc_half_split` | (28) on the curve | 0.6–1 | `parity_decomposition` bookkeeping (`hw`, `epsv`, `sum_id`) |
| `Qdesc_parity_ne_zero` | p. 56 choice of ε | 0.3 | `parity_decomposition` |
| `Qdesc_val_mem` | `g(s) ∈ K` | 0.3–0.5 | `eval_prod_X_succ`, `eval_aeval_Y0` |
| `applyDer_Qdesc_span` | L6/L7 at level J, general `t''` | 0.8–1.5 | `applyDer_Qpoly_span`, `Delta_pow_expansion`, `eulerDer_*`, `Qbase` |
| `Qdesc_degreeOf` | `𝒟_j = 2^{-J}D_j` | 0.2 | `Qpoly_degreeOf` (`aeval_degreeOf_le`, `hasseDeriv_deltaPoly_natDegree_le`) |
| `Qpoly_ne_zero` | §12 end, Baker Ch.3 L2 | 1–2 | — |
| `tijdeman_rat` | §12 `q^{2kl}u^mΘ ∈ ℤ` | 0.5–1 | `tijdeman_int` (`q = 1`) |
| `iteratedDeriv_fAt` | §17 chain rule | 0.3–0.5 | — |
| `ellM_eq_sum_derVec` | §17 `a(t')` | 0.1 | — |
| `derVec_mem_span_iota` | §16 first step | 0.3–0.5 | — |

### Parameter facts and decimals

All are pure real arithmetic.

| node | content | size |
|---|---|---|
| `acH_lower` | `h ≥ 19`, `h ≥ 5n`, from `Standing` | 0.5–1 |
| `sigma_ge` | `σ_j ≥ 1/d` | 0.05 |
| `num_D_lower` | `D ≥ 2r^r32^{r+1}d log 2rd`, `D_j ≤ D/r` | 0.2 |
| `num_T` | 6·297, 6·3, 0·735, `S ≥ 608` | 0.3 |
| `num_xi` | 1·87, 0·535, 0·732, `e^{-0·536}`, 1·07 | 0.3–0.5 |
| `ulcm_le_three_pow` | `u(k) ≤ 3^k` (Hanson; shared with `aux_poly`) | 1.5–3 |
| `num_13` | 0·028, 0·1, `μ = 57rd` (0·108/0·007), (11) 0·001 | 0.5–1 |
| `num_kum` | 0·032, 0·044, `log 2 ≤ 0·001SD` | 0.3 |
| `num_17` | 0·06, 0·027 | 0.3 |
| `num20_aJb` | `aJ + b^{-J} ≤ 1` | 0.3 |
| `num19_int` | 𝒥 −0·05, ℐ −2·2·2^r (level J, `q`) | 0.5–1 |
| `num19_half` | −0·105, −0·12 | 0.5 |
| `num20_even` | −3, −4·2^r | 0.4 |
| `num_blaschke_eta` | 0·002, 3·42, 2·04, 16·13, 24·86 | 0.3 |

### Estimates

All are at descent level J, with `|z|, |s|, |l|` scaled by `2^{-J}` and the Kummer term `kumJ`.

| node | BW | size | deps |
|---|---|---|---|
| `est_gamma` | §13, §17 `|γ| ≤ e^{h+1}D` | 0.4 | — |
| `est_Pi` | §13 `|Π| ≤ e^{hT'}1·7^T` | 0.5 | `est_gamma` |
| `est_Theta_yu` | Yu L1.6 | 0.5–1 | — |
| `est13` | (13) | 1–1.5 | `est_Pi`, `est_Theta_yu`, `num_13`, `ulcm_le_three_pow` |
| `est14` | (14) | 0.5–0.8 | `est13` |
| `est15` | (15), product formula over K | 1.5–3 | `Qdesc_val_mem`, `tijdeman_rat`, `LiouvilleAux/product_formula_isolate`, `num_kum` |
| `est16` | (16) | 0.4 | 13, 14, 15 |
| `est17` | (17), half points | 1–2 | as `est15`; `kummer_indep` |
| `est18` | (18) | 0.4 | 13, 14, 17 |
| `est21` | (21) via §17 | 1.5–2.5 | `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span`, `num_17`, 15 |
| `est22` | (22) | 0.4 | §17 bound, 17 |

**Hint for `est17`.** Avoid building `K'`. Take the norm `∏_{sign choices}(Σ_ε (±ρ)^ε φ(a_ε)) ∈ φ(K)`:
* its `2^r` conjugates obey the same archimedean bounds;
* apply the K-Liouville bound of `est15` to it;
* `kummer_indep` guarantees that the norm is nonzero.

### Complex analysis, generic

| node | BW | size |
|---|---|---|
| `bprod_circle` | `|B| = 1` on `|z| = R` | 0.2 |
| `bprod_real_le` | (23), lacunary (23') | 0.4 |
| `bprod_ratio24` | (24), Stirling | 0.8–1.2 |
| `bprod_ratio25` | (25) | 0.6 |
| `cauchy_blaschke27` | (27) residues + Taylor | 1.5–3 |
| `extrap_core` | the 𝒥/ℐ contradiction, abstract | 0.5–0.8 |

### Analytic steps and assembly

| node | BW | size | deps |
|---|---|---|---|
| `extrap_int_step` | §19 `j → j+1` at level J | 1–1.5 | `extrap_core`, `est16`, `est21`, `bprod_*`, `num19_int`, `num20_aJb`, `num_blaschke_eta`, `num_T`, `num_D_lower` |
| `extrap_half_step` | §19 half-integers | 1–1.5 | `extrap_core`, `est18`, `est22`, `num19_half` |
| `kummer_odd_step` | (29), odd `s` | 0.4–0.6 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
| `extrap_even_step` | p. 57–58, lacunary `B'` | 1–1.5 | `extrap_core`, `est16`, `est21` at level J+1, `bprod_ratio25`, `num20_even` |
| `descent_round` | one round J → J+1 | 0.3 | the four steps above, `Qdesc_parity_ne_zero`, `num_xi` |
| `descent_base` | J = 0 | 0.2 | `Qval_eq_fAt`, `Qdesc_zero`, `Qpoly_ne_zero`, `extrap_int_step` (pattern of `Qpoly_vanishing_of_hp9`) |
| `yfree_contradiction` | degenerate levels (see §0) | 0.4–0.6 | `Qdesc_degreeOf`, `applyDer_Qdesc_span`; extends `mvpoly_eq_zero_of_ptS_vanishing` / `obstruction_aux` to multiplicities |
| `polyOut_of_inv` | §21 input | 0.3 | `Qdesc_degreeOf`, `applyDer_Qdesc_span` |
| `analytic_core_assembly` | induction on J | 0.2 | base, round, yfree, `polyOut_of_inv` |

**Total ≈ 25–45k lines, central ≈ 32k.** The original estimate was 10–20k. The difference is the
explicit numerics and the Blaschke/residue machinery.

## 2. Order (waves)

**Wave 1, parallel, all leaves.**
* Every `num_*`, `num19_*` and `num20_*` node.
* `acH_lower`, `sigma_ge`, `ulcm_le_three_pow`, `tijdeman_rat`, `Qpoly_ne_zero`.
* `Qdesc_zero`, `Qval_eq_fAt`, `Qdesc_half_split`, `Qdesc_parity_ne_zero`, `Qdesc_val_mem`,
  `Qdesc_degreeOf`, `applyDer_Qdesc_span`.
* `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`.
* `est_gamma`, `est_Theta_yu`.
* All `bprod_*`, `cauchy_blaschke27`.

**Wave 2.**
* `est_Pi`, then `est13` and `est14`, then `est15` and `est17`.
* `extrap_core`, which needs `cauchy_blaschke27` and `bprod_circle`.
* `kummer_odd_step`, `yfree_contradiction`, `polyOut_of_inv`.

**Wave 3.** `est16`, `est18`, `est21`, `est22`.

**Wave 4.** `extrap_int_step`, `extrap_half_step`, `extrap_even_step`.

**Wave 5.** `descent_base`, `descent_round`, `analytic_core_assembly`.

**Critical path:** `cauchy_blaschke27` → `extrap_core` → the steps, in parallel with
`est15`/`est17` → `est21` → the steps.

## 3. Notes for the owner (H3)

* **Nothing proved is wasted.**
  * `Qpoly`, `Qval_eq_eval_Qpoly`, `Qpoly_vanishing_of_hp9` and `Qpoly_degreeOf` feed
    `Qdesc_zero`, `Qval_eq_fAt`, `descent_base` and `Qdesc_degreeOf`.
  * `parity_decomposition` feeds `Qdesc_half_split` and `Qdesc_parity_ne_zero`.
  * `applyDer_Qpoly_span` and `Delta_pow_expansion` are the template for `applyDer_Qdesc_span`.
  * `mvpoly_eq_zero_of_ptS_vanishing` is the template for `yfree_contradiction`.
  * `not_polyOut_of_small_degrees` is no longer needed. It remains a correct lemma.
* **Glue in the step nodes.**
  * `S' = ⌊2^j S^{(J)}⌋` and `T' = ⌊(1−ξ)ξ^j T^{(J)}⌋` are floors. The numerics have slack of at
    least 0·05 S'D for this.
  * `R = 7·2 S'`. For the 𝒥-parts, `δ = R − |s| ≥ 5·19 S'`. For the ℐ-parts, `η = 1/3` and
    `κ = 1`, or `κ = ½` at half-integers.
* **Hypotheses the estimates need.** `hJ : J ≤ pI` (the Kummer term `≤ 2·2 SD`) and the order
  bounds `T* ≤ T`.
-/

namespace Work.BW

/-- The induction invariant of `analytic_core_assembly` at level `J`: some parity component
`Q^{(J)}_μ(·;0)` is nonzero and BW's (29) holds for it at level `J` (vanishing on `|s| ≤ 2S^{(J)}`
to order `ξT^{(J)}`). -/
private def bwLocal540_ACInv {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (σ : Fin r → ℝ) (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K) (J : ℕ) : Prop :=
  ∃ μ : Fin r → ℕ, (∀ j, μ j < 2 ^ J) ∧ QJ φ b k L ι v σ p J μ 0 0 ≠ 0 ∧
    VanSet (fun i => lamP φ α v L i) (QJ φ b k L ι v σ p J μ) (ballZ (2 * SJ K r b v J)) 1
      (pxi r * TJ K σ J)

/-- Assembly of `analytic_core` (statement unchanged; bundle the hypotheses into `ACHyp`). Induction on `J = 0, …, pI`: invariant `∃ μ, μ < 2^J, Q^{(J)}_μ(·;0) ≠ 0, (29) at level J` (`descent_base`); at each `J < pI`, either all `D_j < 2^J` (`yfree_contradiction` closes the goal) or `descent_round`; at `J = pI`, `polyOut_of_inv`. -/
theorem analytic_core_assembly {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) :
    ∃ P : MvPolynomial (Fin (r + 1)) ℂ, PolyOut φ α b k v L ι σ P := by
  classical
  obtain ⟨hb_ne, hb_vs⟩ := descent_base H
  have key : ∀ J, J ≤ pI r (dK K) → bwLocal540_ACInv φ α b k v L ι σ p J ∨ False := by
    intro J
    induction J with
    | zero =>
        intro _
        exact Or.inl ⟨0, fun j => by norm_num, hb_ne, hb_vs⟩
    | succ J ih =>
        intro hJ
        have hJ' : J ≤ pI r (dK K) := Nat.le_trans (Nat.le_succ J) hJ
        rcases ih hJ' with hInv | hF
        · obtain ⟨μ, hμ, hne, hinv⟩ := hInv
          by_cases hnd : ∃ j, (2 : ℝ) ^ J ≤ (pDj r (dK K) σ j : ℝ)
          · exact Or.inl (descent_round H J hJ hnd μ hμ hne hinv)
          · refine Or.inr (yfree_contradiction H J μ (fun j => not_le.mp fun h => hnd ⟨j, h⟩) hne hinv)
        · exact Or.inr hF
  rcases key (pI r (dK K)) le_rfl with hInv | hF
  · obtain ⟨μ, hμ, hne, hinv⟩ := hInv
    exact ⟨QJ φ b k L ι v σ p (pI r (dK K)) μ 0 0, polyOut_of_inv H μ hne hinv⟩
  · exact hF.elim


end Work.BW

end

/- SOURCE: Submission.Work.BW.analytic_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial

namespace Work.BW

/-- BW §14–20 (auxiliary functions, algebraic estimates, Blaschke-product extrapolation,
Kummer descent): if `p` satisfies BW (9) and (12) and `log|Λ| ≤ -9·2^r S D` (BW (10)), then
some polynomial `P` has the vanishing property `PolyOut` required by BW §21. -/
theorem analytic_core {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (ι : Fin (r - 1) → Fin n) (hι : IotaOK b k L ι)
    (p : AuxIdx r (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
        (pDj r (Module.finrank ℚ K) σ) → K)
    (hp0 : p ≠ 0)
    (hp9 : ∀ (s : ℤ), |s| ≤ (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℤ) →
        ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
          t0 + ∑ m, t m ≤ pT r (Module.finrank ℚ K) σ →
          Qval φ b k L ι α' (ph (hL b (Module.finrank ℚ K)) v) (pD0 r (Module.finrank ℚ K) σ)
            (pDj r (Module.finrank ℚ K) σ) p t0 t s = 0)
    (hp12 : Height.logHeight p ≤
        0.85 * (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ)
    (h10 : Real.log ‖lam φ α b‖ ≤
        -(9 * 2 ^ r * (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ)) :
    ∃ P : MvPolynomial (Fin (r + 1)) ℂ, PolyOut φ α b k v L ι σ P :=
  analytic_core_assembly (H := ⟨hst, hr, hBH, hι, hp0, hp9, hp12, h10⟩)

end Work.BW

end

/- SOURCE: Submission.Work.BW.ker_orth -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## A linear-algebra fact about the row space of a rational matrix

If `u` is not in the `ℚ`-span of the rows of `A`, then there is a vector `w` in the
right kernel of `A` whose dot product with `u` is nonzero.  Equivalently, the row space
of `A` is exactly the orthogonal complement of the kernel of `A` (with respect to the
standard dot product), a fact we obtain from the double-orthogonal theorem for
nondegenerate reflexive bilinear forms (`LinearMap.BilinForm.orthogonal_orthogonal`).
-/

/-- The standard dot-product bilinear form on `Fin N → ℚ`. -/
private def bwLocal542_dotB (N : ℕ) : LinearMap.BilinForm ℚ (Fin N → ℚ) := dotProductBilin ℚ ℚ

private lemma bwLocal542_dotB_apply {N : ℕ} (x y : Fin N → ℚ) : bwLocal542_dotB N x y = ∑ i, x i * y i := rfl

/-- The dot-product form is reflexive. -/
private lemma bwLocal542_dotB_refl (N : ℕ) : (bwLocal542_dotB N).IsRefl := by
  intro x y h
  simpa [bwLocal542_dotB_apply, dotProduct, mul_comm] using h

/-- The dot-product form is nondegenerate. -/
private lemma bwLocal542_dotB_nondegenerate (N : ℕ) : (bwLocal542_dotB N).Nondegenerate := by
  constructor
  · intro x h
    exact dotProduct_eq_zero_iff.mp (fun y => by simpa [bwLocal542_dotB_apply, dotProduct] using h y)
  · intro y h
    exact dotProduct_eq_zero_iff.mp (fun x => by simpa [bwLocal542_dotB_apply, dotProduct, mul_comm] using h x)

lemma ker_orth {N ρ : ℕ} (A : Fin ρ → Fin N → ℚ) (u : Fin N → ℚ)
    (hu : u ∉ Submodule.span ℚ (Set.range A)) :
    ∃ w : Fin N → ℚ, (∀ j, ∑ i, A j i * w i = 0) ∧ ∑ i, u i * w i ≠ 0 := by
  classical
  -- `u` is not in `V⊥⊥`, where `V` is the row space and `⊥` is w.r.t. the dot product.
  have hu' : u ∉ (bwLocal542_dotB N).orthogonal ((bwLocal542_dotB N).orthogonal (Submodule.span ℚ (Set.range A))) := by
    rw [LinearMap.BilinForm.orthogonal_orthogonal (bwLocal542_dotB_nondegenerate N) (bwLocal542_dotB_refl N)]
    exact hu
  -- Hence some `w` orthogonal to the row space has nonzero dot product with `u`.
  obtain ⟨w, hw, huw⟩ :
      ∃ w ∈ (bwLocal542_dotB N).orthogonal (Submodule.span ℚ (Set.range A)), (bwLocal542_dotB N) u w ≠ 0 := by
    by_contra hcon
    refine hu' ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    by_contra hne
    exact hcon ⟨v, hv, fun h0 => hne ((bwLocal542_dotB_refl N).eq_iff.mp h0)⟩
  refine ⟨w, ?_, ?_⟩
  · intro j
    have hAj : A j ∈ Submodule.span ℚ (Set.range A) := Submodule.subset_span (Set.mem_range_self j)
    have h0 : (bwLocal542_dotB N) (A j) w = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hw) (A j) hAj
    rw [bwLocal542_dotB_apply] at h0
    exact h0
  · intro h0
    apply huw
    rw [bwLocal542_dotB_apply]
    exact h0

end Work.BW

end
